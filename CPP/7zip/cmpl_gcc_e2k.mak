include ../../var_gcc_e2k.mak
# lcc doesn't support some warning options from warn_gcc.mak,
# and it reports some warnings that are not reported by GCC.
CFLAGS_WARN = -Wno-error
include makefile.gcc
