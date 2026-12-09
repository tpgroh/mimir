int run(long n, int* a, int* b);

int main(int argc, char** argv) {
    int a[4] = {argc, argc + 1, argc + 2, argc + 3};
    int b[4] = {argc, argc - 1, argc - 2, argc - 3};
    return run(4, a, b);
}
