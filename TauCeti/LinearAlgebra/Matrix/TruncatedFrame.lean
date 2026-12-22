/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Truncated isotropic frames

Let `W` be an `n × n` matrix over a semiring with involution, and let `W_t` be `W` with its columns
in a finset `t` replaced by zero. For an `n × p` matrix `R`, the product `W_t R` depends only on the
rows of `R` outside `t`. This file defines the coefficient matrices `R` which are isotropic for a
square matrix `G` and stay left invertible when their rows in `t` are replaced by zero. If `W` is
invertible and `G = W_tᴴ A W_t`, then `W_t R` is left invertible and `(W_t R)ᴴ A (W_t R) = 0`, so
its columns are independent and isotropic for `A`. The two conditions involve `W` only through `G`.

## Main definitions

* `Matrix.IsTruncatedFrame`: `R` is isotropic for `G` and left invertible after truncation.

## Attribution

Adapted from `IsProjectedFrame` in `src/Lib/SiegelWeil/Formula/WeilRange.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
matrices are over a CM field.
-/

public section

namespace Matrix

/-- An `n × p` matrix `R` is a **truncated frame** for a finset `t` and an `n × n` matrix `G` if
`Rᴴ G R = 0` and if replacing the rows of `R` in `t` by zero leaves a left invertible matrix. -/
structure IsTruncatedFrame {n p K : Type*} [Fintype n] [DecidableEq n] [DecidableEq p] [Semiring K]
    [Star K] (t : Finset n) (G : Matrix n n K) (R : Matrix n p K) : Prop where
  /-- Replacing the rows of `R` in `t` by zero leaves a left invertible matrix. -/
  exists_mul_eq_one :
    ∃ L : Matrix p n K, L * (diagonal ((↑t : Set n)ᶜ.indicator (1 : n → K)) * R) = 1
  /-- `R` is isotropic for `G`. -/
  isotropic : Rᴴ * G * R = 0

end Matrix
