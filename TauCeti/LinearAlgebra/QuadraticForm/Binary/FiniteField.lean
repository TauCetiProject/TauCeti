/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.QuadraticForm.Binary
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo
import TauCeti.RingTheory.Finite.ArtinSchreier

/-!
# Anisotropic binary forms over a finite field of characteristic two

Let `k` be a finite field of characteristic two, viewed as an algebra over `ZMod 2`. The binary
form `[1, c]`, that is `x ^ 2 + x * y + c * y ^ 2`, is isotropic exactly when `c = t ^ 2 + t` for
some `t : k`, and over a finite field these `c` are the elements of absolute trace zero.

## Main statements

* `TauCeti.anisotropic_binaryQuadraticForm_one_iff_trace_ne_zero`: the plane `[1, c]` is
  anisotropic exactly when `Tr c ≠ 0`.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Example 7.6.
-/

public section

attribute [local instance] TauCeti.charP_two_of_algebra_zmod_two

namespace TauCeti

/-- Over a finite field `k` of characteristic two, the plane `[1, c]`, that is
`x ^ 2 + x * y + c * y ^ 2`, is anisotropic exactly when the absolute trace of `c` is nonzero. -/
theorem anisotropic_binaryQuadraticForm_one_iff_trace_ne_zero {k : Type*} [Field k] [Finite k]
    [Algebra (ZMod 2) k] (c : k) :
    (binaryQuadraticForm k 1 c).Anisotropic ↔ Algebra.trace (ZMod 2) k c ≠ 0 :=
  (not_anisotropic_binaryQuadraticForm_one_iff c).not_right.trans
    exists_sq_add_self_eq_iff_trace_eq_zero.not

end TauCeti
