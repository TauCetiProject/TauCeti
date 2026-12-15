/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Sturm.Infinity
public import TauCeti.RingTheory.AdjoinRoot.Signature

/-!
# The trace form and the Sturm sequence of `x² (x − 1)`

The polynomial `p = x² (x − 1)` has the distinct real roots `0` and `1`, the first of them
double. The real points of the ideal `(p)` are counted twice over, and both counts give `2`:

* by the signature of the trace form of `ℝ[x] ⧸ (p)`
  (`Polynomial.sigPos_sub_sigNeg_traceForm_adjoinRoot`), which counts each real root once, although
  `ℝ[x] ⧸ (p)` has dimension `3`;
* by the drop in sign variations from `-∞` to `+∞` of the Sturm sequence of `p` and `p'`
  (`TauCeti.Sturm.card_roots_toFinset_univ`).

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.4, Theorem 2.8.
-/

public section

open Polynomial QuadraticMap

namespace TauCeti.Examples.AdjoinRootSignature

/-- The distinct roots of `x² (x − 1)` are `0` and `1`. -/
private theorem roots_toFinset_X_sq_mul_X_sub_one :
    (X ^ 2 * (X - C 1) : ℝ[X]).roots.toFinset = {0, 1} := by
  classical
  have h : (X ^ 2 * (X - C 1) : ℝ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero 1)
  ext r
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots h]
  simp [Polynomial.IsRoot.def, sub_eq_zero]

/-- The trace form of `ℝ[x] ⧸ (x² (x − 1))` has signature `2`, the number of distinct real roots
of `x² (x − 1)`. -/
theorem sigPos_sub_sigNeg_traceForm_X_sq_mul_X_sub_one :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 * (X - C 1) : ℝ[X])))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 * (X - C 1) : ℝ[X])))) = 2 := by
  rw [Polynomial.sigPos_sub_sigNeg_traceForm_adjoinRoot, roots_toFinset_X_sq_mul_X_sub_one]
  simp

/-- The Sturm sequence of `x² (x − 1)` and its derivative loses `2` sign variations from `-∞` to
`+∞`. -/
theorem signVariationsAtBot_sub_signVariationsAtTop_sturmSeq_X_sq_mul_X_sub_one :
    (Sturm.signVariationsAtBot (sturmSeq (X ^ 2 * (X - C 1) : ℝ[X])
        (derivative (X ^ 2 * (X - C 1)))) : ℤ) -
        Sturm.signVariationsAtTop (sturmSeq (X ^ 2 * (X - C 1) : ℝ[X])
          (derivative (X ^ 2 * (X - C 1)))) = 2 := by
  rw [Sturm.card_roots_toFinset_univ, roots_toFinset_X_sq_mul_X_sub_one]
  simp

end TauCeti.Examples.AdjoinRootSignature
