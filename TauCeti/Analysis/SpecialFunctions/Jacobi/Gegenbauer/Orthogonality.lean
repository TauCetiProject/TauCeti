/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Gegenbauer.Norm
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gegenbauer orthogonality and the normalized Hilbert basis

For `-1/2 < λ`, `λ ≠ 0`, the Gegenbauer polynomials are orthogonal on `(-1, 1)` for the
weight `(1 - x²)^(λ - 1/2)`. The squared norm in degree `n` is
`π 2^(1-2λ) Γ(n+2λ) / (n! (n+λ) Γ(λ)²)` (DLMF Table 18.3.1).

`Polynomial.gegenbauer_eq_smul_jacobi` (DLMF 18.7.1) transfers Jacobi orthogonality to
this normalization via `TauCeti.jacobiNormSq_mul_sq_ascPochhammer_div`. For `-1/2 < λ < 0`,
the scale is negative in every positive degree. To preserve the signs of the basis vectors,
we apply `Polynomial.exists_hilbertBasis_jacobiMeasure_of_orthogonal` directly to the
Gegenbauer family.
-/

public section

open MeasureTheory Real TauCeti

namespace Polynomial

/-- **Gegenbauer orthogonality** for the symmetric Jacobi measure of parameter
`λ - 1/2`, with the squared norm of DLMF Table 18.3.1. -/
theorem integral_gegenbauer_mul_gegenbauer {lam : ℝ} (hlam : -1 / 2 < lam) (h0 : lam ≠ 0)
    (m n : ℕ) :
    ∫ x, (gegenbauer lam m).eval x * (gegenbauer lam n).eval x
        ∂jacobiMeasure (lam - 1 / 2) (lam - 1 / 2) =
      if m = n then
        Real.pi * 2 ^ (1 - 2 * lam) * Gamma (n + 2 * lam) /
          (n.factorial * (n + lam) * Gamma lam ^ 2)
      else 0 := by
  have ha : -1 < lam - 1 / 2 := by linarith
  have hd (k : ℕ) := (ascPochhammer_pos k (lam + 1 / 2) (by linarith)).ne'
  rw [gegenbauer_eq_smul_jacobi lam m (hd m), gegenbauer_eq_smul_jacobi lam n (hd n)]
  simp only [eval_smul, smul_eq_mul, mul_mul_mul_comm (_ / _) _ (_ / _) _]
  rw [integral_const_mul, integral_jacobi_mul_jacobi_jacobiMeasure ha ha]
  split_ifs with hmn
  · subst m
    rw [← jacobiNormSq_mul_sq_ascPochhammer_div hlam h0, sq, mul_comm]
  · exact mul_zero _

/-- The Gegenbauer squared norm in DLMF Table 18.3.1 is positive throughout the
orthogonality range, including degree zero when `-1/2 < λ < 0`. -/
theorem gegenbauer_normSq_pos {lam : ℝ} (hlam : -1 / 2 < lam) (h0 : lam ≠ 0) (n : ℕ) :
    0 < Real.pi * 2 ^ (1 - 2 * lam) * Gamma (n + 2 * lam) /
      (n.factorial * (n + lam) * Gamma lam ^ 2) := by
  rw [← jacobiNormSq_mul_sq_ascPochhammer_div hlam h0]
  have ha : -1 < lam - 1 / 2 := by linarith
  have hn := ascPochhammer_eval_ne_zero
    (ne_neg_natCast_of_neg_one_lt_of_ne_zero (by linarith) (mul_ne_zero two_ne_zero h0)) n
  have hd := (ascPochhammer_pos n (lam + 1 / 2) (by linarith)).ne'
  exact mul_pos (jacobiNormSq_pos ha ha n) (sq_pos_of_ne_zero (div_ne_zero hn hd))

/-- The normalized Gegenbauer polynomials form a Hilbert basis for the weight
`(1 - x²)^(λ - 1/2)` on `(-1, 1)`. Each vector agrees almost everywhere with the polynomial
divided by the positive square root of its squared norm. -/
theorem exists_hilbertBasis_gegenbauer {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (hlam : -1 / 2 < lam)
    (h0 : lam ≠ 0) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2))), ∀ n : ℕ,
      ⇑(b n) =ᵐ[jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)] fun x =>
        algebraMap ℝ 𝕜 ((gegenbauer lam n).eval x / sqrt (Real.pi * 2 ^ (1 - 2 * lam) *
          Gamma (n + 2 * lam) / (n.factorial * (n + lam) * Gamma lam ^ 2))) := by
  have ha : -1 < lam - 1 / 2 := by linarith
  exact exists_hilbertBasis_jacobiMeasure_of_orthogonal ha ha (gegenbauer lam)
    (degree_gegenbauer_real (by linarith) h0) (gegenbauer_normSq_pos hlam h0)
    (integral_gegenbauer_mul_gegenbauer hlam h0)

end Polynomial
