/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Gegenbauer normalization of the Jacobi norm

The ultraspherical polynomial with parameter `λ` is the Jacobi polynomial with parameters
`λ - 1/2, λ - 1/2`, multiplied by `(2λ)ₙ / (λ + 1/2)ₙ`. Consequently its squared norm is the
Jacobi squared norm multiplied by the square of this ratio. This file identifies that product
with the positive squared norm `Polynomial.gegenbauerNormSq λ n`, given by
`π 2^(1-2λ) Γ(n+2λ) / (n! (n+λ) Γ(λ)²)` throughout the orthogonality range
`-1/2 < λ`, `λ ≠ 0`, including negative `λ` and degree zero.

The identity supplies the normalization constant needed when transferring Jacobi orthogonality
to Gegenbauer polynomials. It concerns the existing Jacobi norm and rising factorials, and does
not require a choice of definition for the Gegenbauer family.

## References

* NIST Digital Library of Mathematical Functions, Table 18.3.1 and equation 18.7.1.
* G. Szegő, *Orthogonal Polynomials*, Chapter IV.
-/

public section

open Polynomial Real

namespace Polynomial

/-- The squared norm of the degree-`n` Gegenbauer polynomial for the weight
`(1 - x²)^(λ - 1/2)` on `(-1, 1)` when `-1/2 < λ` and `λ ≠ 0` (DLMF Table 18.3.1). -/
noncomputable def gegenbauerNormSq (lam : ℝ) (n : ℕ) : ℝ :=
  Real.pi * 2 ^ (1 - 2 * lam) * Gamma (n + 2 * lam) /
    (n.factorial * (n + lam) * Gamma lam ^ 2)

/-- The Gamma formula for the Gegenbauer squared norm. -/
theorem gegenbauerNormSq_def (lam : ℝ) (n : ℕ) :
    gegenbauerNormSq lam n =
      Real.pi * 2 ^ (1 - 2 * lam) * Gamma (n + 2 * lam) /
        (n.factorial * (n + lam) * Gamma lam ^ 2) :=
  (rfl)

end Polynomial

namespace TauCeti

/-- Rescaling the symmetric Jacobi norm by the squared Gegenbauer-to-Jacobi factor gives the
classical Gegenbauer norm constant, also for `-1/2 < λ < 0` and at degree zero. -/
theorem jacobiNormSq_mul_sq_ascPochhammer_div {lam : ℝ} (hlam : -1 / 2 < lam)
    (hzero : lam ≠ 0) (n : ℕ) :
    jacobiNormSq (lam - 1 / 2) (lam - 1 / 2) n *
        ((ascPochhammer ℝ n).eval (2 * lam) /
          (ascPochhammer ℝ n).eval (lam + 1 / 2)) ^ 2 =
      gegenbauerNormSq lam n := by
  rw [gegenbauerNormSq_def]
  have hpole : ∀ k : ℕ, 2 * lam ≠ -k :=
    ne_neg_natCast_of_neg_one_lt_of_ne_zero (by linarith) (mul_ne_zero two_ne_zero hzero)
  have hhalf : ∀ k : ℕ, lam + 1 / 2 ≠ -k := fun k => by
    linarith [k.cast_nonneg (α := ℝ)]
  have hgam : Gamma lam ≠ 0 :=
    Gamma_ne_zero (ne_neg_natCast_of_neg_one_lt_of_ne_zero (by linarith) hzero)
  have htwo : Gamma (2 * lam) ≠ 0 := Gamma_ne_zero hpole
  have hu : Gamma (lam + 1 / 2 + n) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [n.cast_nonneg (α := ℝ)])).ne'
  have hv : Gamma (2 * lam + n) ≠ 0 := by
    apply Gamma_ne_zero
    intro k hk
    exact hpole (k + n) (by push_cast; linarith)
  have hn : (n : ℝ) + lam ≠ 0 := by
    intro h
    exact hpole (2 * n) (by push_cast; linarith)
  have hpow : (2 : ℝ) ^ (2 * lam) * 2 ^ (1 - 2 * lam) = 2 := by
    rw [← rpow_add two_pos]
    norm_num
  have hdup := congrArg (fun x : ℝ => x ^ 2) (Gamma_mul_Gamma_add_half lam)
  simp only [mul_pow, sq_sqrt Real.pi_pos.le] at hdup
  have hconst : (2 : ℝ) ^ (2 * lam) * Gamma (lam + 1 / 2) ^ 2 /
      Gamma (2 * lam) ^ 2 = 2 * Real.pi * 2 ^ (1 - 2 * lam) / Gamma lam ^ 2 := by
    apply (div_eq_div_iff (pow_ne_zero 2 htwo) (pow_ne_zero 2 hgam)).2
    linear_combination (2 : ℝ) ^ (2 * lam) * hdup +
      (Gamma (2 * lam) ^ 2 * Real.pi * 2 ^ (1 - 2 * lam)) * hpow
  rw [← Gamma_add_nat_div_Gamma_eq _ hpole, ← Gamma_add_nat_div_Gamma_eq _ hhalf,
    jacobiNormSq_eq_div (by intro h; exact hn (by linarith))]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hnorm : (lam - 1 / 2) + (lam - 1 / 2) + 1 = 2 * lam := by ring
  have hden : 2 * (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 =
      2 * (n + lam) := by ring
  have hnum : (n : ℝ) + (lam - 1 / 2) + 1 = lam + 1 / 2 + n := by ring
  have harg : (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = 2 * lam + n := by ring
  rw [hnorm, hden, hnum, harg, add_comm (n : ℝ) (2 * lam)]
  -- Keep the shifted Gamma value atomic while cancelling it from the norm and scale.
  generalize Gamma (lam + 1 / 2 + n) = u at hu ⊢
  calc
    _ = ((2 : ℝ) ^ (2 * lam) * Gamma (lam + 1 / 2) ^ 2 / Gamma (2 * lam) ^ 2) *
        (Gamma (2 * lam + n) / (2 * (n + lam) * n.factorial)) := by
      field_simp [htwo, hu, hv, hn, hfac]
    _ = _ := by
      rw [hconst]
      field_simp [hgam, hn, hfac]

end TauCeti

namespace Polynomial

open TauCeti

/-- The Gegenbauer squared norm in DLMF Table 18.3.1 is positive throughout the
orthogonality range, including degree zero when `-1/2 < λ < 0`. -/
theorem gegenbauerNormSq_pos {lam : ℝ} (hlam : -1 / 2 < lam) (h0 : lam ≠ 0) (n : ℕ) :
    0 < gegenbauerNormSq lam n := by
  rw [← jacobiNormSq_mul_sq_ascPochhammer_div hlam h0]
  have ha : -1 < lam - 1 / 2 := by linarith
  have hn := ascPochhammer_eval_ne_zero
    (ne_neg_natCast_of_neg_one_lt_of_ne_zero (by linarith) (mul_ne_zero two_ne_zero h0)) n
  have hd := (ascPochhammer_pos n (lam + 1 / 2) (by linarith)).ne'
  exact mul_pos (jacobiNormSq_pos ha ha n) (sq_pos_of_ne_zero (div_ne_zero hn hd))

end Polynomial
