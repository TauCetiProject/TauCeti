/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Polynomials of conjugate growth

Let `σ` be a ring endomorphism of `ℂ`. A complex polynomial `Q` in finitely many variables has
*conjugate growth* `(T, L, w, A)` for `σ` (`MvPolynomial.HasConjugateGrowth`) if
`‖σ (Q z)‖ ≤ A * exp (w + L R)` whenever `∑ᵢ ‖σ (z i)‖ ^ 2 ≤ T (2 L + 2) R`: the conjugate of `Q`
grows at most like `exp (L R)` on the conjugated ball of squared radius `T (2 L + 2) R`.

* `MvPolynomial.hasConjugateGrowth_iff` unfolds the definition.
* `MvPolynomial.HasConjugateGrowth.nonneg` and `MvPolynomial.HasConjugateGrowth.mono`: the
  constant `A` is nonnegative, and `w` and `A` may be enlarged.
* `MvPolynomial.HasConjugateGrowth.norm_eval_rescale_rename_map_rescale_le`: if
  `‖σ c‖ ^ 2 ‖t‖ ^ 2 ≤ T`, the polynomial obtained from `Q` by rescaling by `c`, conjugating the
  coefficients by `σ`, renaming and rescaling by `t` grows at most like
  `A e^w exp (L / (2 L + 2) ∑ ‖ζ i‖ ^ 2)`. The exponent is below `1 / 2`, so such polynomials are
  integrable against the Gaussian `exp (-∑ ‖ζ i‖ ^ 2 / 2)`.

## Provenance

Adapted from `New.Parameters.HasConjugateGrowth` and
`New.Parameters.norm_eval_rename_map_aeval_mul_realVac_le` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the growth bound is stated against the
Gaussian; here it is a growth bound, for any renaming.
-/

public section

namespace MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- A polynomial `Q` has **conjugate growth** `(T, L, w, A)` for a ring endomorphism `σ` of `ℂ`
if `‖σ (Q z)‖ ≤ A * exp (w + L * R)` whenever `∑ᵢ ‖σ (z i)‖ ^ 2 ≤ T * (2 L + 2) * R`. -/
def HasConjugateGrowth (σ : ℂ →+* ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ) (L : ℕ) (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ), ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R →
    ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)

variable {σ : ℂ →+* ℂ} {Q : MvPolynomial ι ℂ} {T : ℝ} {L : ℕ} {w A : ℝ}

/-- The definition of `MvPolynomial.HasConjugateGrowth`. -/
theorem hasConjugateGrowth_iff : Q.HasConjugateGrowth σ T L w A ↔
    ∀ (z : ι → ℂ) (R : ℝ), ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R →
      ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R) :=
  Iff.rfl

/-- The constant `A` of a conjugate growth is nonnegative. -/
theorem HasConjugateGrowth.nonneg (hQ : Q.HasConjugateGrowth σ T L w A) : 0 ≤ A := by
  have h := (norm_nonneg _).trans (hasConjugateGrowth_iff.1 hQ 0 0 (by simp))
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

/-- A conjugate growth `(T, L, w, A)` is also a conjugate growth `(T, L, w', A')` for `w ≤ w'`
and `A ≤ A'`. -/
theorem HasConjugateGrowth.mono (hQ : Q.HasConjugateGrowth σ T L w A) {w' A' : ℝ} (hw : w ≤ w')
    (hA : A ≤ A') : Q.HasConjugateGrowth σ T L w' A' := by
  refine hasConjugateGrowth_iff.2 fun z R hz ↦ (hasConjugateGrowth_iff.1 hQ z R hz).trans ?_
  have : 0 ≤ A' := hQ.nonneg.trans hA
  gcongr

/-- **Growth of a rescaled conjugate.** If `Q` has conjugate growth `(T, L, w, A)` for `σ` and
`‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T`, then the polynomial obtained from `Q` by rescaling by `c`, conjugating
the coefficients by `σ`, renaming by `e.symm` and rescaling by `t` is bounded at `ζ` by
`A * exp w * exp (L / (2 L + 2) * ∑ ‖ζ k‖ ^ 2)`. -/
theorem HasConjugateGrowth.norm_eval_rescale_rename_map_rescale_le {κ : Type*} [Fintype κ]
    {σ : ℂ ≃+* ℂ} (hQ : Q.HasConjugateGrowth (σ : ℂ →+* ℂ) T L w A) (e : κ ≃ ι) {c t : ℂ}
    (hT : ‖σ c‖ ^ 2 * ‖t‖ ^ 2 ≤ T) (ζ : κ → ℂ) :
    ‖eval ζ (rescale (fun _ ↦ t) (rename e.symm (map (σ : ℂ →+* ℂ) (rescale (fun _ ↦ c) Q))))‖ ≤
      A * Real.exp w * Real.exp (L / (2 * L + 2) * ∑ k, ‖ζ k‖ ^ 2) := by
  set N : ℝ := ∑ k, ‖ζ k‖ ^ 2
  set z : ι → ℂ := fun i ↦ c * σ.symm (t * ζ (e.symm i))
  have hL : (0 : ℝ) < 2 * L + 2 := by positivity
  have hterm (i : ι) : ‖(σ : ℂ →+* ℂ) (z i)‖ ^ 2 = ‖σ c‖ ^ 2 * ‖t‖ ^ 2 * ‖ζ (e.symm i)‖ ^ 2 := by
    simp only [z, RingHom.coe_coe, map_mul, RingEquiv.apply_symm_apply, norm_mul, mul_pow,
      mul_assoc]
  have hz : ∑ i, ‖(σ : ℂ →+* ℂ) (z i)‖ ^ 2 ≤ T * (2 * L + 2) * (N / (2 * L + 2)) := by
    have hN : 0 ≤ N := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
      Equiv.sum_comp e.symm fun k ↦ ‖ζ k‖ ^ 2, mul_assoc T, mul_div_cancel₀ _ hL.ne']
    exact mul_le_mul_of_nonneg_right hT hN
  rw [eval_rescale_rename_map_rescale]
  calc ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * (N / (2 * L + 2))) :=
        hasConjugateGrowth_iff.1 hQ z _ hz
    _ = A * Real.exp w * Real.exp (L / (2 * L + 2) * N) := by
      rw [Real.exp_add, mul_assoc, mul_div_assoc', div_mul_eq_mul_div]

end MvPolynomial
