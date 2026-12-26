/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Contour.VerticalLineShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound

/-!
# The archimedean weight of Weil's explicit formula

Let `c ≥ 1/2` and let the complex test `H` be continuous on `1 - c ≤ Re s ≤ c`, holomorphic
in the interior and uniformly quadratically decaying in the height. Then
`TauCeti.LFunctions.integral_logDeriv_Gammaℝ_mul_add_one_sub_eq_integral_weilArchimedeanWeight_mul`
moves the integral of `(Γℝ′/Γℝ)(s) (H(s) + H(1-s))` from `Re s = c` to `Re s = 1/2`.
Reflecting the second summand gives the real weight `TauCeti.LFunctions.weilArchimedeanWeight`,
equal to `Re ψ(1/4 + iv/2) - log π`. This argument works without symmetry of the test.
The weight is continuous and even, and it is the sum of the values of `Γℝ′/Γℝ` at `1/2 + iv` and
`1/2 - iv` (`TauCeti.LFunctions.logDeriv_Gammaℝ_add_logDeriv_Gammaℝ_neg_eq_weilArchimedeanWeight`).

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), §12, (12.3), pp. 226–227, for the weight.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate Real

namespace TauCeti.LFunctions

open Contour

/-- The real weight multiplying the critical-line transform in Weil's explicit formula.
Here `v` is the imaginary part of the Mellin variable. -/
noncomputable def weilArchimedeanWeight (v : ℝ) : ℝ :=
  (digamma (1 / 4 + v / 2 * I)).re - Real.log π

/-- The archimedean weight in terms of the digamma function. -/
theorem weilArchimedeanWeight_apply (v : ℝ) :
    weilArchimedeanWeight v = (digamma (1 / 4 + v / 2 * I)).re - Real.log π := (rfl)

/-- The archimedean weight is continuous. -/
@[fun_prop]
theorem continuous_weilArchimedeanWeight : Continuous weilArchimedeanWeight := by
  simpa [funext weilArchimedeanWeight_apply, Function.comp_def, Pi.sub_def] using
    (continuous_re.comp ((continuous_digamma_ofReal_add_mul_I (σ := 1 / 4) (by norm_num)).comp
      (continuous_id.div_const 2))).sub (continuous_const (y := Real.log π))

/-- The logarithmic derivatives of the real gamma factor at the opposite heights `v` and `-v` on
the critical line add up to the archimedean weight at `v`. -/
theorem logDeriv_Gammaℝ_add_logDeriv_Gammaℝ_neg_eq_weilArchimedeanWeight (v : ℝ) :
    logDeriv Gammaℝ (1 / 2 + v * I) + logDeriv Gammaℝ (1 / 2 + (↑(-v) : ℂ) * I) =
      (weilArchimedeanWeight v : ℂ) := by
  have hc : (1 / 2 + (↑(-v) : ℂ) * I) = conj (1 / 2 + v * I) := by simp [map_ofNat]
  have hp := Gammaℝ_ne_zero_of_re_pos (s := 1 / 2 + v * I) (by norm_num)
  have harg : (1 / 2 + v * I) / 2 = 1 / 4 + v / 2 * I := by ring
  rw [weilArchimedeanWeight_apply, hc, logDeriv_Gammaℝ_conj, add_conj,
    logDeriv_Gammaℝ (ne_neg_two_mul_of_Gammaℝ_ne_zero hp), harg, sub_re, div_ofNat_re,
    div_ofNat_re, ofReal_re]
  push_cast
  ring

/-- The archimedean weight is even. -/
@[simp]
theorem weilArchimedeanWeight_neg (v : ℝ) :
    weilArchimedeanWeight (-v) = weilArchimedeanWeight v := by
  apply ofReal_injective
  rw [← logDeriv_Gammaℝ_add_logDeriv_Gammaℝ_neg_eq_weilArchimedeanWeight,
    ← logDeriv_Gammaℝ_add_logDeriv_Gammaℝ_neg_eq_weilArchimedeanWeight, neg_neg]
  exact add_comm _ _

/-- The archimedean integral of Weil's explicit formula for a complex test continuous on
`1 - c ≤ Re s ≤ c` with `c ≥ 1/2`, holomorphic in the interior and of uniform quadratic decay
in the height. The critical-line weight is real even for tests without symmetry. -/
theorem integral_logDeriv_Gammaℝ_mul_add_one_sub_eq_integral_weilArchimedeanWeight_mul
    {H : ℂ → ℂ} {c B : ℝ} (hc : 1 / 2 ≤ c)
    (hH : ContinuousOn H {s | s.re ∈ Icc (1 - c) c})
    (hHd : DifferentiableOn ℂ H {s | s.re ∈ Ioo (1 - c) c})
    (hB : ∀ s : ℂ, s.re ∈ Icc (1 - c) c → (1 + |s.im|) ^ 2 * ‖H s‖ ≤ B) :
    (∫ v : ℝ, logDeriv Gammaℝ (c + v * I) * (H (c + v * I) + H (1 - (c + v * I)))) =
      ∫ v : ℝ, (weilArchimedeanWeight v : ℂ) * H (1 / 2 + v * I) := by
  let Q := fun s ↦ H s + H (1 - s)
  have hleft : 1 - c ≤ 1 / 2 := by linarith
  have hsub := Icc_subset_Icc_left (b := c) hleft
  have href (s : ℂ) (hs : s.re ∈ Icc (1 / 2) c) : (1 - s).re ∈ Icc (1 - c) c := by
    rw [sub_re, one_re, sub_mem_Icc_iff_right, sub_sub_cancel]
    exact hsub hs
  have hH' : ContinuousOn H {s | s.re ∈ Icc (1 / 2) c} := hH.mono fun _ hs ↦ hsub hs
  have hQ : ContinuousOn Q {s | s.re ∈ Icc (1 / 2) c} :=
    hH'.add (hH.comp (continuousOn_const.sub continuousOn_id) (fun s hs ↦ href s hs))
  have hd : DifferentiableOn ℂ Q {s | s.re ∈ Ioo (1 / 2) c} := by
    refine (hHd.mono fun _ hs ↦ Ioo_subset_Ioo_left hleft hs).add
      (hHd.comp ((differentiableOn_const 1).sub differentiableOn_id) ?_)
    intro s hs
    simp only [mem_ofPred_eq, sub_re, one_re, sub_mem_Ioo_iff_right, sub_sub_cancel]
    exact Ioo_subset_Ioo_left hleft hs
  have hdec (s : ℂ) (hs : s.re ∈ Icc (1 / 2) c) : (1 + |s.im|) ^ 2 * ‖Q s‖ ≤ B + B := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add (hB s (hsub hs)) (by simpa using hB _ (href s hs))
  have hΓ : DifferentiableOn ℂ (logDeriv Gammaℝ) {s | s.re ∈ Icc (1 / 2) c} :=
    fun s hs ↦ (analyticAt_logDeriv_Gammaℝ (Gammaℝ_ne_zero_of_re_pos
      (one_half_pos.trans_le hs.1))).differentiableAt.differentiableWithinAt
  have hi {G : ℂ → ℂ} {A : ℝ} (hG : ContinuousOn G {s | s.re ∈ Icc (1 / 2) c})
      (hA : ∀ s : ℂ, s.re ∈ Icc (1 / 2) c → (1 + |s.im|) ^ 2 * ‖G s‖ ≤ A)
      (x : ℝ) (hx : x ∈ Icc (1 / 2) c) :
      Integrable fun v : ℝ ↦ logDeriv Gammaℝ (x + v * I) * G (x + v * I) :=
    integrable_logDeriv_Gammaℝ_add_mul_I_mul (one_half_pos.trans_le hx.1)
      (hG.comp_continuous (f := fun v : ℝ ↦ (x : ℂ) + v * I) (by fun_prop)
        (fun v ↦ by simpa using hx)).aestronglyMeasurable
      (B := A) (ae_of_all _ fun v ↦ by simpa using hA (x + v * I) (by simpa using hx))
  have hi' := hi hQ hdec _ (left_mem_Icc.mpr hc)
  have heq := integral_vertical_eq_of_differentiableOn
    (F := fun s ↦ logDeriv Gammaℝ s * Q s) hc (hΓ.continuousOn.mul hQ)
    ((hΓ.mono fun _ hs ↦ Ioo_subset_Icc_self hs).mul hd) (hi hQ hdec _ (right_mem_Icc.mpr hc)) hi'
    (tendsto_integral_logDeriv_Gammaℝ_mul one_half_pos hc fun s hs ↦
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) two_ne_zero) (norm_nonneg _)).trans
        (hdec s hs))
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at heq hi'
  rw [heq]
  -- Reflect only the summand with H(1-s), so that both copies of H have the same argument.
  have h₁ := hi (G := H) (A := B) hH' (fun s hs ↦ hB s (hsub hs)) _ (left_mem_Icc.mpr hc)
  push_cast at h₁
  simp only [Q, mul_add] at hi' ⊢
  have h₂ := (integrable_add_iff_integrable_right' h₁).mp hi'
  rw [integral_add h₁ h₂, ← integral_neg_eq_self
    (fun v : ℝ ↦ logDeriv Gammaℝ (1 / 2 + v * I) * H (1 - (1 / 2 + v * I))) volume,
    ← integral_add h₁ h₂.comp_neg]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hv : 1 - (1 / 2 + (↑(-v) : ℂ) * I) = 1 / 2 + v * I := by push_cast; ring
  simp only [hv, ← add_mul, logDeriv_Gammaℝ_add_logDeriv_Gammaℝ_neg_eq_weilArchimedeanWeight]

end TauCeti.LFunctions
