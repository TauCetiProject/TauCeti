/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Convolution.Basic
public import TauCeti.Analysis.MellinTransform.WeightedNorm
import TauCeti.Analysis.Convolution.Young

/-!
# Young's inequality for Mellin convolution

Logarithmic coordinates turn weighted Mellin convolution into additive convolution on `ℝ`,
so Young's inequality gives the weighted bound for every exponent from one to infinity.
-/

public section

open Complex MeasureTheory Set
open ContinuousLinearMap (lsmul)
open scoped Convolution ENNReal

namespace TauCeti

/-- **Young's inequality for the Mellin convolution**, with the weight `x ^ c`: for `1 ≤ p ≤ ∞` the
`Lᵖ(dx / x)` norm of `x ^ c (f ⋆ g)(x)` is at most that of `x ^ c f(x)` multiplied by
`∫₀^∞ x ^ (c - 1) ‖g(x)‖ dx`. Where the integral defining the convolution does not converge, its
value is `0`, so no integrability is needed. -/
theorem eLpNorm_rpow_smul_mellinConv_multHaar_le (f : ℝ → ℂ) {g : ℝ → ℂ} (c : ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    eLpNorm (fun x ↦ x ^ c • mellinConv f g x) p multHaar ≤
      eLpNorm (fun x ↦ x ^ c • f x) p multHaar * mellinWeightedENorm c g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hf : AEStronglyMeasurable (fun x ↦ x ^ c • f x) multHaar
  swap
  · -- Then the right-hand side is `∞`, unless `g = 0` almost everywhere on `(0, ∞)`.
    rw [eLpNorm_of_not_aestronglyMeasurable hf]
    rcases eq_or_ne (mellinWeightedENorm c g) 0 with h0 | h0
    · have hg0 := (mellinWeightedENorm_eq_zero_iff c hg).1 h0
      refine (eLpNorm_eq_zero_iff hp0).2 ?_ |>.trans_le zero_le
      filter_upwards [ae_pos_multHaar] with x hx
      simp [mellinConv_congr_ae (f₁ := f) .rfl hg0 hx]
    · simp [ENNReal.top_mul h0]
  have hg' : AEStronglyMeasurable g multHaar := aestronglyMeasurable_volume_Ioi_iff_multHaar.1 hg
  have hgw : AEStronglyMeasurable (fun x : ℝ ↦ x ^ c • g x) multHaar :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ c).aestronglyMeasurable.smul hg'
  have h := eLpNorm_convolution_le (lsmul ℂ ℂ)
    (hgw.comp_measurePreserving measurePreserving_exp_neg)
    (hf.comp_measurePreserving measurePreserving_exp_neg) hp
  simp only [Function.comp_def] at h
  rw [← eLpNorm_comp_exp_neg fun x ↦ x ^ c • mellinConv f g x,
    ← eLpNorm_comp_exp_neg fun x ↦ x ^ c • f x, mul_comm, ← hg'.eLpNorm_one_exp_neg_rpow_smul c,
    funext (exp_neg_rpow_smul_mellinConv f g c)]
  refine h.trans ?_
  gcongr
  exact mul_le_of_le_one_left zero_le (by simp [← ofReal_norm])

end TauCeti
