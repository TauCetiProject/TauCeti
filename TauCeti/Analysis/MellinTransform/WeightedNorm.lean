/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.MellinTransform.Basic

/-!
# The weighted norm of the Mellin spaces `X_c`

The Mellin transform is Mathlib's `mellin f s = ∫₀^∞ x^{s-1} f(x) dx`, with the convergence
predicate `MellinConvergent f s` (absolute integrability of the integrand on `(0, ∞)`). The space
`X_c` consists of functions that are a.e.-strongly measurable on `(0, ∞)` and satisfy
`∫₀^∞ x^{c-1} ‖f(x)‖ dx < ∞`. Its norm is recorded as the
extended-valued `mellinWeightedENorm c f`, which for an a.e.-strongly measurable `f` is `⊤` exactly
when `f ∉ X_c`, so it takes no junk value.

The definition and the two characterizations are adapted from B. Braams, `lean-SFIT`,
`SFIT/Mellin/Basic/WeightedNorm.lean` (<https://github.com/bjbraams/lean-SFIT>). Reference:
C. Bardaro, P. L. Butzer, I. Mantellini and G. Schmeisser, *Mellin Analysis, Transform Theory, and
Applications*, Birkhäuser, 2025, Definition 6.1 and Remark 6.2, p. 125, and Lemma 6.3, p. 126.

## Main results

* `TauCeti.mellinWeightedENorm`: the norm `‖f‖_{X_c} = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` in `ℝ≥0∞`.
* `TauCeti.mellinWeightedENorm_zero`, `TauCeti.mellinWeightedENorm_congr_ae`,
  `TauCeti.mellinWeightedENorm_add_le`, `TauCeti.mellinWeightedENorm_neg`,
  `TauCeti.mellinWeightedENorm_const_smul`: the norm laws (zero, a.e. congruence, triangle
  inequality, negation, homogeneity).
* `TauCeti.mellinWeightedENorm_eq_zero_iff`: definiteness; for a.e.-strongly measurable `f`, the
  norm vanishes iff `f = 0` a.e. on `(0, ∞)`.
* `TauCeti.mellinWeightedENorm_eq_lintegral_eNorm`: `‖f‖_{X_{Re s}}` is the lower integral of the
  extended norm of the Mellin integrand at `s`.
* `MellinConvergent.mellinWeightedENorm_lt_top`: a function in `X_{Re s}` has finite norm.
* `TauCeti.mellinConvergent_iff_mellinWeightedENorm_lt_top`: for a.e.-strongly measurable `f`,
  `f ∈ X_{Re s}` iff the norm is finite.
* `TauCeti.eNorm_mellin_le_mellinWeightedENorm`: `‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}` for all `f` and `s`.
-/

public section

open Set MeasureTheory Complex
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

namespace TauCeti

/-- The weighted norm `‖f‖_{X_c} = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` of the Mellin space `X_c`, as an
extended nonnegative real. For an a.e.-strongly measurable `f` it is `⊤` exactly when `f ∉ X_c`
(`TauCeti.mellinConvergent_iff_mellinWeightedENorm_lt_top`). -/
noncomputable def mellinWeightedENorm (c : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ

/-- Unfolding lemma for `TauCeti.mellinWeightedENorm`. -/
theorem mellinWeightedENorm_def (c : ℝ) (f : ℝ → E) :
    mellinWeightedENorm c f = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ :=
  (rfl)

/-- The zero function has weighted norm `0`. -/
@[simp]
theorem mellinWeightedENorm_zero (c : ℝ) : mellinWeightedENorm c (0 : ℝ → E) = 0 := by
  simp [mellinWeightedENorm]

/-- The weighted norm only depends on the a.e. class of `f` on `(0, ∞)`. -/
theorem mellinWeightedENorm_congr_ae {f g : ℝ → E} (c : ℝ)
    (h : f =ᵐ[volume.restrict (Ioi 0)] g) : mellinWeightedENorm c f = mellinWeightedENorm c g :=
  lintegral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- **Definiteness of the weighted norm**: for `f` a.e.-strongly measurable on `(0, ∞)`,
`‖f‖_{X_c} = 0` exactly when `f = 0` almost everywhere on `(0, ∞)`. -/
theorem mellinWeightedENorm_eq_zero_iff {f : ℝ → E} (c : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    mellinWeightedENorm c f = 0 ↔ f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mellinWeightedENorm_congr_ae c h).trans (mellinWeightedENorm_zero c)⟩
  rw [mellinWeightedENorm_def] at h
  have h0 := (lintegral_eq_zero_iff'
    ((Measurable.ennreal_ofReal (by fun_prop)).aemeasurable.mul hf.eNorm)).1 h
  filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have hw : ENNReal.ofReal (x ^ (c - 1)) ≠ 0 := by
    simpa using Real.rpow_pos_of_pos hx0 (c - 1)
  simpa using (mul_eq_zero.1 hx).resolve_left hw

/-- The weighted norm is invariant under negation. -/
@[simp]
theorem mellinWeightedENorm_neg (c : ℝ) (f : ℝ → E) :
    mellinWeightedENorm c (-f) = mellinWeightedENorm c f := by
  simp [mellinWeightedENorm_def]

/-- Triangle inequality for the weighted norm, for `f` a.e.-strongly measurable on `(0, ∞)`. -/
theorem mellinWeightedENorm_add_le {f : ℝ → E} (g : ℝ → E) (c : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    mellinWeightedENorm c (f + g) ≤ mellinWeightedENorm c f + mellinWeightedENorm c g := by
  simp only [mellinWeightedENorm_def]
  calc _ ≤ ∫⁻ x in Ioi 0, (ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ +
          ENNReal.ofReal (x ^ (c - 1)) * ‖g x‖ₑ) :=
        lintegral_mono fun x ↦ by rw [← mul_add]; gcongr; exact eNorm_add_le _ _
    _ = _ := lintegral_add_left'
        ((Measurable.ennreal_ofReal (by fun_prop)).aemeasurable.mul hf.eNorm) _

/-- Homogeneity of the weighted norm: `‖k • f‖_{X_c} = ‖k‖ₑ * ‖f‖_{X_c}`. -/
theorem mellinWeightedENorm_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : ℝ) (k : 𝕜) (f : ℝ → E) :
    mellinWeightedENorm c (k • f) = ‖k‖ₑ * mellinWeightedENorm c f := by
  simp only [mellinWeightedENorm_def, Pi.smul_apply, eNorm_smul, mul_left_comm _ ‖k‖ₑ]
  exact lintegral_const_mul' _ _ eNorm_ne_top

/-- The norm of `X_c` is the `L¹(ℝ)` norm of `x ^ c g(x)` in the variable `u = -log x`. -/
theorem eLpNorm_one_exp_neg_rpow_smul [NormedSpace ℝ E] {g : ℝ → E} (c : ℝ)
    (hg : AEStronglyMeasurable g multHaar) :
    eLpNorm (fun u ↦ Real.exp (-u) ^ c • g (Real.exp (-u))) 1 volume =
      mellinWeightedENorm c g := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ c • g x) multHaar :=
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ c).aestronglyMeasurable.smul hg
  rw [eLpNorm_comp_exp_neg fun x ↦ x ^ c • g x, eLpNorm_one_eq_lintegral_eNorm hm,
    mellinWeightedENorm_def, lintegral_multHaar_eq_setLIntegral]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hx.ne', inv_mul_eq_div]

variable [NormedSpace ℂ E]

/-- The weighted norm on the line `Re s` is the lower integral of the extended norm of the Mellin
integrand `x ↦ x^{s-1} f(x)` over `(0, ∞)`. -/
theorem mellinWeightedENorm_eq_lintegral_eNorm (f : ℝ → E) (s : ℂ) :
    mellinWeightedENorm s.re f = ∫⁻ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • f x‖ₑ := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [eNorm_smul, ← ofReal_norm ((x : ℂ) ^ (s - 1)), norm_cpow_eq_rpow_re_of_pos hx, sub_re,
    one_re]

/-- A function in `X_{Re s}` has finite weighted norm `‖f‖_{X_{Re s}}`. No measurability
hypothesis is needed. -/
theorem _root_.MellinConvergent.mellinWeightedENorm_lt_top {f : ℝ → E} {s : ℂ}
    (h : MellinConvergent f s) : mellinWeightedENorm s.re f < ⊤ :=
  mellinWeightedENorm_eq_lintegral_eNorm f s ▸ h.hasFiniteIntegral

/-- For a.e.-strongly measurable `f`, the Mellin transform converges absolutely at `s` exactly
when the weighted norm `‖f‖_{X_{Re s}}` is finite. -/
theorem mellinConvergent_iff_mellinWeightedENorm_lt_top {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (s : ℂ) :
    MellinConvergent f s ↔ mellinWeightedENorm s.re f < ⊤ := by
  refine ⟨MellinConvergent.mellinWeightedENorm_lt_top, fun h ↦ ?_⟩
  rw [mellinWeightedENorm_eq_lintegral_eNorm] at h
  exact ⟨hf.cpow_smul _, h⟩

/-- The Mellin transform is bounded by the weighted norm on its line:
`‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}`. No convergence hypothesis is needed: off `X_{Re s}` the transform
is `0`. -/
theorem eNorm_mellin_le_mellinWeightedENorm (f : ℝ → E) (s : ℂ) :
    ‖mellin f s‖ₑ ≤ mellinWeightedENorm s.re f := by
  rw [mellinWeightedENorm_eq_lintegral_eNorm, mellin]
  exact eNorm_integral_le_lintegral_eNorm _

end TauCeti
