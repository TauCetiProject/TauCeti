/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.LogBound
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Contraction
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Outer multipliers of Hardy spaces of the upper half-plane

Let `1 < p < ∞`, let `F ∈ H^p(ℂ₊)` have boundary function `f`, and let `O_h` be the outer function
with boundary log-modulus `h ∈ L¹(Π)`. If `|f| e^h ∈ L^p(ℝ)`, then `F O_h ∈ H^p(ℂ₊)`, its boundary
modulus is `|f| e^h`, and `‖F O_h‖_p = ‖|f| e^h‖_{L^p}`.

## Main results

* `TauCeti.MemUpperHalfPlaneHardy.norm_mul_upperHalfPlaneOuter_le`:
  `|F(z) O_h(z)| ≤ P[|f| e^h](z)` on `ℂ₊`.
* `TauCeti.MemUpperHalfPlaneHardy.mul_upperHalfPlaneOuter` and
  `TauCeti.MemUpperHalfPlaneHardy.mul_upperHalfPlaneOuter_iff`: `F O_h ∈ H^p(ℂ₊)`, exactly when
  `|f| e^h ∈ L^p(ℝ)`.
* `TauCeti.MemUpperHalfPlaneHardy.ae_tendsto_norm_mul_upperHalfPlaneOuter`: the nontangential
  boundary modulus of `F O_h` is `|f| e^h` almost everywhere.
* `TauCeti.MemUpperHalfPlaneHardy.upperHalfPlaneHardyNorm_mul_upperHalfPlaneOuter`: the norm
  identity.
* `TauCeti.exists_ae_tendsto_nontangentialFilter_upperHalfPlaneOuter`: if `e^{2h} ∈ L¹(Π)`, then
  `O_h` has a nontangential limit of modulus `e^{h(x)}` at almost every `x`.

The logarithmic bound `log |F| ≤ P[log |f|]` and `log |O_h| = P[h]` give
`|F O_h| ≤ exp P[log |f| + h]`, which is at most `P[|f| e^h]` by Jensen's inequality. The Poisson
integral does not increase the `L^p` norm of horizontal slices.

An outer function `c O_h` with `|c| = 1` changes `F O_h` by the constant `c`
(`TauCeti.MemUpperHalfPlaneHardy.const_smul`, `TauCeti.upperHalfPlaneHardyNorm_const_smul`).

The multiplier must be outer: `e^{-iz}` has boundary modulus `1`, but `e^{-iz} / (z + i)` is not in
`H²(ℂ₊)`.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II, §4.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

namespace MemUpperHalfPlaneHardy

variable {p : ℝ≥0∞} {F : ℂ → ℂ} {f : ℝ → ℂ} {h : ℝ → ℝ} {z : ℂ}

/-- **The pointwise bound for an outer multiplier**: `|F(z) O_h(z)| ≤ ∫ P(z, x) |f(x)| e^{h(x)} dx`
for `F ∈ H^p(ℂ₊)`, `1 < p < ∞`, with boundary function `f`, if `|f| e^h` is integrable for the
Poisson measure. -/
theorem norm_mul_upperHalfPlaneOuter_le (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure)
    (hfh : Integrable (fun x ↦ ‖f x‖ * Real.exp (h x)) upperHalfPlanePoissonMeasure)
    (hz : z ∈ upperHalfPlaneSet) :
    ‖F z * upperHalfPlaneOuter h z‖ ≤
      ∫ x, upperHalfPlanePoissonKernel z x * (‖f x‖ * Real.exp (h x)) := by
  have hz' : 0 < z.im := hz
  have hK (x : ℝ) : 0 ≤ upperHalfPlanePoissonKernel z x :=
    upperHalfPlanePoissonKernel_nonneg hz'.le x
  by_cases hFz : F z = 0
  · rw [hFz, zero_mul, norm_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (hK x) (by positivity)
  have hf0 := hF.ae_ne_zero_of_ae_tendsto_slice hp hp_top hlim ⟨z, hz, hFz⟩
  have hlog := hF.integrable_log_norm_of_ae_tendsto_slice hp hp_top hlim
  -- the harmonic measure `P(z, x) dx`
  have hKm : AEMeasurable (upperHalfPlanePoissonKernel z) :=
    (measurable_upperHalfPlanePoissonKernel z).aemeasurable
  have hK0 : 0 ≤ᵐ[volume] upperHalfPlanePoissonKernel z := .of_forall hK
  set μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)
  have : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_withDensity_ofReal hK0
    (integral_upperHalfPlanePoissonKernel hz')
  have hμ {g : ℝ → ℝ} (hg : Integrable g upperHalfPlanePoissonMeasure) : Integrable g μ :=
    (MeasureTheory.integrable_withDensity_ofReal_iff hKm hK0).2
      (integrable_upperHalfPlanePoissonKernel_smul hg z)
  have hexp : (fun x ↦ ‖f x‖ * Real.exp (h x)) =ᵐ[μ]
      fun x ↦ Real.exp (Real.log ‖f x‖ + h x) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le (hf0.mono fun x hx ↦ ?_)
    simp only [Real.exp_add, Real.exp_log (norm_pos_iff.2 hx)]
  have hint (g : ℝ → ℝ) : ∫ x, upperHalfPlanePoissonKernel z x * g x = ∫ x, g x ∂μ :=
    (MeasureTheory.integral_withDensity_ofReal hKm hK0 g).symm
  calc ‖F z * upperHalfPlaneOuter h z‖
      = Real.exp (Real.log ‖F z‖ + ∫ x, h x ∂μ) := by
        rw [norm_mul, norm_upperHalfPlaneOuter hh, hint, Real.exp_add,
          Real.exp_log (norm_pos_iff.2 hFz)]
    _ ≤ Real.exp (∫ x, (Real.log ‖f x‖ + h x) ∂μ) := by
        rw [integral_add (hμ hlog) (hμ hh), ← hint fun x ↦ Real.log ‖f x‖]
        gcongr
        exact hF.log_norm_le_integral_of_ae_tendsto_slice hp hp_top hlim hz hFz
    _ ≤ ∫ x, Real.exp (Real.log ‖f x‖ + h x) ∂μ :=
        convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (.of_forall fun _ ↦ mem_univ _) ((hμ hlog).add (hμ hh)) ((hμ hfh).congr hexp)
    _ = _ := by rw [hint, integral_congr_ae hexp]

/-- A function in `L^p(ℝ)`, `1 ≤ p`, is integrable for the Poisson measure. -/
private theorem integrable_poissonMeasure_of_memLp {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : MemLp g p) (hp : 1 ≤ p) : Integrable g upperHalfPlanePoissonMeasure :=
  (hg.mono_measure upperHalfPlanePoissonMeasure_le_volume).integrable hp

/-- The slices of `F O_h` have `L^p` norm at most that of `|f| e^h`. -/
private theorem upperHalfPlaneHardyNorm_mul_upperHalfPlaneOuter_le
    (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure)
    (hfh : MemLp (fun x ↦ ‖f x‖ * Real.exp (h x)) p) :
    upperHalfPlaneHardyNorm p (fun z ↦ F z * upperHalfPlaneOuter h z) ≤
      eLpNorm (fun x ↦ ‖f x‖ * Real.exp (h x)) p := by
  set u : ℝ → ℝ := fun x ↦ ‖f x‖ * Real.exp (h x)
  have hd := hF.differentiableOn.mul (differentiableOn_upperHalfPlaneOuter hh)
  refine upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_
  have hmem (x : ℝ) : (x : ℂ) + y * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hy
  calc eLpNorm (fun x : ℝ ↦ F (x + y * I) * upperHalfPlaneOuter h (x + y * I)) p
      ≤ eLpNorm
          (fun x : ℝ ↦ upperHalfPlanePoissonIntegralFun (fun s ↦ (u s : ℂ)) (x + y * I)) p := by
        refine eLpNorm_mono
          (hd.continuousOn.comp_continuous (by fun_prop) hmem).aestronglyMeasurable fun x ↦ ?_
        refine (hF.norm_mul_upperHalfPlaneOuter_le hp hp_top hlim hh
          (integrable_poissonMeasure_of_memLp hfh hp.le) (hmem x)).trans ?_
        rw [upperHalfPlanePoissonIntegralFun_def]
        simp_rw [real_smul, ← ofReal_mul]
        rw [integral_complex_ofReal, norm_real]
        exact le_abs_self _
    _ ≤ eLpNorm (fun s ↦ (u s : ℂ)) p := eLpNorm_upperHalfPlanePoissonIntegralFun_add_mul_I_le
        hfh.ofReal.aestronglyMeasurable hp.le hy
    _ = eLpNorm u p := eLpNorm_congr_norm_ae
        hfh.ofReal.aestronglyMeasurable hfh.aestronglyMeasurable (.of_forall fun x ↦ norm_real _)

/-- **Outer multipliers.** Let `1 < p < ∞`, `F ∈ H^p(ℂ₊)` with boundary function `f`, and
`h ∈ L¹(Π)`. If `|f| e^h ∈ L^p(ℝ)`, then `F O_h ∈ H^p(ℂ₊)`. -/
theorem mul_upperHalfPlaneOuter (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure)
    (hfh : MemLp (fun x ↦ ‖f x‖ * Real.exp (h x)) p) :
    MemUpperHalfPlaneHardy p fun z ↦ F z * upperHalfPlaneOuter h z :=
  (memUpperHalfPlaneHardy_iff _ _).2
    ⟨hF.differentiableOn.mul (differentiableOn_upperHalfPlaneOuter hh),
      (hF.upperHalfPlaneHardyNorm_mul_upperHalfPlaneOuter_le hp hp_top hlim hh hfh).trans_lt
        hfh.eLpNorm_lt_top⟩

/-- **The boundary modulus of `F O_h` is `|f| e^h`**: at almost every `x`, `|F O_h|` tends to
`|f(x)| e^{h(x)}` nontangentially, through cones of every aperture. -/
theorem ae_tendsto_norm_mul_upperHalfPlaneOuter (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure) :
    ∀ᵐ x : ℝ, ∀ α : ℝ, Tendsto (fun z ↦ ‖F z * upperHalfPlaneOuter h z‖) (nontangentialFilter α x)
      (𝓝 (‖f x‖ * Real.exp (h x))) := by
  obtain ⟨g, -, hg, -⟩ :=
    hF.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter hp hp_top
  filter_upwards [hlim, hg, ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh]
    with x hx hgx hOx α
  rw [tendsto_nhds_unique hx (tendsto_vertical_of_tendsto_nontangentialFilter one_pos (hgx 1))]
  simpa only [norm_mul] using (hgx α).norm.mul (hOx α)

/-- **The norm identity for outer multipliers**: `‖F O_h‖_p = ‖|f| e^h‖_{L^p}`, for `F ∈ H^p(ℂ₊)`
with boundary function `f`, `1 < p < ∞`, and `h ∈ L¹(Π)`. Both sides are infinite when
`|f| e^h ∉ L^p(ℝ)`. -/
theorem upperHalfPlaneHardyNorm_mul_upperHalfPlaneOuter (hF : MemUpperHalfPlaneHardy p F)
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure) :
    upperHalfPlaneHardyNorm p (fun z ↦ F z * upperHalfPlaneOuter h z) =
      eLpNorm (fun x ↦ ‖f x‖ * Real.exp (h x)) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  by_cases hG : MemUpperHalfPlaneHardy p fun z ↦ F z * upperHalfPlaneOuter h z
  · obtain ⟨g, -, hg, hnorm⟩ :=
      hG.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter hp hp_top
    rw [hnorm]
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable g)
      ((hF.memLp_of_ae_tendsto_slice hp0 hlim).aestronglyMeasurable.norm.mul
        (Real.continuous_exp.comp_aestronglyMeasurable
          (aestronglyMeasurable_of_integrable_upperHalfPlanePoissonMeasure hh))) ?_
    filter_upwards [hg, hF.ae_tendsto_norm_mul_upperHalfPlaneOuter hp hp_top hlim hh] with x hgx hx
    have := nontangentialFilter_neBot one_pos x
    rw [tendsto_nhds_unique (hgx 1).norm (hx 1), Real.norm_of_nonneg (by positivity)]
  · have h1 : upperHalfPlaneHardyNorm p (fun z ↦ F z * upperHalfPlaneOuter h z) = ∞ :=
      not_lt_top_iff.1 fun hlt ↦ hG ((memUpperHalfPlaneHardy_iff _ _).2
        ⟨hF.differentiableOn.mul (differentiableOn_upperHalfPlaneOuter hh), hlt⟩)
    have h2 : eLpNorm (fun x ↦ ‖f x‖ * Real.exp (h x)) p = ∞ := not_lt_top_iff.1 fun hlt ↦
      hG (hF.mul_upperHalfPlaneOuter hp hp_top hlim hh ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hlt))
    rw [h1, h2]

/-- For `F ∈ H^p(ℂ₊)` with boundary function `f`, `1 < p < ∞`, and `h ∈ L¹(Π)`, `F O_h ∈ H^p(ℂ₊)`
exactly when `|f| e^h ∈ L^p(ℝ)`. -/
theorem mul_upperHalfPlaneOuter_iff (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hh : Integrable h upperHalfPlanePoissonMeasure) :
    MemUpperHalfPlaneHardy p (fun z ↦ F z * upperHalfPlaneOuter h z) ↔
      MemLp (fun x ↦ ‖f x‖ * Real.exp (h x)) p :=
  ⟨fun hG ↦ (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    (hF.upperHalfPlaneHardyNorm_mul_upperHalfPlaneOuter hp hp_top hlim hh ▸
      hG.upperHalfPlaneHardyNorm_lt_top), hF.mul_upperHalfPlaneOuter hp hp_top hlim hh⟩

end MemUpperHalfPlaneHardy

/-! ### Boundary values of outer functions -/

variable {h : ℝ → ℝ}

/-- The Cauchy kernel `z ↦ 1 / (z + i)` is in `H²(ℂ₊)`. -/
private theorem memUpperHalfPlaneHardy_two_inv_add_I :
    MemUpperHalfPlaneHardy 2 fun z ↦ (z + I)⁻¹ := by
  refine .of_eLpNorm_le (C := ENNReal.ofReal √π) (fun z hz ↦ ?_) ENNReal.ofReal_lt_top
    fun y hy ↦ ?_
  · exact ((differentiableAt_id.add_const I).inv
      (add_I_ne_zero_of_im_nonneg (le_of_lt hz))).differentiableWithinAt
  · have him : (-((y + 1 : ℝ) * I) : ℂ).im = -(y + 1) := by simp
    have h := eLpNorm_inv_ofReal_sub (w := -((y + 1 : ℝ) * I)) (by rw [him]; linarith)
    have he (x : ℝ) : (x : ℂ) - -((y + 1 : ℝ) * I) = x + y * I + I := by push_cast; ring
    simp_rw [he] at h
    rw [h, him, abs_neg, abs_of_pos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le (by linarith)))

/-- If `h` and `e^{2h}` are integrable for the Poisson measure, then `O_h / (z + i) ∈ H²(ℂ₊)`. -/
theorem memUpperHalfPlaneHardy_two_inv_add_I_mul_upperHalfPlaneOuter
    (hh : Integrable h upperHalfPlanePoissonMeasure)
    (h2 : Integrable (fun x ↦ Real.exp (2 * h x)) upperHalfPlanePoissonMeasure) :
    MemUpperHalfPlaneHardy 2 fun z ↦ (z + I)⁻¹ * upperHalfPlaneOuter h z := by
  refine memUpperHalfPlaneHardy_two_inv_add_I.mul_upperHalfPlaneOuter
    (f := fun x ↦ ((x : ℂ) + I)⁻¹) ENNReal.one_lt_two ENNReal.ofNat_ne_top
    (.of_forall fun x ↦ ?_) hh ?_
  · have hc : ContinuousAt (fun y : ℝ ↦ ((x : ℂ) + y * I + I)⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (add_I_ne_zero_of_im_nonneg (by simp))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hm : AEStronglyMeasurable h :=
      aestronglyMeasurable_of_integrable_upperHalfPlanePoissonMeasure hh
    have hi : Continuous fun x : ℝ ↦ ((x : ℂ) + I)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x ↦ add_I_ne_zero_of_im_nonneg (by simp)
    refine (memLp_two_iff_integrable_sq
      (hi.norm.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable hm))).2 ?_
    refine (integrable_upperHalfPlanePoissonMeasure_iff_integrable_smul.1 h2).congr
      (.of_forall fun x ↦ ?_)
    have hn : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
      simpa [Complex.sq_norm, add_comm] using normSq_add_mul_I x 1
    simp only [Pi.mul_apply, mul_pow, norm_inv, inv_pow, hn, smul_eq_mul, two_mul, Real.exp_add]
    ring

/-- **Boundary values of outer functions.** If `h` and `e^{2h}` are integrable for the Poisson
measure, then at almost every `x` the outer function `O_h` has a nontangential limit, through cones
of every aperture, and the limit has modulus `e^{h(x)}`. -/
theorem exists_ae_tendsto_nontangentialFilter_upperHalfPlaneOuter
    (hh : Integrable h upperHalfPlanePoissonMeasure)
    (h2 : Integrable (fun x ↦ Real.exp (2 * h x)) upperHalfPlanePoissonMeasure) :
    ∃ g : ℝ → ℂ, ∀ᵐ x, (∀ α : ℝ, Tendsto (upperHalfPlaneOuter h) (nontangentialFilter α x)
      (𝓝 (g x))) ∧ ‖g x‖ = Real.exp (h x) := by
  obtain ⟨w, -, hw, -⟩ := (memUpperHalfPlaneHardy_two_inv_add_I_mul_upperHalfPlaneOuter hh
    h2).exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter
      ENNReal.one_lt_two ENNReal.ofNat_ne_top
  refine ⟨fun x ↦ ((x : ℂ) + I) * w x, ?_⟩
  filter_upwards [hw, ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh] with x hx hnorm
  have hlim (α : ℝ) : Tendsto (upperHalfPlaneOuter h) (nontangentialFilter α x)
      (𝓝 (((x : ℂ) + I) * w x)) := by
    have hI : Tendsto (fun z : ℂ ↦ z + I) (nontangentialFilter α x) (𝓝 ((x : ℂ) + I)) :=
      (tendsto_id.mono_right (nontangentialFilter_le_nhds α x)).add_const I
    refine (hI.mul (hx α)).congr' ((eventually_im_pos_nontangentialFilter α x).mono fun z hz ↦ ?_)
    exact mul_inv_cancel_left₀ (add_I_ne_zero_of_im_nonneg hz.le) _
  have := nontangentialFilter_neBot one_pos x
  exact ⟨hlim, tendsto_nhds_unique (hlim 1).norm (hnorm 1)⟩

end TauCeti
