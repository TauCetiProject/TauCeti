/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.PoissonSlices
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.LogBound
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Uniqueness
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.LogNorm

/-!
# The logarithmic bound for Hardy functions on the upper half-plane

Let `1 < p < ∞`, let `F ∈ H^p(ℂ₊)` and let `f` be its boundary function, the almost everywhere
limit of `F(x + iy)` as `y → 0⁺`. If `F` is not identically zero, then `f ≠ 0` almost everywhere,
`log |f|` is integrable for the Poisson measure `Π = dx / (1 + x ^ 2)`, and
`log |F(z)| ≤ P[log |f|](z)` at every `z ∈ ℂ₊`.

## Main results

* `TauCeti.MemUpperHalfPlaneHardy.ae_ne_zero_of_ae_tendsto_slice`: `f ≠ 0` almost everywhere if
  `F` is nonzero at some point of `ℂ₊`.
* `TauCeti.MemUpperHalfPlaneHardy.integrable_log_norm_of_ae_tendsto_slice`: `log |f| ∈ L¹(Π)`. With
  Lean's convention `log 0 = 0` this needs no hypothesis `F ≢ 0`.
* `TauCeti.MemUpperHalfPlaneHardy.log_norm_le_integral_of_ae_tendsto_slice`: the **logarithmic
  bound** `log |F(z)| ≤ ∫ P(z, x) log |f(x)| dx` where `F z ≠ 0`; at a zero of `F` the left side is
  `-∞`.

The vertical translates `F(· + iε)` are bounded, so the bound for bounded holomorphic functions
(`TauCeti.log_norm_le_integral_upperHalfPlanePoissonKernel_mul_log_norm`) applies to them. Their
restrictions to `ℝ` converge to `f` almost everywhere and in `L^p(ℝ)`, hence in `L¹(P(z, x) dx)`,
and the logarithmic integral is upper semicontinuous
(`TauCeti.ae_ne_zero_and_integrable_log_norm_and_le_of_tendsto`).

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II, §4.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

namespace MemUpperHalfPlaneHardy

variable {p : ℝ≥0∞} {F : ℂ → ℂ} {f : ℝ → ℂ} {z : ℂ}

/-- The harmonic measure `P(z, x) dx` is at most a multiple of Lebesgue measure. -/
private theorem exists_withDensity_upperHalfPlanePoissonKernel_le (hz : 0 < z.im) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x)) ≤
        C • volume := by
  refine ⟨ENNReal.ofReal (2 * (1 + z.re ^ 2) * max z.im z.im⁻¹ / π), ENNReal.ofReal_ne_top, ?_⟩
  rw [← withDensity_const]
  refine withDensity_mono (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_)
  exact (upperHalfPlanePoissonKernel_le hz.le x).trans
    (div_le_self (by positivity) (by nlinarith [sq_nonneg x]))

/-- A function integrable for the harmonic measure `P(z, x) dx` at one point `z` of the upper
half-plane is integrable for the Poisson measure. -/
private theorem integrable_poissonMeasure_of_integrable_withDensity {g : ℝ → ℝ} (hz : 0 < z.im)
    (hm : AEStronglyMeasurable g)
    (hg : Integrable g
      (volume.withDensity fun x ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z x))) :
    Integrable g upperHalfPlanePoissonMeasure := by
  have hfin : upperHalfPlanePoissonLIntegral (volume.withDensity fun x ↦ ‖g x‖ₑ) z ≠ ∞ := by
    rw [upperHalfPlanePoissonLIntegral_withDensity hm.eNorm]
    have := hg.2.ne
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal.aemeasurable hm.eNorm] at this
    simpa only [Pi.mul_apply, mul_comm] using this
  rw [integrable_upperHalfPlanePoissonMeasure_iff hm, lt_top_iff_ne_top, Ne,
    upperHalfPlanePoissonLIntegral_eq_top_iff (by simp)]
  rwa [Ne, upperHalfPlanePoissonLIntegral_eq_top_iff hz] at hfin

/-- The harmonic measure `μ = P(z, x) dx` of a point `z` of the upper half-plane: a probability
measure, at most a multiple of Lebesgue measure and with the same null sets, whose integrable
functions are those of the Poisson measure. -/
private theorem exists_harmonicMeasure (hz : 0 < z.im) :
    ∃ (μ : Measure ℝ) (C : ℝ≥0∞), IsProbabilityMeasure μ ∧ C ≠ ∞ ∧ μ ≤ C • volume ∧
      volume ≪ μ ∧
      (∀ g : ℝ → ℝ, AEStronglyMeasurable g →
        (Integrable g μ ↔ Integrable g upperHalfPlanePoissonMeasure)) ∧
      ∀ g : ℝ → ℝ, ∫ x, g x ∂μ = ∫ x, upperHalfPlanePoissonKernel z x * g x := by
  have hKm : AEMeasurable (upperHalfPlanePoissonKernel z) :=
    (measurable_upperHalfPlanePoissonKernel z).aemeasurable
  have hK0 : 0 ≤ᵐ[volume] upperHalfPlanePoissonKernel z :=
    .of_forall (upperHalfPlanePoissonKernel_nonneg hz.le)
  obtain ⟨C, hC, hμ⟩ := exists_withDensity_upperHalfPlanePoissonKernel_le hz
  refine ⟨_, C, MeasureTheory.isProbabilityMeasure_withDensity_ofReal hK0
    (integral_upperHalfPlanePoissonKernel hz), hC, hμ,
    withDensity_absolutelyContinuous' hKm.ennreal_ofReal
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (upperHalfPlanePoissonKernel_pos hz x)).ne'),
    fun g hm ↦ ⟨integrable_poissonMeasure_of_integrable_withDensity hz hm, fun hg ↦ ?_⟩,
    MeasureTheory.integral_withDensity_ofReal hKm hK0⟩
  exact (MeasureTheory.integrable_withDensity_ofReal_iff hKm hK0).2
    (integrable_upperHalfPlanePoissonKernel_smul hg z)

/-- There are heights `εₙ → 0⁺` with `F (z + i εₙ) ≠ 0`, if `F z ≠ 0`. -/
private theorem exists_seq_tendsto_and_ne_zero (hF : MemUpperHalfPlaneHardy p F)
    (hz : z ∈ upperHalfPlaneSet) (hFz : F z ≠ 0) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧ (∀ n, 0 < ε n ∧ F (z + ε n * I) ≠ 0) ∧
      Tendsto (fun n ↦ F (z + ε n * I)) atTop (𝓝 (F z)) := by
  have hcont : Tendsto (fun s : ℝ ↦ F (z + s * I)) (𝓝[>] 0) (𝓝 (F z)) := by
    have h1 : ContinuousAt F z := (hF.differentiableOn.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).continuousAt
    have h2 : Tendsto (fun s : ℝ ↦ z + s * I) (𝓝[>] 0) (𝓝 z) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    exact h1.tendsto.comp h2
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ F (z + s * I) ≠ 0 :=
    (eventually_mem_nhdsWithin.mono fun _ h ↦ mem_Ioi.1 h).and (hcont.eventually_ne hFz)
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hev)
  have hu' := hu.comp (tendsto_add_atTop_nat N)
  exact ⟨fun n ↦ u (n + N), hu', fun n ↦ hN _ (Nat.le_add_left N n), hcont.comp hu'⟩

/-- The slices of a Hardy function converge to the boundary function in `L¹(μ)`, for a probability
measure `μ` below a multiple of Lebesgue measure. -/
private theorem tendsto_eLpNorm_one_sub (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : μ ≤ C • volume)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) (hε0 : ∀ n, 0 < ε n) :
    Tendsto (fun n ↦ eLpNorm ((fun x : ℝ ↦ F (x + ε n * I)) - f) 1 μ) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h := ENNReal.Tendsto.const_mul (a := C ^ (1 / p).toReal)
    ((hF.tendsto_eLpNorm_sub_of_ae_tendsto_slice hp hp_top hlim).comp hε)
    (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ ?_
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp.le).trans
    ((eLpNorm_mono_measure _ hμ).trans_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top hp_top]
  · rfl
  · exact ((hF.memLp_slice hp0 (hε0 n)).sub
      (hF.memLp_of_ae_tendsto_slice hp0 hlim)).aestronglyMeasurable

/-- The logarithmic bound for a vertical translate `F(· + is)`, `s > 0`, of a Hardy function, with
the integrability and the nonvanishing of its restriction to `ℝ`. -/
private theorem log_norm_add_mul_I_le (hF : MemUpperHalfPlaneHardy p F) (hp : 0 < p)
    (hp_top : p ≠ ∞) (hz : z ∈ upperHalfPlaneSet) {s : ℝ} (hs : 0 < s) (hFz : F (z + s * I) ≠ 0) :
    (∀ᵐ x : ℝ, F (x + s * I) ≠ 0) ∧
      Integrable (fun x : ℝ ↦ Real.log ‖F (x + s * I)‖) upperHalfPlanePoissonMeasure ∧
      Real.log ‖F (z + s * I)‖ ≤
        ∫ x : ℝ, upperHalfPlanePoissonKernel z x * Real.log ‖F (x + s * I)‖ := by
  have hd := hF.differentiableOn_add_mul_I hs
  have hd' := hd.mono fun w (hw : w ∈ upperHalfPlaneSet) ↦ mem_ofPred.2 (le_of_lt hw)
  have hb : ∀ w ∈ upperHalfPlaneSet, ‖F (w + s * I)‖ ≤ _ := fun w hw ↦
    hF.norm_add_mul_I_le hp hp_top hs hw
  have hbd := upperHalfPlaneBoundaryFun_eq_of_continuousOn hd.continuousOn
  have h1 := ae_upperHalfPlaneBoundaryFun_ne_zero hd' hb ⟨z, hz, hFz⟩
  have h2 := integrable_upperHalfPlanePoissonMeasure_log_norm_upperHalfPlaneBoundaryFun hd' hb
  have h3 := log_norm_le_integral_upperHalfPlanePoissonKernel_mul_log_norm hd' hb hz hFz
  simp only [hbd] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The three statements of this file at a point `z` with `F z ≠ 0`. -/
private theorem log_bound_aux (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p) (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : z ∈ upperHalfPlaneSet) (hFz : F z ≠ 0) :
    (∀ᵐ x, f x ≠ 0) ∧ Integrable (fun x ↦ Real.log ‖f x‖) upperHalfPlanePoissonMeasure ∧
      Real.log ‖F z‖ ≤ ∫ x, upperHalfPlanePoissonKernel z x * Real.log ‖f x‖ := by
  have hz' : 0 < z.im := hz
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hf := hF.memLp_of_ae_tendsto_slice hp0 hlim
  obtain ⟨ε, hε, hεne, hεz⟩ := hF.exists_seq_tendsto_and_ne_zero hz hFz
  obtain ⟨μ, C, _, hC, hμ, hvμ, hint, hμK⟩ := exists_harmonicMeasure hz'
  have hμv : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hμ
  have hLp (g : ℝ → ℂ) (hg : MemLp g p) : Integrable g μ := by
    have h : MemLp g p μ := (hg.smul_measure hC).mono_measure hμ
    exact h.integrable hp.le
  have hlogm (g : ℝ → ℂ) (hg : MemLp g p) : AEStronglyMeasurable fun x ↦ Real.log ‖g x‖ :=
    hg.aestronglyMeasurable.norm.aemeasurable.log.aestronglyMeasurable
  have hslice n := hF.memLp_slice hp0 (hεne n).1
  have hbd n := hF.log_norm_add_mul_I_le (zero_lt_one.trans hp) hp_top hz (hεne n).1 (hεne n).2
  obtain ⟨h0, hi, hle⟩ := ae_ne_zero_and_integrable_log_norm_and_le_of_tendsto
    (fun n ↦ hLp _ (hslice n)) (hLp f hf)
    (hF.tendsto_eLpNorm_one_sub hp hp_top hlim hC hμ hε fun n ↦ (hεne n).1)
    (hμv.ae_le (hlim.mono fun x hx ↦ hx.comp hε)) (fun n ↦ hμv.ae_le (hbd n).1)
    (fun n ↦ (hint _ (hlogm _ (hslice n))).2 (hbd n).2.1)
    (hεz.norm.log (norm_ne_zero_iff.2 hFz)) (fun n ↦ (hbd n).2.2.trans_eq (hμK _).symm)
  exact ⟨hvμ.ae_le h0, (hint _ (hlogm f hf)).1 hi, hle.trans_eq (hμK _)⟩

/-- **The boundary function of a nonzero Hardy function is nonzero almost everywhere.** For
`1 < p < ∞`, if `F ∈ H^p(ℂ₊)` is nonzero at some point of `ℂ₊`, then its boundary function `f` is
nonzero almost everywhere. -/
theorem ae_ne_zero_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (h₀ : ∃ z ∈ upperHalfPlaneSet, F z ≠ 0) : ∀ᵐ x, f x ≠ 0 :=
  let ⟨_, hz, hFz⟩ := h₀
  (hF.log_bound_aux hp hp_top hlim hz hFz).1

/-- For `1 < p < ∞` and `F ∈ H^p(ℂ₊)` with boundary function `f`, `log |f|` is integrable for the
Poisson measure `dx / (1 + x ^ 2)`. -/
theorem integrable_log_norm_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    Integrable (fun x ↦ Real.log ‖f x‖) upperHalfPlanePoissonMeasure := by
  by_cases h₀ : ∃ z ∈ upperHalfPlaneSet, F z ≠ 0
  · obtain ⟨z, hz, hFz⟩ := h₀
    exact (hF.log_bound_aux hp hp_top hlim hz hFz).2.1
  push Not at h₀
  -- `F = 0` on `ℂ₊`, so `f = 0` almost everywhere
  have hf0 : ∀ᵐ x, f x = 0 := hlim.mono fun x hx ↦ tendsto_nhds_unique hx <|
    tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦
      (h₀ _ (by simpa [upperHalfPlaneSet] using hy)).symm
  exact (integrable_zero _ _ _).congr <| upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (hf0.mono fun x hx ↦ by simp [hx])

/-- **The logarithmic bound.** For `1 < p < ∞`, `F ∈ H^p(ℂ₊)` with boundary function `f`, and
`z ∈ ℂ₊` with `F z ≠ 0`, `log |F(z)| ≤ ∫ P(z, x) log |f(x)| dx`. -/
theorem log_norm_le_integral_of_ae_tendsto_slice (hF : MemUpperHalfPlaneHardy p F) (hp : 1 < p)
    (hp_top : p ≠ ∞)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : z ∈ upperHalfPlaneSet) (hFz : F z ≠ 0) :
    Real.log ‖F z‖ ≤ ∫ x, upperHalfPlanePoissonKernel z x * Real.log ‖f x‖ :=
  (hF.log_bound_aux hp hp_top hlim hz hFz).2.2

end MemUpperHalfPlaneHardy

end TauCeti
