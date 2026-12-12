/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Young
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Off-diagonal estimates for the heat semigroup

The heat flow improves integrability from `Lᵖ` to every `Lᵠ` with `p ≤ q`, with the
scale-invariant bound `(4πt)^(-(d/2)(1/p - 1/q))`. Young's convolution inequality and
the Gaussian kernel bound give this estimate for Banach-space-valued functions, including
the endpoint `q = ∞`. These estimates supply the integrability gain used in derivative
smoothing bounds.

For a fixed `f ∈ Lᵖ` with `p < q`, the normalized norm `t^((d/2)(1/p - 1/q)) ‖e^{tΔ} f‖_q`
tends to `0` as `t → 0⁺` (`tendsto_rpow_mul_eLpNorm_heatSemigroup_nhdsGT_zero`). This little-o
refinement of the scale-invariant bound is the small-time input of Kato's `Lᵈ` theory for the
Navier–Stokes equations.

The heat flow from `Lᵖ` to `L^q` is bundled as the continuous linear map
`TauCeti.heatConvolutionL`. It agrees almost everywhere with the heat semigroup on `Lᵖ`. If
`p < q < ∞`, then `t ↦ t^((d/2)(1/p - 1/q)) • e^{tΔ} f` is continuous from `[0, ∞)` to `L^q`, so it
can serve as the free term of an integral equation in a space of `L^q`-valued functions with this
time weight.

## Main declarations

* `TauCeti.eLpNorm_heatSemigroup_le`: the off-diagonal estimate.
* `TauCeti.tendsto_rpow_mul_eLpNorm_heatSemigroup_nhdsGT_zero`: its small-time refinement.
* `TauCeti.heatConvolutionL`: the heat flow as an operator from `Lᵖ` to `L^q`, represented by the
  heat convolution (`TauCeti.coeFn_heatConvolutionL`) and by the heat semigroup
  (`TauCeti.heatConvolutionL_ae_eq_realOperator`).
* `TauCeti.norm_heatConvolutionL_le`: the off-diagonal estimate for its norm.
* `TauCeti.continuousOn_heatConvolutionL_apply`,
  `TauCeti.continuousOn_rpow_smul_heatConvolutionL_apply`: continuity into `L^q` at positive times,
  and up to `t = 0` with the time weight.

## References

* T. Kato, *Strong `Lᵖ`-solutions of the Navier–Stokes equation in `ℝᵐ`, with applications to
  weak solutions*, Math. Z. **187** (1984), 471–480.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Real Set
open scoped Topology
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Off-diagonal heat estimate.** For `1 ≤ p ≤ q ≤ ∞`, convolution with `K_t`
maps `Lᵖ` to `Lᵠ` with constant `(4πt)^(-(d/2)(1/p - 1/q))`.
The extended norm formulation also applies when the input norm is infinite. -/
theorem eLpNorm_heatKernel_convolution_le {t : ℝ} (ht : 0 < t) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : E → F} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (heatKernel t ⋆ f) q volume ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2 *
        (1 / p.toReal - 1 / q.toReal))) * eLpNorm f p volume := by
  obtain ⟨hr, hrp, he⟩ := ENNReal.inv_one_add_inv_sub_inv_spec hp hpq
  set r : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹
  have h := eLpNorm_convolution_le_of_inv_add_inv_eq (.lsmul ℝ ℝ) hr hp hrp
    ((contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable) hf
  grw [ContinuousLinearMap.opENorm_lsmul_le, one_mul, eLpNorm_heatKernel_le ht hr] at h
  simpa only [he] using h

variable [CompleteSpace F]

/-- At positive times the `Lᵖ` heat semigroup satisfies the full `Lᵖ`–`Lᵠ` estimate,
including `q = ∞`. -/
theorem eLpNorm_heatSemigroup_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hpq : p ≤ q) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    eLpNorm (heatSemigroup hp t f) q volume ≤
      ENNReal.ofReal ((4 * π * (t : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2 *
        (1 / p.toReal - 1 / q.toReal))) * eLpNorm f p volume := by
  rw [eLpNorm_congr_ae (heatSemigroup_ae_eq_convolution_coeFn hp ht f)]
  exact eLpNorm_heatKernel_convolution_le (by positivity) Fact.out hpq (Lp.aestronglyMeasurable f)

/-- Heat evolution sends finite-`p` data to every larger `Lᵠ` space at positive times. -/
theorem memLp_heatSemigroup {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hpq : p ≤ q) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    MemLp (heatSemigroup hp t f : E → F) q volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le ((Fact.out : 1 ≤ p).trans hpq)).ne').2
    ((eLpNorm_heatSemigroup_le hp hpq ht f).trans_lt (by finiteness))

/-- For every `g ∈ Lᵖ`, the normalized `Lᵠ` norm `t^α ‖e^{tΔ} f‖_q` with
`α = (d/2)(1/p - 1/q)` is at most `t^α ‖g‖_q + (4π)^(-α) ‖f - g‖_p`. -/
private theorem rpow_mul_eLpNorm_heatSemigroup_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hpq : p ≤ q) {t : ℝ≥0} (ht : t ≠ 0) (f g : Lp F p (volume : Measure E)) :
    ENNReal.ofReal ((t : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal))) *
        eLpNorm (heatSemigroup hp t f) q volume ≤
      ENNReal.ofReal ((t : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 *
          (1 / p.toReal - 1 / q.toReal))) * eLpNorm g q volume +
        ENNReal.ofReal ((4 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2 *
          (1 / p.toReal - 1 / q.toReal)))) * eLpNorm (f - g) p volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal)
  have hq : 1 ≤ q := (Fact.out : 1 ≤ p).trans hpq
  have ht' : (0 : ℝ) < t := by positivity
  -- The power `t^α` cancels the time dependence of the constant `(4πt)^(-α)`.
  have hc : ENNReal.ofReal ((t : ℝ) ^ α) * ENNReal.ofReal ((4 * π * t) ^ (-α)) =
      ENNReal.ofReal ((4 * π) ^ (-α)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) ht'.le,
      mul_left_comm, Real.rpow_neg ht'.le, mul_inv_cancel₀ (by positivity), mul_one]
  have hsplit : heatSemigroup hp t f = heatSemigroup hp t g + heatSemigroup hp t (f - g) := by
    rw [← map_add, add_sub_cancel]
  have hg : eLpNorm (heatSemigroup hp t g) q volume ≤ eLpNorm g q volume := by
    rw [eLpNorm_congr_ae (heatSemigroup_ae_eq_convolution_coeFn hp ht g)]
    simpa using eLpNorm_heatKernel_convolution_le ht' hq le_rfl (Lp.aestronglyMeasurable g)
  have hfg := eLpNorm_heatSemigroup_le hp hpq ht (f - g)
  rw [neg_div, neg_mul] at hfg
  rw [hsplit, eLpNorm_congr_ae (Lp.coeFn_add _ _), ← hc, mul_assoc, ← mul_add]
  gcongr
  exact (eLpNorm_add_le hq).trans (add_le_add hg hfg)

/-- **Small-time vanishing of the off-diagonal heat estimate.** For `1 ≤ p < q ≤ ∞` with
`p < ∞` and a fixed `f ∈ Lᵖ`, the normalized norm `t^((d/2)(1/p - 1/q)) ‖e^{tΔ} f‖_q` tends
to `0` as `t → 0⁺`. The space must be nontrivial: in dimension `0` the normalizing power is `1`
and the heat flow is the identity. -/
theorem tendsto_rpow_mul_eLpNorm_heatSemigroup_nhdsGT_zero [Nontrivial E] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hpq : p < q) (f : Lp F p (volume : Measure E)) :
    Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 *
        (1 / p.toReal - 1 / q.toReal))) * eLpNorm (heatSemigroup hp t f) q volume)
      (𝓝[>] 0) (𝓝 0) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal)
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hα : 0 < α := by
    have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
    have hpq' : 1 / q.toReal < 1 / p.toReal := by
      rcases eq_or_ne q ∞ with rfl | hq
      · simpa using hp0
      · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.toReal_lt_toReal hp hq).2 hpq)
    exact mul_pos (half_pos hd) (sub_pos.2 hpq')
  set c : ℝ≥0∞ := ENNReal.ofReal ((4 * π) ^ (-α))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨g, hgc, hfg, hg, hgp⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.div_pos_iff.2 ⟨hε2, ENNReal.ofReal_ne_top⟩).ne'
  -- On the compactly supported continuous approximant the normalized flow tends to zero.
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) ^ α) * eLpNorm g q volume)
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) ^ α) :=
      ENNReal.continuous_ofReal.comp
        ((Real.continuous_rpow_const hα.le).comp NNReal.continuous_coe)
    simpa [Real.zero_rpow hα.ne'] using
      (ENNReal.Tendsto.mul_const (hcont.tendsto 0)
        (.inr (hg.memLp_of_hasCompactSupport hgc).eLpNorm_ne_top)).mono_left nhdsWithin_le_nhds
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne'),
    self_mem_nhdsWithin] with t hgt (ht : 0 < t)
  have hrem : eLpNorm (⇑f - ⇑(hgp.toLp g)) p volume = eLpNorm (⇑f - g) p volume :=
    eLpNorm_congr_ae ((hgp.coeFn_toLp).mono fun x hx ↦ by simp [hx])
  calc _ ≤ ENNReal.ofReal ((t : ℝ) ^ α) * eLpNorm (hgp.toLp g) q volume +
        c * eLpNorm (f - hgp.toLp g) p volume :=
        rpow_mul_eLpNorm_heatSemigroup_le hp hpq.le ht.ne' f (hgp.toLp g)
    _ ≤ ε / 2 + ε / 2 := by
        rw [eLpNorm_congr_ae (hgp.coeFn_toLp), eLpNorm_congr_ae (Lp.coeFn_sub _ _), hrem]
        exact add_le_add hgt ((mul_le_mul_right hfg c).trans ENNReal.mul_div_le)
    _ = ε := ENNReal.add_halves ε

/-! ### The heat flow as an operator from `Lᵖ` to `L^q` -/

section Operator

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {t : ℝ}

omit [CompleteSpace F] in
/-- **The heat flow from `Lᵖ` to `L^q`**: the operator `f ↦ K_t ⋆ f` for `1 ≤ p ≤ q ≤ ∞` and
`t > 0`. For `t ≤ 0` it is defined to be `0`. -/
def heatConvolutionL (hpq : p ≤ q) (t : ℝ) :
    Lp F p (volume : Measure E) →L[ℝ] Lp F q (volume : Measure E) :=
  have hr := ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq
  have : Fact (1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹) := ⟨hr.1⟩
  if ht : 0 < t then
    (ContinuousLinearMap.lsmul ℝ ℝ).convolutionLpL volume hr.2.1 ((memLp_heatKernel ht
      (zero_lt_one.trans_le (Fact.out : 1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹)).ne').toLp _)
  else 0

omit [CompleteSpace F] in
/-- At nonpositive times the operator is `0`. -/
@[simp]
theorem heatConvolutionL_of_nonpos (hpq : p ≤ q) (ht : t ≤ 0) :
    heatConvolutionL (E := E) (F := F) hpq t = 0 :=
  dite_eq_right ht.not_gt

omit [CompleteSpace F] in
/-- At a positive time the operator is represented almost everywhere by the heat convolution
`(K_t ⋆ f)(x) = ∫ y, K_t(y) • f(x - y) dy`. -/
theorem coeFn_heatConvolutionL (hpq : p ≤ q) (ht : 0 < t) (f : Lp F p (volume : Measure E)) :
    heatConvolutionL hpq t f =ᵐ[volume] heatKernel t ⋆ (f : E → F) := by
  have : Fact (1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹) := ⟨(ENNReal.inv_one_add_inv_sub_inv_spec Fact.out hpq).1⟩
  rw [heatConvolutionL, dite_eq_left ht,
    ← convolution_congr _ (memLp_heatKernel ht
      (zero_lt_one.trans_le (Fact.out : 1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹)).ne').coeFn_toLp .rfl]
  exact ContinuousLinearMap.coeFn_convolutionLpL _ _ _ f

/-- At a positive time the operator agrees almost everywhere with the heat semigroup on `Lᵖ`. -/
theorem heatConvolutionL_ae_eq_realOperator (hp : p ≠ ∞) (hpq : p ≤ q) (ht : 0 < t)
    (f : Lp F p (volume : Measure E)) :
    heatConvolutionL hpq t f =ᵐ[volume] (heatSemigroup hp).realOperator t f := by
  refine (coeFn_heatConvolutionL hpq ht f).trans ?_
  rw [heatSemigroup_realOperator hp ht]
  exact (convolutionLp_ae_eq_convolution_coeFn hp (integrable_heatKernel ht) f).symm

omit [CompleteSpace F] in
/-- **Off-diagonal heat estimate for the operator norm.** For `t > 0` the norm of `f ↦ K_t ⋆ f`
from `Lᵖ` to `L^q` is at most `(4πt)^(-(d/2)(1/p - 1/q))`. -/
theorem norm_heatConvolutionL_le (hpq : p ≤ q) (ht : 0 < t) :
    ‖heatConvolutionL (E := E) (F := F) hpq t‖ ≤
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2 * (1 / p.toReal - 1 / q.toReal)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_heatConvolutionL hpq ht f), Lp.norm_def,
    ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2 *
      (1 / p.toReal - 1 / q.toReal))), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (eLpNorm_heatKernel_convolution_le ht Fact.out hpq (Lp.aestronglyMeasurable f))

/-- **Continuity of the heat flow into `L^q` at positive times.** For `f ∈ Lᵖ` with
`p ≤ q < ∞`, the map `t ↦ e^{tΔ} f` is continuous from `(0, ∞)` to `L^q`: it is the orbit, under
the heat semigroup on `L^q`, of its value at an earlier positive time. -/
theorem continuousOn_heatConvolutionL_apply (hpq : p ≤ q) (hq : q ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ContinuousOn (fun t ↦ heatConvolutionL hpq t f) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have ht2 : 0 < t / 2 := half_pos ht
  have hcont : Continuous fun s ↦
      (heatSemigroup hq).realOperator (s - t / 2) (heatConvolutionL hpq (t / 2) f) :=
    ((heatSemigroup hq).continuous_realOperator_apply _).comp (by fun_prop)
  refine (hcont.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  have hs' : 0 < s - t / 2 := sub_pos.2 hs
  refine Lp.ext (.trans ?_ (heatConvolutionL_ae_eq_realOperator hp hpq (ht2.trans hs) f).symm)
  rw [← sub_add_cancel s (t / 2),
    Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ _ _ hs'.le ht2.le,
    sub_add_cancel, heatSemigroup_realOperator hq hs', heatSemigroup_realOperator hp hs']
  refine (convolutionLp_ae_eq_convolution_coeFn hq (integrable_heatKernel hs') _).trans ?_
  rw [convolution_congr _ .rfl (heatConvolutionL_ae_eq_realOperator hp hpq ht2 f)]
  exact (convolutionLp_ae_eq_convolution_coeFn hp (integrable_heatKernel hs') _).symm

/-- **Continuity of the weighted heat flow up to `t = 0`.** For `f ∈ Lᵖ` with `p < q < ∞`, the map
`t ↦ t^((d/2)(1/p - 1/q)) • e^{tΔ} f` is continuous from `[0, ∞)` to `L^q`, with value `0` at
`t = 0`. The space must be nontrivial: in dimension `0` the weight is `1` and the heat flow is the
identity for `t > 0`. -/
theorem continuousOn_rpow_smul_heatConvolutionL_apply [Nontrivial E] (hpq : p < q) (hq : q ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    ContinuousOn (fun t : ℝ ↦ t ^ ((Module.finrank ℝ E : ℝ) / 2 *
      (1 / p.toReal - 1 / q.toReal)) • heatConvolutionL hpq.le t f) (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  rcases ht₀.eq_or_lt with rfl | hpos
  swap
  · exact ((Real.continuousAt_rpow_const _ _ (.inl hpos.ne')).smul
      ((continuousOn_heatConvolutionL_apply hpq.le hq f).continuousAt
        (Ioi_mem_nhds hpos))).continuousWithinAt
  -- At `t = 0` this is the small-time vanishing of the off-diagonal estimate.
  have hp : p ≠ ∞ := hpq.ne_top
  have hmap : Tendsto Real.toNNReal (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦
      Real.toNNReal_pos.2 ht⟩
    simpa using (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((tendsto_rpow_mul_eLpNorm_heatSemigroup_nhdsGT_zero hp hpq f).comp hmap)
  refine continuousWithinAt_Ioi_iff_Ici.1 ?_
  rw [ContinuousWithinAt, heatConvolutionL_of_nonpos hpq.le le_rfl, zero_apply, smul_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.2 (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_smul_of_nonneg (by positivity), Lp.norm_def,
    eLpNorm_congr_ae (heatConvolutionL_ae_eq_realOperator hp hpq.le ht f),
    Semigroups.StronglyContinuousSemigroup.realOperator_def]
  simp only [Function.comp_apply, Real.coe_toNNReal _ ht.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
    Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]

end Operator

end TauCeti
