/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic

import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Sobolev.Fractional.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Fractional.ExtendByZero
import TauCeti.Analysis.Sobolev.Fractional.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Gagliardo's trace estimate on bounded Lipschitz domains

Let `Ω` be a bounded Lipschitz domain of a Euclidean space of dimension `d ≥ 1`, let `σ` be its
surface measure and let `1 < p < ∞`. The trace `T u` of a function `u ∈ W^{1,p}(Ω)` is not only in
`Lᵖ(∂Ω)` but has `1 - 1 / p` derivatives there: this file proves

`‖T u‖_{Lᵖ(σ)} + [T u]_{1 - 1/p, p, ∂Ω} ≤ C ‖u‖_{W^{1,p}(Ω)}`,

where `[g]ᵖ_{s,p,∂Ω} = ∫∫ |g x - g y|ᵖ / |x - y| ^ (d - 1 + s p) dσ(y) dσ(x)` is the boundary energy
`TauCeti.boundaryEnergy`. So `T` maps `W^{1,p}(Ω)` into the fractional Sobolev space
`W^{1 - 1/p, p}(∂Ω)` (`TauCeti.boundarySobolevSet`); for `p = 2` this is the space with the
Slobodeckij norm of order `1 / 2`. For `d ≥ 2` the estimate fails at
`p = 1`, where the traces are all of `L¹(∂Ω)`.

## Proof

A finite smooth partition of unity subordinate to the boundary charts writes `T u` as a sum of
traces of localized functions (`TauCeti.W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace`), so
by Minkowski's inequality one piece suffices. In a chart the frontier is the graph of a Lipschitz
function. The projection of the graph to the tangential space does not increase distances and
distorts surface measure by a bounded factor, so on the chart patch the energy is bounded by the
energy in the tangential coordinate, which is estimated above a Lipschitz graph in
`TauCeti.W1p.exists_slobodeckijEnergy_normalEpigraphTrace_le`. Pairs of points of which one is
outside the patch contribute a multiple of the `Lᵖ` norm, because the piece vanishes at a positive
distance from the complement of the chart and `σ` is finite
(`TauCeti.slobodeckijEnergy_le_restrict_add_measure_univ`). An affine isometry and a change of Haar
measure transfer the result from `ℝ × E` to every Euclidean space.

## Main statements

* `TauCeti.W1p.exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le`: the trace estimate.
* `TauCeti.W1p.toLp_frontierTraceOfIsLipschitzDomain_mem_boundarySobolevSet`: the trace of a
  function in `W^{1,p}(Ω)` lies in `W^{1 - 1/p, p}(∂Ω)`.
* `TauCeti.W1p.exists_boundaryEnergy_frontierTrace_le`: the trace estimate in the model space
  `ℝ × E`, for the trace operator `TauCeti.W1p.frontierTrace`.

## References

* E. Gagliardo, *Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in n variabili*, Rend. Sem. Mat. Univ. Padova 27 (1957), Teorema 1.I.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Theorem 1.5.1.3.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Springer, 2012, Chapter 2.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS, 2017, Chapter 18.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient

namespace TauCeti

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem finrank_withLp_real_prod :
    finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, finrank_self, add_comm]

private theorem boundaryMeasure_eq (Ω : Set (WithLp 2 (ℝ × E))) :
    boundaryMeasure Ω =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier Ω) := by
  rw [boundaryMeasure_def, finrank_withLp_real_prod, Nat.add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] [Fact (1 ≤ p)] in
/-- The kernel exponent of the boundary energy of order `1 - 1 / p`, in the ambient space and in
the tangential space. -/
private theorem kernel_exponent_eq (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + (1 - 1 / p.toReal - 1 / p.toReal) * p.toReal =
      (finrank ℝ E : ℝ) + (1 - 1 / p.toReal) * p.toReal := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [finrank_withLp_real_prod]
  push_cast
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem kernel_exponent_nonneg (hp : p ≠ ⊤) :
    0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) +
      (1 - 1 / p.toReal - 1 / p.toReal) * p.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  rw [kernel_exponent_eq (zero_lt_one.trans_le hp1).ne' hp]
  have := ENNReal.one_sub_one_div_toReal_nonneg hp1
  positivity

/-- **A chart trace on its patch.** The energy on the frontier patch inside the chart cylinder of
the local chart trace, read at the tangential coordinate, is bounded by the `W^{1,p}(Ω)` norm. -/
private theorem exists_slobodeckijEnergy_lipschitzChartTrace_comp_le (hp1 : 1 < p)
    (hp : p ≠ ⊤) (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      slobodeckijEnergy ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b))
        (1 - 1 / p.toReal - 1 / p.toReal) p
        (fun x ↦ W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u (e x).snd) ≤
      C * ‖u‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1.le
  have hq0 : 0 ≤ p.toReal := zero_le_one.trans hq
  obtain ⟨C, hC⟩ := W1p.exists_slobodeckijEnergy_normalEpigraphTrace_le (E := E) hp1 hp
  set c : ℝ≥0∞ := ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E
  set B : ℝ≥0∞ := c ^ 2 * (C * ((1 + L) * ENNReal.ofReal (2 * M)) ^ p.toReal)
  have hB : B ≠ ⊤ := by finiteness
  refine ⟨B.toNNReal, fun u ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  have hexp := kernel_exponent_eq (E := E) hp0 hp
  have hr := kernel_exponent_nonneg (E := E) (p := p) hp
  have hlip : LipschitzWith 1 fun x ↦ (e x).snd :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, ← e.dist_map x y, dist_eq_norm, dist_eq_norm, ← WithLp.sub_snd]
      exact WithLp.norm_snd_le ℝ (e x - e y)
  -- Project the patch to the tangential space.
  refine (slobodeckijEnergy_comp_le_of_map_le (t := 1 - 1 / p.toReal)
    e.measurable_snd_apply.aemeasurable h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
    hlip hr hexp (Lp.aestronglyMeasurable _)).trans ?_
  rw [max_self, ENNReal.coe_one, ENNReal.one_rpow, one_mul, W1p.lipschitzChartTrace_apply,
    mul_assoc]
  refine mul_le_mul' le_rfl ((hC _ _ h.lipschitzWith _).trans ?_)
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq0, mul_assoc]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (W1p.norm_lipschitzChartLocalizeL_le h hψ hM hψM hgM hs u)

/-- A bounded operator into `Lᵖ`, with its bound written as an integral. -/
private theorem lintegral_rpow_eNorm_clm_apply_le {α V : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hp : p ≠ ⊤) (T : V →L[ℝ] Lp ℝ p ν)
    (v : V) : ∫⁻ x, ‖T v x‖ₑ ^ p.toReal ∂ν ≤ ‖T‖ₑ ^ p.toReal * ‖v‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable _), ← Lp.eNorm_def,
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  gcongr
  exact T.le_opENorm v

/-- The frontier version of a local chart trace vanishes off the support of the cutoff. -/
private theorem lipschitzChartFrontierTrace_ae_eq_zero (hp : p ≠ ⊤)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))), x ∉ tsupport ψ →
        W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u x = 0 := by
  rw [W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp hp hΩ hb,
    ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply]
  filter_upwards [W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hM hψM hgM u] with x hx hxs
  rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]

/-- **One piece of the trace.** On a bounded Lipschitz domain the boundary energy of the frontier
version of a local chart trace is bounded by the `W^{1,p}(Ω)` norm. -/
private theorem exists_slobodeckijEnergy_lipschitzChartFrontierTrace_le (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      slobodeckijEnergy ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))) (1 - 1 / p.toReal - 1 / p.toReal) p
        (W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u) ≤ C * ‖u‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set σ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E)))) with hσ
  have : IsFiniteMeasure σ := by
    rw [hσ, ← boundaryMeasure_eq]
    exact hΩ.isFiniteMeasure_boundaryMeasure (Bornology.IsBounded.isCompact_frontier hb)
  have hpatch : σ.restrict (e ⁻¹' normalCylinder a b) =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b) := by
    rw [hσ, Measure.restrict_restrict
      ((isOpen_normalCylinder a b).preimage e.continuous).measurableSet, inter_comm]
  -- The cutoff is supported at a positive distance `δ` from the complement of the chart cylinder.
  have hcpt : IsCompact (tsupport ψ) := isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
    ((e.isometry.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset hs)
  obtain ⟨δ, hδ, hδs⟩ := hcpt.exists_cthickening_subset_open
    ((isOpen_normalCylinder a b).preimage e.continuous) hs
  obtain ⟨C, hC⟩ := exists_slobodeckijEnergy_lipschitzChartTrace_comp_le hp1 hp h hψ hM hψM hgM hs
  set T := W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs
  have hr := kernel_exponent_nonneg (E := E) (p := p) hp
  set A : ℝ≥0∞ := 2 * ((ENNReal.ofReal δ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) +
    (1 - 1 / p.toReal - 1 / p.toReal) * p.toReal))⁻¹ * σ univ)
  have hA : A ≠ ⊤ := by
    have : (ENNReal.ofReal δ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) +
        (1 - 1 / p.toReal - 1 / p.toReal) * p.toReal))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top).ne'
    finiteness
  have hB : C + A * ‖T‖ₑ ^ p.toReal ≠ ⊤ := by finiteness
  refine ⟨(C + A * ‖T‖ₑ ^ p.toReal).toNNReal, fun u ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hB]
  have hchart : T u =ᵐ[σ.restrict (e ⁻¹' normalCylinder a b)]
      fun x ↦ W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u (e x).snd := by
    rw [hpatch]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p.lipschitzChartFrontierTrace_ae_eq hp h hψ hM hψM hgM hs u),
      ae_restrict_mem (measurableSet_frontier_inter_preimage_normalCylinder _ e a b)] with x hx hxP
    rw [hx, indicator_of_mem hxP]
  calc _ ≤ slobodeckijEnergy (σ.restrict (e ⁻¹' normalCylinder a b))
          (1 - 1 / p.toReal - 1 / p.toReal) p (T u) + A * ∫⁻ x, ‖T u x‖ₑ ^ p.toReal ∂σ :=
        slobodeckijEnergy_le_restrict_add_measure_univ hp0 hp hr hδs
          (Lp.aestronglyMeasurable _)
          (lipschitzChartFrontierTrace_ae_eq_zero hp hΩ hb h hψ hM hψM hgM hs u)
    _ ≤ C * ‖u‖ₑ ^ p.toReal + A * (‖T‖ₑ ^ p.toReal * ‖u‖ₑ ^ p.toReal) := by
        rw [slobodeckijEnergy_congr_ae hchart, hpatch]
        gcongr
        · exact hC u
        · exact lintegral_rpow_eNorm_clm_apply_le hp T u
    _ = _ := by ring

/-- **Gagliardo's trace estimate in the model space.** Let `Ω` be a bounded Lipschitz domain of the
Euclidean product `ℝ × E` and `1 < p < ∞`. There is a constant `C` such that the trace of every
`u ∈ W^{1,p}(Ω)` satisfies `‖T u‖ₚ + [T u]_{1 - 1/p, p, ∂Ω} ≤ C ‖u‖`. -/
theorem W1p.exists_boundaryEnergy_frontierTrace_le (hp1 : 1 < p) (hp : p ≠ ⊤)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p,
      ‖W1p.frontierTrace hp hΩ hb u‖ₑ + boundaryEnergy (Ω : Set (WithLp 2 (ℝ × E)))
        (1 - 1 / p.toReal) p (W1p.frontierTrace hp hΩ hb u) ^ (1 / p.toReal) ≤ C * ‖u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  -- The interior cutoff vanishes on the frontier, so the boundary cutoffs sum to one there.
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs =>
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  choose C hC using fun i ↦ exists_slobodeckijEnergy_lipschitzChartFrontierTrace_le hp1 hp hΩ hb
    (hchart i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have : IsFiniteMeasure (boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E)))) :=
    hΩ.isFiniteMeasure_boundaryMeasure (Bornology.IsBounded.isCompact_frontier hb)
  have hsplit := W1p.frontierTrace_eq_sum_lipschitzChartFrontierTrace hp hΩ hb hchart hψ hM
    (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF
  refine ⟨‖W1p.frontierTrace hp hΩ hb‖₊ + ∑ i, C i ^ (1 / p.toReal), fun u ↦ ?_⟩
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add ((W1p.frontierTrace hp hΩ hb).le_opENorm u) ?_
  have hmeas : AEStronglyMeasurable (W1p.frontierTrace hp hΩ hb u)
      (boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E)))) := by
    rw [boundaryMeasure_eq]
    exact Lp.aestronglyMeasurable _
  rw [boundaryEnergy_eq_slobodeckijEnergy hp0 hp hmeas, boundaryMeasure_eq]
  set F := fun i ↦ W1p.lipschitzChartFrontierTrace hp (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have hT : W1p.frontierTrace hp hΩ hb u =ᵐ[(μHE[finrank ℝ E] :
      Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      ∑ i, ⇑(F i) := by
    rw [hsplit, sum_apply]
    exact Lp.coeFn_finsetSum _ _
  rw [slobodeckijEnergy_congr_ae hT]
  refine (slobodeckijEnergy_sum_rpow_le hp1.le hp _ fun i _ ↦ Lp.aestronglyMeasurable _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (ENNReal.rpow_le_rpow (hC i u) (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ENNReal.coe_rpow_of_nonneg _ (by positivity)]

end ModelSpace

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The energy bound for Lebesgue measure on an open set carried onto a bounded Lipschitz domain of
the model space by an affine isometry `g`. -/
private theorem exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le_of_image {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
    [BorelSpace E₀] (hp1 : 1 < p) (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {L : ℝ≥0} (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
    (hg : (g '' (Ω : Set F)).IsLipschitzDomainWith L) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω p, boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u) ^ (1 / p.toReal) ≤ C * ‖u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let W : Opens (WithLp 2 (ℝ × E₀)) := ⟨g '' (Ω : Set F), ((isLipschitzDomainWith_iff _ _).1 hg).1⟩
  have hW : (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L := hg
  have hWΩ : (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' Ω := g.toHomeomorph.image_eq_preimage_symm _
  have hΩW : (Ω : Set F) = g ⁻¹' W := (g.toHomeomorph.preimage_image _).symm
  have hbW : IsBounded (W : Set (WithLp 2 (ℝ × E₀))) := g.lipschitzWith.isBounded_image hb
  have hmp : MeasurePreserving g (boundaryMeasure (Ω : Set F))
      (boundaryMeasure (W : Set (WithLp 2 (ℝ × E₀)))) := by
    rw [boundaryMeasure_def, boundaryMeasure_eq]
    exact g.measurePreserving_euclideanHausdorffMeasure_finrank_sub_one_restrict_frontier hΩW
  have : IsFiniteMeasure (boundaryMeasure (W : Set (WithLp 2 (ℝ × E₀)))) :=
    hW.isFiniteMeasure_boundaryMeasure (Bornology.IsBounded.isCompact_frontier hbW)
  have : IsFiniteMeasure (boundaryMeasure (Ω : Set F)) := by
    have : IsFiniteMeasure ((boundaryMeasure (Ω : Set F)).map g) := by rwa [hmp.map_eq]
    exact Measure.isFiniteMeasure_of_map hmp.aemeasurable
  obtain ⟨C, hC⟩ := W1p.exists_boundaryEnergy_frontierTrace_le hp1 hp hW hbW
  refine ⟨C, fun u ↦ ?_⟩
  set v := W1p.frontierTrace hp hW hbW (W1p.compAffineIsometryEquivL g.symm hWΩ u)
  have hv : AEStronglyMeasurable v (boundaryMeasure (W : Set (WithLp 2 (ℝ × E₀)))) := by
    rw [boundaryMeasure_eq]
    exact Lp.aestronglyMeasurable _
  have hTu : W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u =ᵐ[boundaryMeasure (Ω : Set F)]
      v ∘ g := by
    rw [boundaryMeasure_def]
    exact W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTrace_compAffineIsometryEquivL hp hΩ
      hb g hW hbW hWΩ u
  have hd : finrank ℝ F = finrank ℝ (WithLp 2 (ℝ × E₀)) :=
    g.linearIsometryEquiv.toLinearEquiv.finrank_eq
  -- The isometry `g` preserves the boundary energy.
  have henergy : boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u) ≤
        boundaryEnergy (W : Set (WithLp 2 (ℝ × E₀))) (1 - 1 / p.toReal) p v := by
    rw [boundaryEnergy_congr_ae hTu, boundaryEnergy_eq_slobodeckijEnergy hp0 hp
      (hv.comp_measurePreserving hmp), boundaryEnergy_eq_slobodeckijEnergy hp0 hp hv]
    refine (slobodeckijEnergy_comp_le_of_map_le (c := 1) hmp.aemeasurable
      (by rw [one_smul, hmp.map_eq]) g.lipschitzWith
      (by rw [hd]; exact kernel_exponent_nonneg hp) (by rw [hd]) hv).trans_eq (by simp)
  calc _ ≤ boundaryEnergy (W : Set (WithLp 2 (ℝ × E₀))) (1 - 1 / p.toReal) p v ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow henergy (by positivity)
    _ ≤ C * ‖W1p.compAffineIsometryEquivL g.symm hWΩ u‖ₑ := le_add_self.trans (hC _)
    _ ≤ C * ‖u‖ₑ := by
        gcongr
        rw [eNorm_le_iff_norm_le]
        exact W1p.norm_compAffineIsometryEquivL_le g.symm hWΩ u

/-- **Gagliardo's trace estimate.** Let `Ω` be a bounded Lipschitz domain of a nontrivial
finite-dimensional real inner product space, let `μ` be an additive Haar measure and `1 < p < ∞`.
There is a constant `C` such that the trace of every `u ∈ W^{1,p}(Ω)` satisfies
`‖T u‖ₚ + [T u]_{1 - 1/p, p, ∂Ω} ≤ C ‖u‖`. So the trace is bounded from `W^{1,p}(Ω)` to the
fractional Sobolev space `W^{1 - 1/p, p}(∂Ω)`. -/
theorem W1p.exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le (hp1 : 1 < p) (hp : p ≠ ⊤)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω p,
      ‖W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u‖ₑ + boundaryEnergy (Ω : Set F)
        (1 - 1 / p.toReal) p (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u) ^ (1 / p.toReal) ≤
          C * ‖u‖ₑ := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp
  suffices h : ∃ C : ℝ≥0, ∀ u : W1p volume Ω p, boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u) ^ (1 / p.toReal) ≤ C * ‖u‖ₑ by
    obtain ⟨C, hC⟩ := h
    set T : W1p mu Ω p →L[ℝ] _ := W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb
    let J : W1p mu Ω p →L[ℝ] W1p volume Ω p :=
      (W1p.addHaarEquivL mu volume : W1p mu Ω p ≃L[ℝ] W1p volume Ω p)
    refine ⟨‖T‖₊ + C * ‖J‖₊, fun u ↦ ?_⟩
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
    refine add_le_add (T.le_opENorm u) ?_
    rw [← W1p.frontierTraceOfIsLipschitzDomain_addHaarEquivL hp hΩ hb volume u]
    exact (hC _).trans (mul_le_mul' le_rfl (J.le_opENorm u))
  rcases (frontier (Ω : Set F)).eq_empty_or_nonempty with hfr | hne
  · exact ⟨0, fun u ↦ by simp [boundaryEnergy_def, boundaryMeasure_def, hfr, hq0]⟩
  -- A boundary chart `g` embeds `E` isometrically in `F`; give `E` the structure of its image.
  obtain ⟨g, L, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb hne
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le_of_image hp1 hp hΩ hb g hL

/-- The trace of a function in `W^{1,p}(Ω)` is in `Lᵖ` for the surface measure
`TauCeti.boundaryMeasure Ω`. -/
theorem W1p.memLp_frontierTraceOfIsLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (u : W1p mu Ω p) :
    MemLp (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u) p (boundaryMeasure (Ω : Set F)) := by
  rw [boundaryMeasure_def]
  exact Lp.memLp _

/-- **The trace maps `W^{1,p}(Ω)` into `W^{1 - 1/p, p}(∂Ω)`**, for `1 < p < ∞` and a bounded
Lipschitz domain `Ω`. The norm bound is
`TauCeti.W1p.exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le`. -/
theorem W1p.toLp_frontierTraceOfIsLipschitzDomain_mem_boundarySobolevSet (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (u : W1p mu Ω p) :
    (W1p.memLp_frontierTraceOfIsLipschitzDomain hp hΩ hb u).toLp _ ∈
      boundarySobolevSet (Ω : Set F) (1 - 1 / p.toReal) p := by
  rw [toLp_mem_boundarySobolevSet_iff]
  obtain ⟨C, hC⟩ := W1p.exists_boundaryEnergy_frontierTraceOfIsLipschitzDomain_le hp1 hp hΩ hb
    (mu := mu)
  have hq : 0 < 1 / p.toReal :=
    one_div_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp)
  intro htop
  have h := le_add_self.trans (hC u)
  rw [htop, ENNReal.top_rpow_of_pos hq] at h
  exact absurd (top_le_iff.1 h) (by finiteness)

end Intrinsic

end TauCeti
