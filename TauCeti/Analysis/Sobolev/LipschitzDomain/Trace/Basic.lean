/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Sobolev traces in Lipschitz boundary charts

A smooth cutoff supported inside a Lipschitz boundary chart lets a Sobolev function be
transported to the whole epigraph of the chart's graph. Its epigraph trace is the localized
boundary trace, parametrized by `y ↦ e.symm (φ y, y)` and measured using Lebesgue measure on
the tangential space `E`, not surface measure on the frontier of the original domain;
`TauCeti.W1p.frontierTrace` glues these local traces into a trace for surface measure.

`W1p.lipschitzChartLocalizeL` performs the cutoff, zero extension past the artificial chart
boundary, and rigid coordinate change. It has norm at most `2 M`. For `1 ≤ p < ∞`, composing
with the graph trace gives `W1p.lipschitzChartTrace : W^{1,p}(Ω) →L[ℝ] Lᵖ(E)`, of norm at most
`2 M p ^ (1 / p) (1 + L)`, and at most `2 M (1 + L)` for `p = 2`. Functions in `W^{1,p}_0` have
zero local trace. Equality of the cutoff products suffices for equality of local traces. For a
function continuous up to the boundary, the local trace is the classical boundary value of the
cutoff product at the graph point (`W1p.lipschitzChartTrace_apply_ae_of_continuousOn`).
The local trace vanishes at the parameters whose graph point lies outside the support of the cutoff
(`W1p.lipschitzChartTrace_ae_eq_zero_of_notMem_tsupport`), whatever `Ω` is away from the chart.
These are the local operators used when assembling a boundary trace by a partition of unity;
`Set.IsLipschitzDomainWith.exists_lipschitzChart_cutoffs` provides such a partition, with
cutoffs satisfying the hypotheses of `W1p.lipschitzChartTrace`, on a bounded Lipschitz domain, and
`Set.IsLipschitzDomainWith.exists_lipschitzChart_cutoffs_frontier` keeps its boundary cutoffs, which
sum to one on the frontier.

Unlike reflection extension, taking a trace requires no shortening of the chart cylinder:
the support need only lie inside the original cylinder.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 1.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Chapter 2
  (traces on Lipschitz domains by local flattening).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal ContDiff Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The localized `W^{1,p}` trace through a Lipschitz boundary chart, for `1 ≤ p < ∞`. The
result is in `Lᵖ(E)` with respect to tangential Lebesgue measure, not surface measure on
`frontier Ω`. -/
def W1p.lipschitzChartTrace (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    W1p volume Ω p →L[ℝ] Lp ℝ p (volume : Measure E) :=
  (W1p.normalEpigraphTrace (φ := ⟨φ, h.lipschitzWith.continuous⟩) hp h.lipschitzWith).comp
    (W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs)

/-- The local chart trace is the epigraph trace of the localized function in chart coordinates. -/
theorem W1p.lipschitzChartTrace_apply (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u =
      W1p.normalEpigraphTrace hp h.lipschitzWith
        (W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u) := (rfl)

/-- The local trace estimate, with explicit cutoff and graph constants: for `1 ≤ p < ∞`,
`‖Tu‖_{Lᵖ} ≤ 2 M p ^ (1 / p) (1 + L) ‖u‖_{W^{1,p}}`. -/
theorem W1p.norm_lipschitzChartTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u‖ ≤
      2 * M * p.toReal ^ p.toReal⁻¹ * (1 + L) * ‖u‖ := by
  rw [W1p.lipschitzChartTrace_apply]
  calc
    _ ≤ p.toReal ^ p.toReal⁻¹ * (1 + L) *
        ‖W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u‖ :=
      W1p.norm_normalEpigraphTrace_le _ _ _
    _ ≤ p.toReal ^ p.toReal⁻¹ * (1 + L) * (2 * M * ‖u‖) := by
      gcongr
      exact W1p.norm_lipschitzChartLocalizeL_le h hψ hψM hgM hs u
    _ = _ := by ring

/-- For `1 ≤ p < ∞`, the local trace has operator norm at most `2 M p ^ (1 / p) (1 + L)`. -/
theorem W1p.opNorm_lipschitzChartTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ‖W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs‖ ≤
      2 * M * p.toReal ^ p.toReal⁻¹ * (1 + L) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψM x hx)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (W1p.norm_lipschitzChartTrace_le hp h hψ hψM hgM hs)

/-- The local `H¹` trace estimate, with explicit cutoff and graph constants:
`‖Tu‖_{L²} ≤ 2 M (1 + L) ‖u‖_{H¹}`. -/
theorem W1p.norm_lipschitzChartTrace_two_le
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω 2) :
    ‖W1p.lipschitzChartTrace ENNReal.ofNat_ne_top h ψ hψ hψM hgM hs u‖ ≤
      2 * M * (1 + L) * ‖u‖ := by
  rw [W1p.lipschitzChartTrace_apply]
  calc
    _ ≤ (1 + L) * ‖W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u‖ :=
      W1p.norm_normalEpigraphTrace_two_le _ _
    _ ≤ (1 + L) * (2 * M * ‖u‖) := by
      gcongr
      exact W1p.norm_lipschitzChartLocalizeL_le h hψ hψM hgM hs u
    _ = _ := by ring

/-- The local `H¹` trace has operator norm at most `2 M (1 + L)`. -/
theorem W1p.opNorm_lipschitzChartTrace_two_le
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ‖W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ψ hψ hψM hgM hs‖ ≤
      2 * M * (1 + L) := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψM x hx)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (W1p.norm_lipschitzChartTrace_two_le h hψ hψM hgM hs)

/-- A function with zero Sobolev boundary values has zero trace in every localized chart. -/
theorem W1p.lipschitzChartTrace_eq_zero_of_mem_w1p0Submodule (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : u ∈ w1p0Submodule volume Ω p) :
    W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u = 0 := by
  rw [W1p.lipschitzChartTrace_apply]
  exact (W1p.mem_w1p0Submodule_iff_normalEpigraphTrace_eq_zero hp _ _).1
    (W1p.lipschitzChartLocalizeL_mem_w1p0Submodule h hψ hψM hgM hs hu)

/-- The local trace depends only on the cutoff product on the original domain. In particular,
values outside the support of the cutoff have no effect on it. -/
theorem W1p.lipschitzChartTrace_eq_of_smul_value_ae_eq (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u v : W1p volume Ω p}
    (huv : (fun x => ψ x • W1p.value u x) =ᵐ[volume.restrict Ω]
      fun x => ψ x • W1p.value v x) :
    W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u =
      W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs v := by
  rw [W1p.lipschitzChartTrace_apply, W1p.lipschitzChartTrace_apply]
  congr 1
  apply W1p.ext_value
  apply Lp.ext
  have hi := (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1 huv
  filter_upwards [W1p.value_lipschitzChartLocalizeL_ae h hψ hψM hgM hs u,
    W1p.value_lipschitzChartLocalizeL_ae h hψ hψM hgM hs v,
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hi)] with z hu hv hz
  rw [hu, hv, hz]

/-- **The local trace of a function continuous up to the boundary.** Let `1 ≤ p < ∞`. If
`u ∈ W^{1,p}(Ω)` agrees almost everywhere with a function `f` continuous on `closure Ω`, then its
local chart trace is the classical boundary value of the cutoff product `ψ f` at the graph point
`e.symm (φ y, y)`, for almost every `y`. -/
theorem W1p.lipschitzChartTrace_apply_ae_of_continuousOn (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    ∀ᵐ y ∂(volume : Measure E),
      W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u y =
        ψ (e.symm (normalGraphEmbedding φ y)) * f (e.symm (normalGraphEmbedding φ y)) := by
  let G : WithLp 2 (ℝ × E) → ℝ := fun z => ψ (e.symm z) * f (e.symm z)
  -- Inside the chart cylinder, the closed region above the graph is the closure of `Ω`.
  have hcl : ∀ z ∈ normalCylinder a b, φ z.snd ≤ z.fst →
      e.symm z ∈ closure (Ω : Set (WithLp 2 (ℝ × E))) := by
    intro z hz hle
    obtain ⟨x, hx, rfl⟩ :=
      (h.toIsLipschitzChart.image_closure_inter_normalCylinder.superset ⟨hle, hz⟩).1
    simpa using hx
  have hG : ContinuousOn G {z | φ z.snd ≤ z.fst} := by
    intro z hz
    by_cases hzs : e.symm z ∈ tsupport ψ
    · have hzC : z ∈ normalCylinder a b := by simpa using hs hzs
      rw [← continuousWithinAt_inter ((isOpen_normalCylinder a b).mem_nhds hzC)]
      exact (hψ.continuous.comp e.symm.continuous).continuousWithinAt.mul
        ((hf (e.symm z) (hcl z hzC hz)).comp e.symm.continuous.continuousWithinAt
          fun w hw => hcl w hw.2 hw.1)
    · have hzero : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [((isClosed_tsupport ψ).isOpen_compl.preimage e.symm.continuous).mem_nhds
          hzs] with w hw
        simp [G, image_eq_zero_of_notMem_tsupport hw]
      exact (continuousAt_const.congr hzero.symm).continuousWithinAt
  have hu' := e.symm.measurePreserving.quasiMeasurePreserving.ae
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hu)
  have hv : W1p.value (W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u) =ᵐ[volume.restrict
      (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E)))] G := by
    filter_upwards [W1p.value_lipschitzChartLocalizeL_ae h hψ hψM hgM hs u,
      ae_restrict_of_ae hu',
      ae_restrict_mem (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩).isOpen.measurableSet]
      with z hz hfz hzE
    rw [hz]
    by_cases hzΩ : e.symm z ∈ Ω
    · rw [indicator_of_mem hzΩ, hfz hzΩ, smul_eq_mul]
    · have hzs : e.symm z ∉ tsupport ψ := fun hzs => hzΩ
        (chartEpigraph_inter_tsupport_subset h hs
          ⟨mem_chartEpigraph.2 (by simpa using hzE), hzs⟩)
      rw [indicator_of_notMem hzΩ]
      simp only [G, image_eq_zero_of_notMem_tsupport hzs, zero_mul]
  filter_upwards [W1p.normalEpigraphTrace_apply_ae_of_continuousOn hp h.lipschitzWith
    (f := G) (by simpa using hG) hv] with y hy
  rw [W1p.lipschitzChartTrace_apply, hy]
  simp only [G, ContinuousMap.coe_mk]

/-- **A local chart trace vanishes off the support of its cutoff.** For `1 ≤ p < ∞`, the local
trace through a Lipschitz boundary chart with cutoff `ψ` vanishes at almost every tangential
parameter whose graph point corresponds to a point outside `tsupport ψ`. Only the chart is used:
`Ω` may be unbounded, or irregular away from the chart. -/
theorem W1p.lipschitzChartTrace_ae_eq_zero_of_notMem_tsupport (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ∀ᵐ y ∂(volume : Measure E), e.symm (normalGraphEmbedding φ y) ∉ tsupport ψ →
      W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u y = 0 := by
  -- In chart coordinates, take a smooth `θ` with compact support that is `1` exactly on the
  -- support of the cutoff.
  obtain ⟨θ, hθ, -, hθs, hθ1⟩ : ∃ θ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ θ ∧ range θ ⊆ Icc 0 1 ∧
      Function.support θ = normalCylinder a b ∧ ∀ z, z ∈ e.symm ⁻¹' tsupport ψ ↔ θ z = 1 :=
    exists_contDiff_support_eq_eq_one_iff (isOpen_normalCylinder a b)
      ((isClosed_tsupport ψ).preimage e.symm.continuous) fun z hz => by simpa using hs hz
  have hθb : Bornology.IsBounded (tsupport θ) := by
    rw [tsupport, hθs]
    exact (isBounded_normalCylinder a b).closure
  have hθc : HasCompactSupport θ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport θ) hθb
  obtain ⟨N, -, hθN, hgN⟩ := (hθ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hθc
  -- The localized function `v` is unchanged by `θ`, so its trace is unchanged by `θ` on the graph.
  set v := W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u
  have hv : W1p.contDiffSMul θ hθ (fun x _ => hθN x) (fun x _ => hgN x) v = v := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [W1p.value_contDiffSMul_ae hθ (fun x _ => hθN x) (fun x _ => hgN x) v,
      W1p.value_lipschitzChartLocalizeL_ae h hψ hψM hgM hs u] with z hz hvz
    rw [hz, hvz]
    by_cases hzs : e.symm z ∈ tsupport ψ
    · rw [(hθ1 z).1 hzs, one_smul]
    · simp [indicator, image_eq_zero_of_notMem_tsupport hzs]
  have hT := W1p.normalEpigraphTrace_contDiffSMul_ae hp h.lipschitzWith hθ
    (fun x _ => hθN x) (fun x _ => hgN x) v
  rw [hv] at hT
  filter_upwards [hT] with y hy hys
  rw [W1p.lipschitzChartTrace_apply]
  by_contra h0
  exact hys ((hθ1 _).2 (mul_right_cancel₀ h0 (hy.symm.trans (one_mul _).symm)))

end TauCeti
