/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Topology.UniformSpace.Equicontinuity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuous paths in the half-line Skorokhod space

`TauCeti.Cadlag.tendsto_iff_tendstoLocallyUniformly` identifies J1 convergence to a continuous
limit with locally uniform convergence, even when the approximating paths jump. In particular
the inclusion of continuous paths with the compact-open topology is a closed embedding
(`TauCeti.Cadlag.isClosedEmbedding_ofContinuous`), so the continuous paths form a closed set
(`TauCeti.Cadlag.isClosed_setOf_continuous`), and continuous paths depending jointly continuously
on a parameter depend J1-continuously on it (`Continuous.cadlagOfContinuous`). The closed
embedding lets one transfer convergence in law of continuous processes to the space of càdlàg
paths. Moreover, all paths close to a continuous one oscillate little at small scales on bounded
intervals (`Continuous.cadlag_exists_eventually_forall_edist_lt`).

For the compact-interval analogue see P. Billingsley, *Convergence of Probability Measures*,
second edition, §12, p. 124. A related statement for compact intervals is
`BGW.Skorokhod.isClosedEmbedding_ofContinuous` in igor-kortchemski/random-trees-lean,
commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, `BGW/Skorokhod/ContinuousEmbedding.lean`
(statement reference only).
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti.Cadlag

variable {E ι : Type*}

section
variable [TopologicalSpace E]

/-- Regard a continuous path as a càdlàg path. -/
def ofContinuous (f : C(ℝ≥0, E)) : Cadlag E :=
  ⟨f, f.continuous.isCadlag⟩

/-- The inclusion preserves the underlying function. -/
@[simp] theorem coe_ofContinuous (f : C(ℝ≥0, E)) : ⇑(ofContinuous f) = ⇑f := by
  rfl

/-- The inclusion sends constant continuous maps to constant paths. -/
@[simp] theorem ofContinuous_const (e : E) : ofContinuous (.const ℝ≥0 e) = const e := by
  ext t
  simp

/-- The image of the inclusion consists exactly of the continuous paths. -/
-- Leave range membership to the generic simp rule, which closes the case of an image point.
theorem mem_range_ofContinuous {x : Cadlag E} :
    x ∈ range ofContinuous ↔ Continuous x := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [coe_ofContinuous]
    exact f.continuous
  · intro hx
    exact ⟨⟨x, hx⟩, ext fun t ↦ by rw [coe_ofContinuous, ContinuousMap.coe_mk]⟩

end

variable [PseudoEMetricSpace E] {l : Filter ι} {x : ι → Cadlag E} {y : Cadlag E}

/-- Locally uniform convergence implies J1 convergence, even at discontinuous limits. -/
theorem tendsto_of_tendstoLocallyUniformly
    (h : TendstoLocallyUniformly (fun i ↦ ⇑(x i)) y l) : Tendsto x l (𝓝 y) :=
  tendsto_iff_exists_orderIso_tendstoLocallyUniformly.2
    ⟨fun _ ↦ OrderIso.refl _, fun _ ↦ tendsto_const_nhds, h⟩

/-- J1 convergence to a continuous path is equivalent to locally uniform convergence.
The approximating paths need only be càdlàg. -/
theorem tendsto_iff_tendstoLocallyUniformly (hy : Continuous y) :
    Tendsto x l (𝓝 y) ↔ TendstoLocallyUniformly (fun i ↦ ⇑(x i)) y l := by
  refine ⟨fun h ↦ ?_, tendsto_of_tendstoLocallyUniformly⟩
  obtain ⟨r, hr, hx⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto h
  have hinv := (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    continuousOn_id).1 (tendstoLocallyUniformlyOn_univ.2 hr.tendstoLocallyUniformly)
  have hc := (tendstoLocallyUniformlyOn_univ.2 hx).comp_of_tendsto
    (g := fun i ↦ ⇑(r i).symm) isOpen_univ
    hy.continuousOn isOpen_univ continuousOn_id (mapsTo_univ _ _) hinv
  simpa only [OrderIso.apply_symm_apply, Function.comp_id, tendstoLocallyUniformlyOn_univ] using hc

/-- At a continuous path, J1 continuity of a map amounts to sequential continuity for locally
uniform convergence. -/
theorem _root_.Continuous.cadlag_continuousAt_iff_forall_tendstoLocallyUniformly
    {F : Type*} [TopologicalSpace F] {f : Cadlag E → F} (hy : Continuous y) :
    ContinuousAt f y ↔ ∀ u : ℕ → Cadlag E, TendstoLocallyUniformly (fun n ↦ ⇑(u n)) y atTop →
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f y)) := by
  simp only [← tendsto_iff_tendstoLocallyUniformly hy]
  exact tendsto_nhds_iff_seq_tendsto

/-- **Paths close to a continuous path oscillate little at small scales.** If `y` is continuous,
then for every horizon `T` and every `ε > 0` there is a `δ > 0` such that all paths `x` in a
neighbourhood of `y` move by less than `ε` between any two times of `[0, T]` at distance less than
`δ`. The paths `x` may jump. -/
theorem _root_.Continuous.cadlag_exists_eventually_forall_edist_lt (hy : Continuous y) (T : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ᶠ x : Cadlag E in 𝓝 y, ∀ s ≤ T, ∀ t ≤ T, dist s t < δ → EDist.edist (x s) (x t) < ε := by
  have hunif := tendstoLocallyUniformly_iff_forall_isCompact.1
    ((tendsto_iff_tendstoLocallyUniformly hy).1 tendsto_id) (Icc 0 T) isCompact_Icc
  obtain ⟨V, hV, hVx⟩ := hunif.exists_eventually_forall_mem_uniformity
    (isCompact_Icc.uniformContinuousOn_of_continuous hy.continuousOn) (edist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 hV
  lift δ to ℝ≥0 using hδ.le
  exact ⟨δ, NNReal.coe_pos.1 hδ, hVx.mono fun x hx s hs t ht hst ↦
    hx s ⟨zero_le, hs⟩ t ⟨zero_le, ht⟩ (hδV hst)⟩

/-- The continuous paths with the compact-open topology form a closed subspace of
the half-line J1 space. -/
theorem isClosedEmbedding_ofContinuous : IsClosedEmbedding (ofContinuous (E := E)) := by
  have hlim {l : Filter C(ℝ≥0, E)} {g : C(ℝ≥0, E)} :
      Tendsto ofContinuous l (𝓝 (ofContinuous g)) ↔ l ≤ 𝓝 g := by
    rw [tendsto_iff_tendstoLocallyUniformly (by rw [coe_ofContinuous]; exact g.continuous),
      ← tendsto_id', ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
    simp only [id_eq, coe_ofContinuous]
  refine ⟨⟨isInducing_iff_nhds.2 fun f ↦ ?_, fun f g h ↦ ?_⟩, ?_⟩
  · exact le_antisymm (hlim.2 le_rfl).le_comap (hlim.1 tendsto_comap)
  · exact DFunLike.coe_injective (by rw [← coe_ofContinuous, h, coe_ofContinuous])
  · refine isClosed_iff_frequently.2 fun y hy ↦ mem_range_ofContinuous.2 ?_
    obtain ⟨r, -, hr⟩ := exists_orderIso_tendstoLocallyUniformly_of_tendsto
      (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))
    exact hr.continuous (hy.mono fun z hz ↦
      (mem_range_ofContinuous.1 hz).comp (r z).continuous)

/-- The continuous paths form a closed set for the J1 topology. -/
theorem isClosed_setOf_continuous : IsClosed {x : Cadlag E | Continuous x} := by
  simpa only [← mem_range_ofContinuous, ofPred_mem_eq] using
    (isClosedEmbedding_ofContinuous (E := E)).isClosed_range

/-- Continuous paths `f a` depending jointly continuously on the parameter `a` and on time depend
J1-continuously on `a`. -/
theorem _root_.Continuous.cadlagOfContinuous {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0 → E}
    (hf : Continuous (Function.uncurry f)) :
    Continuous fun a ↦ ofContinuous ⟨f a, hf.uncurry_left a⟩ :=
  isClosedEmbedding_ofContinuous.continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry _ hf)

end TauCeti.Cadlag
