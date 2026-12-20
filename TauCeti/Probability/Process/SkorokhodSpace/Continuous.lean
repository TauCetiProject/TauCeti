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
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuous paths in the half-line Skorokhod space

`TauCeti.Cadlag.tendsto_iff_tendstoLocallyUniformly` identifies J1 convergence to a continuous
limit with locally uniform convergence, even when the approximating paths jump. In particular
the inclusion of continuous paths with the compact-open topology is a closed embedding
(`TauCeti.Cadlag.isClosedEmbedding_ofContinuous`). This lets one transfer convergence in law
of continuous processes to the space of càdlàg paths.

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
    (h : TendstoLocallyUniformly (fun i ↦ ⇑(x i)) y l) : Tendsto x l (𝓝 y) := by
  refine tendsto_of_tendsto_orderIso (r := fun _ ↦ OrderIso.refl _) (fun _ ↦ tendsto_const_nhds)
    fun T ↦ ?_
  have hT : IsCompact (Iic T) := (Icc_bot (a := T)) ▸ isCompact_Icc
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.1 h _ hT
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 hu ε hε] with i hi
  refine iSup₂_le fun t ht ↦ ?_
  rw [OrderIso.refl_apply, edist_comm]
  exact (hi t ht).le

/-- Align the paths locally uniformly while the inverse time changes tend uniformly to
the identity. The inverse direction allows removal of the time changes at continuous limits. -/
private theorem exists_alignment (h : Tendsto x l (𝓝 y)) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, TendstoUniformly (fun i ↦ ⇑(r i).symm) id l ∧
      TendstoLocallyUniformly (fun i t ↦ x i (r i t)) y l := by
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso.1 h
  refine ⟨r, ?_, ?_⟩
  · rw [EMetric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hr.eventually_lt_const hε] with i hi t
    simpa only [OrderIso.apply_symm_apply, id_eq] using
      (le_iSup (fun s ↦ edist (r i s) s) ((r i).symm t)).trans_lt hi
  · refine tendstoLocallyUniformly_of_forall_exists_nhds fun t ↦
      ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t), ?_⟩
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hx (t + 1)).eventually_lt_const hε] with i hi s hs
    rw [edist_comm]
    exact (le_iSup₂_of_le s hs le_rfl).trans_lt hi

/-- J1 convergence to a continuous path is equivalent to locally uniform convergence.
The approximating paths need only be càdlàg. -/
theorem tendsto_iff_tendstoLocallyUniformly (hy : Continuous y) :
    Tendsto x l (𝓝 y) ↔ TendstoLocallyUniformly (fun i ↦ ⇑(x i)) y l := by
  refine ⟨fun h ↦ ?_, tendsto_of_tendstoLocallyUniformly⟩
  obtain ⟨r, hr, hx⟩ := exists_alignment h
  have hinv := (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    continuousOn_id).1 (tendstoLocallyUniformlyOn_univ.2 hr.tendstoLocallyUniformly)
  have hc := (tendstoLocallyUniformlyOn_univ.2 hx).comp_of_tendsto
    (g := fun i ↦ ⇑(r i).symm) isOpen_univ
    hy.continuousOn isOpen_univ continuousOn_id (mapsTo_univ _ _) hinv
  simpa only [OrderIso.apply_symm_apply, Function.comp_id, tendstoLocallyUniformlyOn_univ] using hc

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
    obtain ⟨r, -, hr⟩ := exists_alignment (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))
    exact hr.continuous (hy.mono fun z hz ↦
      (mem_range_ofContinuous.1 hz).comp (r z).continuous)

end TauCeti.Cadlag
