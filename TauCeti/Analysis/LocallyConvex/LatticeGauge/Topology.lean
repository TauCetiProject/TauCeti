/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Basic
public import TauCeti.Analysis.Normed.Module.Seminorm.Nonarchimedean
import TauCeti.Analysis.LocallyConvex.Bounded
import TauCeti.Analysis.Normed.Field.Basic

/-!
# Open lattices and nonarchimedean seminorms

For a nontrivially normed ultrametric field `K`, write `O` for `Subring.unitClosedBall K`.
A topological vector space over `K` is locally convex in the nonarchimedean sense if
the open `O`-submodules form a neighbourhood basis at zero, i.e. it has
`IsLinearTopology O E`. By `TauCeti.isLinearTopology_iff_exists_withSeminorms` this is
equivalent to being defined by a family of nonarchimedean seminorms.

The gauges of the open lattices themselves give such a family. One lattice need not be
bounded or its gauge separating. In the other direction one takes balls for finite suprema
of the given seminorms. This lets one use `WithSeminorms` for analytic estimates while
describing the topology and bounded sets in terms of submodules.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, §§4–5.
-/

public section

open Bornology Filter Set Topology
open scoped Pointwise

universe v

section Seminorms

variable {K E ι : Type*} [NormedField K] [IsUltrametricDist K] [AddCommGroup E]
  [Module K E] [TopologicalSpace E] {p : SeminormFamily K E ι}

/-- A family of nonarchimedean seminorms gives a basis of submodules over the ring of
integers, even for a nonseparated topology. -/
theorem WithSeminorms.isLinearTopology (hp : WithSeminorms p)
    (hna : ∀ i, IsNonarchimedean (p i)) : IsLinearTopology (Subring.unitClosedBall K) E := by
  rw [isLinearTopology_iff_hasBasis_submodule]
  refine hp.hasBasis_zero_closedBall.to_hasBasis (fun sr hr ↦ ?_)
    (fun _ ↦ hp.hasBasis_zero_closedBall.mem_iff.mp)
  have hsup : IsNonarchimedean (sr.1.sup p : Seminorm K E) :=
    TauCeti.isNonarchimedean_finsetSup fun i _ ↦ hna i
  refine ⟨(sr.1.sup p).closedBallSubmodule hsup hr.le, ?_, ?_⟩
  · rw [Seminorm.coe_closedBallSubmodule]
    exact hp.hasBasis_zero_closedBall.mem_of_mem hr
  · rw [Seminorm.coe_closedBallSubmodule]

end Seminorms

namespace TauCeti

variable {K : Type*} {E : Type v} [NontriviallyNormedField K] [AddCommGroup E]
  [Module K E] [TopologicalSpace E]

/-- An absorbent additive balanced set is a neighbourhood of zero exactly when its
scalar lattice gauge is continuous. -/
theorem _root_.Balanced.continuous_latticeGauge_iff [IsTopologicalAddGroup E]
    [ContinuousConstSMul K E]
    {s : Set E} (hb : Balanced K s) (hadd : s + s ⊆ s) (hs : Absorbent K s) :
    Continuous (latticeGauge K s) ↔ s ∈ 𝓝 0 := by
  rw [← coe_latticeGaugeSeminorm hb hadd hs]
  constructor
  · intro h
    refine mem_of_superset (Seminorm.ball_mem_nhds h one_pos) fun x hx ↦ ?_
    rw [Seminorm.mem_ball_zero, coe_latticeGaugeSeminorm] at hx
    exact mem_of_latticeGauge_lt_one hb hs hx
  · intro h
    refine Seminorm.continuous' (r := 1) (mem_of_superset h fun x hx ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, coe_latticeGaugeSeminorm]
    exact latticeGauge_le_one hx

/-- A closed balanced absorbent set has lower semicontinuous scalar lattice gauge.
This holds for discrete and dense value groups alike. -/
theorem _root_.IsClosed.lowerSemicontinuous_latticeGauge [ContinuousConstSMul K E]
    {s : Set E} (hc : IsClosed s) (hb : Balanced K s) (ha : Absorbent K s) :
    LowerSemicontinuous (latticeGauge K s) := by
  intro x r hr
  by_cases hr₀ : r < 0
  · exact Eventually.of_forall fun y ↦ hr₀.trans_le (latticeGauge_nonneg s y)
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  have ht₀ := (not_lt.mp hr₀).trans_lt hrt
  obtain ⟨a, ha', haR, hdom⟩ := NormedField.exists_norm_lt_forall_norm_le K ht₀ ht
  have hx : x ∉ a • s := fun h ↦ (latticeGauge_le_norm ha' h).not_gt haR
  filter_upwards [(hc.smul_of_ne_zero ha').isOpen_compl.mem_nhds hx] with y hy
  refine hrt.trans_le (le_of_not_gt fun h ↦ ?_)
  obtain ⟨b, -, hby, hbt⟩ := (latticeGauge_lt_iff ha).mp h
  exact hy (hb.smul_mono (hdom b hbt) hby)

variable [IsUltrametricDist K]

/-- An absorbent submodule over the integers is open if and only if its gauge is
continuous. -/
theorem _root_.Submodule.isOpen_iff_continuous_latticeGauge [IsTopologicalAddGroup E]
    [ContinuousConstSMul K E] (L : Submodule (Subring.unitClosedBall K) E)
    (ha : Absorbent K (L : Set E)) :
    IsOpen (L : Set E) ↔ Continuous (latticeGauge K (L : Set E)) := by
  rw [L.balanced.continuous_latticeGauge_iff (coe_add_coe L).subset ha]
  exact ⟨fun h ↦ h.mem_nhds L.zero_mem, L.toAddSubgroup.isOpen_of_mem_nhds⟩

variable (K E) [IsTopologicalAddGroup E] [ContinuousSMul K E]

/-- The gauges of all open lattices define the topology of a nonarchimedean locally
convex space. No single lattice has to be bounded. -/
theorem withSeminorms_openLatticeGauge [IsLinearTopology (Subring.unitClosedBall K) E] :
    WithSeminorms fun L : {L : Submodule (Subring.unitClosedBall K) E // IsOpen (L : Set E)} ↦
      latticeGaugeSeminorm K L.val.balanced (coe_add_coe L.val).subset
        (absorbent_nhds_zero (L.property.mem_nhds L.val.zero_mem)) := by
  apply SeminormFamily.withSeminorms_of_hasBasis
  refine (IsLinearTopology.hasBasis_open_submodule (Subring.unitClosedBall K)).to_hasBasis
    (fun L hL ↦ ?_) (fun U hU ↦ ?_)
  · refine ⟨_, SeminormFamily.basisSets_singleton_mem _ ⟨L, hL⟩ one_pos, fun x hx ↦ ?_⟩
    rw [id, Seminorm.mem_ball_zero, coe_latticeGaugeSeminorm] at hx
    exact mem_of_latticeGauge_lt_one L.balanced
      (absorbent_nhds_zero (hL.mem_nhds L.zero_mem)) hx
  · apply (IsLinearTopology.hasBasis_open_submodule (Subring.unitClosedBall K)).mem_iff.mp
    refine SeminormFamily.basisSets_mem_nhds _ (fun L ↦ ?_) U hU
    rw [coe_latticeGaugeSeminorm]
    exact (L.val.isOpen_iff_continuous_latticeGauge
      (absorbent_nhds_zero (L.property.mem_nhds L.val.zero_mem))).mp L.property

/-- The open-lattice and ultrametric seminorm descriptions of nonarchimedean local
convexity agree. The index type can be taken in the universe of the vector space. -/
theorem isLinearTopology_iff_exists_withSeminorms :
    IsLinearTopology (Subring.unitClosedBall K) E ↔
      ∃ (ι : Type v) (p : SeminormFamily K E ι), WithSeminorms p ∧
        ∀ i, IsNonarchimedean (p i) := by
  constructor
  · intro h
    refine ⟨_, _, withSeminorms_openLatticeGauge K E, fun L ↦ ?_⟩
    rw [coe_latticeGaugeSeminorm]
    exact isNonarchimedean_latticeGauge L.val.balanced (coe_add_coe L.val).subset
      (absorbent_nhds_zero (L.property.mem_nhds L.val.zero_mem))
  · rintro ⟨ι, p, hp, hna⟩
    exact hp.isLinearTopology hna

end TauCeti

section Bounded

variable {K E : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
  {s : Set E}

/-- Von Neumann boundedness in a nonarchimedean locally convex space is tested by
a single dilation of each open lattice. -/
theorem TauCeti.isVonNBounded_iff_forall_isOpen_submodule [IsUltrametricDist K]
    [TopologicalSpace E] [ContinuousAdd E] [IsLinearTopology (Subring.unitClosedBall K) E] :
    IsVonNBounded K s ↔ ∀ L : Submodule (Subring.unitClosedBall K) E, IsOpen (L : Set E) →
      ∃ a : K, a ≠ 0 ∧ s ⊆ a • (L : Set E) := by
  rw [(IsLinearTopology.hasBasis_open_submodule (Subring.unitClosedBall K)).isVonNBounded_iff]
  exact forall_congr' fun L ↦ forall_congr' fun _ ↦
    L.balanced.absorbs_iff_exists_smul

end Bounded
