/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Polar.Topology
import TauCeti.Analysis.LocallyConvex.Polynormable

/-!
# Saturation and recovery of polar topologies

For a pairing `B`, the saturation of a family of subsets of `F` consists of the subsets of
weakly closed absolutely convex hulls of finite unions of scalar multiples of its members.
Passing to this family preserves the topology of uniform convergence
(`LinearMap.polarTopology_polarSaturation`). If some member is nonempty, saturation gives
exactly the sets whose polars are neighbourhoods of zero. The empty case matters because the
closed absolutely convex hull of the empty set is empty, whereas its bipolar contains zero.

Conversely, starting from a locally convex topology compatible with the pairing, the family
of sets whose polars are neighbourhoods of zero recovers that topology. For the canonical
pairing these are the equicontinuous subsets of the dual
(`LinearMap.polarTopology_topDualPairing_flip_setOf_equicontinuous`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Ch. III §3 and Ch. IV §1.
* G. Köthe, *Topological Vector Spaces I*, §21.
-/

public section

open Filter Set Topology
open scoped ComplexOrder Pointwise

namespace LinearMap

variable {𝕜 E F : Type*}

section SeminormedCommRing

variable [SeminormedCommRing 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- The saturation of a family for the pairing `B`. Each set in the finite union may use
its own scalar. Closure is taken in the weak topology on `F`. -/
def polarSaturation (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F)) : Set (Set F) :=
  let _ := weakTopology B.flip
  {S | ∃ T : Set (Set F), T.Finite ∧ (∀ U ∈ T, ∃ A ∈ 𝔖, ∃ c : 𝕜, U = c • A) ∧
    S ⊆ closedAbsConvexHull 𝕜 (⋃₀ T)}

variable {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set F)} {S : Set F}

/-- Membership in the saturation in terms of finite unions of scalar multiples. -/
theorem mem_polarSaturation_iff :
    S ∈ B.polarSaturation 𝔖 ↔
      let _ := weakTopology B.flip
      ∃ T : Set (Set F), T.Finite ∧ (∀ U ∈ T, ∃ A ∈ 𝔖, ∃ c : 𝕜, U = c • A) ∧
        S ⊆ closedAbsConvexHull 𝕜 (⋃₀ T) :=
  Iff.rfl

variable (B) in
/-- A larger family has a larger saturation. -/
theorem polarSaturation_mono : Monotone B.polarSaturation := by
  intro 𝔖 𝔗 h S hS
  obtain ⟨T, ht, hT, hsub⟩ := mem_polarSaturation_iff.mp hS
  refine mem_polarSaturation_iff.mpr ⟨T, ht, fun U hU ↦ ?_, hsub⟩
  obtain ⟨A, hA, hc⟩ := hT U hU
  exact ⟨A, h hA, hc⟩

variable (B 𝔖) in
/-- Every member of the family belongs to its saturation. -/
theorem subset_polarSaturation : 𝔖 ⊆ B.polarSaturation 𝔖 := by
  let _ := weakTopology B.flip
  intro S hS
  refine mem_polarSaturation_iff.mpr ⟨{S}, finite_singleton _, ?_, ?_⟩
  · simp only [mem_singleton_iff, forall_eq]
    exact ⟨S, hS, 1, (one_smul _ _).symm⟩
  · rw [sUnion_singleton]
    exact subset_closedAbsConvexHull

end SeminormedCommRing

variable [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set F)} {S : Set F}

/-- Saturation consists of the sets with neighbourhood polars, with the proviso that
a nonempty set requires at least one nonempty member of the original family. -/
theorem mem_polarSaturation_iff_polar_mem_nhds_zero :
    S ∈ B.polarSaturation 𝔖 ↔
      B.flip.polar S ∈ @nhds E (B.polarTopology 𝔖) 0 ∧ (S.Nonempty → (⋃₀ 𝔖).Nonempty) := by
  let _ := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  let _ := B.polarTopology 𝔖
  rw [mem_polarSaturation_iff]
  constructor
  · rintro ⟨T, ht, hT, hS⟩
    constructor
    · have hU : B.flip.polar (⋃₀ T) ∈ 𝓝 (0 : E) := by
        simp only [sUnion_eq_biUnion, polar_iUnion, biInter_mem ht]
        intro U hU
        obtain ⟨A, hA, c, rfl⟩ := hT U hU
        have h := (B.hasBasis_nhds_zero_polarTopology 𝔖).mem_of_mem
          (i := ({A}, c)) ⟨finite_singleton _, singleton_subset_iff.mpr hA⟩
        simpa only [sUnion_singleton] using h
      rw [← B.flip.tripolar_eq_polar (⋃₀ T)] at hU
      refine mem_of_superset hU (B.flip.polar_antitone ?_)
      rw [IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero]
      exact hS.trans ((closedAbsConvexHull 𝕜).monotone (subset_insert _ _))
    · intro hne
      have hne' : (⋃₀ T).Nonempty := by
        by_contra! hempty
        rw [hempty] at hS
        exact hne.ne_empty (subset_empty_iff.mp
          (hS.trans (closedAbsConvexHull_min subset_rfl AbsConvex.empty isClosed_empty)))
      obtain ⟨_, U, hU, hy⟩ := hne'
      obtain ⟨A, hA, c, rfl⟩ := hT U hU
      obtain ⟨y, hy, -⟩ := hy
      exact ⟨y, mem_sUnion_of_mem hy hA⟩
  rintro ⟨hS, hne⟩
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact ⟨∅, finite_empty, by simp, empty_subset _⟩
  obtain ⟨y, A, hA, hy⟩ := hne h
  obtain ⟨⟨T, c⟩, ⟨ht, hT⟩, hsub⟩ := (B.hasBasis_nhds_zero_polarTopology 𝔖).mem_iff.mp hS
  -- Adjoin a zero multiple so the union contains the zero inserted by the bipolar theorem.
  refine ⟨insert ((0 : 𝕜) • A) ((fun U ↦ c • U) '' T), (ht.image _).insert _, ?_, ?_⟩
  · rintro U (rfl | ⟨V, hV, rfl⟩)
    · exact ⟨A, hA, 0, rfl⟩
    · exact ⟨V, hT hV, c, rfl⟩
  · have hb : S ⊆ B.flip.flip.polar (B.flip.polar (c • ⋃₀ T)) :=
      (B.flip.polar_gc S _).mp hsub
    rw [IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero] at hb
    refine hb.trans ((closedAbsConvexHull 𝕜).monotone ?_)
    rw [sUnion_insert, sUnion_image, smul_set_sUnion]
    exact insert_subset (Or.inl ⟨y, hy, zero_smul _ _⟩) subset_union_right

variable (B 𝔖)

/-- Saturating the family does not change the polar topology. Neither weak boundedness
nor separation of the pairing is required. -/
@[simp]
theorem polarTopology_polarSaturation :
    B.polarTopology (B.polarSaturation 𝔖) = B.polarTopology 𝔖 := by
  refine (B.polarTopology_antitone (B.subset_polarSaturation 𝔖)).antisymm ?_
  let _ := B.polarTopology 𝔖
  have := B.isTopologicalAddGroup_polarTopology 𝔖
  have := B.continuousConstSMul_polarTopology 𝔖
  exact (B.le_polarTopology_iff _).mpr fun _ h ↦
    (mem_polarSaturation_iff_polar_mem_nhds_zero.mp h).1

/-- Saturating a family twice gives the same family as saturating it once. -/
@[simp]
theorem polarSaturation_polarSaturation :
    B.polarSaturation (B.polarSaturation 𝔖) = B.polarSaturation 𝔖 := by
  refine subset_antisymm ?_ (B.subset_polarSaturation _)
  intro S hS
  rw [mem_polarSaturation_iff_polar_mem_nhds_zero, polarTopology_polarSaturation] at hS
  refine mem_polarSaturation_iff_polar_mem_nhds_zero.mpr ⟨hS.1, fun h ↦ ?_⟩
  obtain ⟨y, A, hA, hy⟩ := hS.2 h
  exact (mem_polarSaturation_iff_polar_mem_nhds_zero.mp hA).2 ⟨y, hy⟩

variable [t : TopologicalSpace E] [PolynormableSpace 𝕜 E]

/-- A locally convex topology compatible with a pairing is recovered by uniform convergence
on the sets whose polars are neighbourhoods of zero. -/
theorem polarTopology_setOf_polar_mem_nhds_zero [B.IsCompatibleDual] :
    B.polarTopology {S | B.flip.polar S ∈ 𝓝 (0 : E)} = t := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := PolynormableSpace.toLocallyConvexSpace 𝕜 E
  let 𝔈 := {S | B.flip.polar S ∈ 𝓝 (0 : E)}
  refine le_antisymm ?_ ((B.le_polarTopology_iff 𝔈).mpr fun S hS ↦ hS)
  have hzero : @nhds E (B.polarTopology 𝔈) 0 ≤ 𝓝 0 := by
    refine (nhds_hasBasis_absConvex_closed 𝕜 E).ge_iff.mpr fun U ⟨hU, hc, ha⟩ ↦ ?_
    have hmem : B.polar U ∈ 𝔈 := mem_of_superset hU (B.subset_bipolar U)
    have hpol : B.flip.polar (B.polar U) ∈ @nhds E (B.polarTopology 𝔈) 0 :=
      setOf_forall_norm_le_mem_nhds_zero_polarTopology (B := B) hmem one_pos
    rw [flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace] at hpol
    exact mem_of_superset hpol
      (closedAbsConvexHull_min (insert_subset (mem_of_mem_nhds hU) subset_rfl) ha hc)
  have := B.isTopologicalAddGroup_polarTopology 𝔈
  refine le_of_nhds_le_nhds fun x ↦ ?_
  rw [← @map_add_left_nhds_zero E (B.polarTopology 𝔈) _ _ x, ← map_add_left_nhds_zero x]
  exact Filter.map_mono hzero

/-- A locally convex space carries the topology of uniform convergence on the equicontinuous
subsets of its continuous dual. No separation assumption is needed. -/
theorem polarTopology_topDualPairing_flip_setOf_equicontinuous :
    (topDualPairing 𝕜 E).flip.polarTopology
      {S : Set (StrongDual 𝕜 E) | Equicontinuous (fun f : S ↦ (f.val : E → 𝕜))} = t := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  refine Eq.trans ?_ (polarTopology_setOf_polar_mem_nhds_zero (topDualPairing 𝕜 E).flip)
  congr 1
  ext S
  simp only [mem_ofPred_eq, flip_flip]
  have h := StrongDual.equicontinuous_iff_exists_range_subset_polar (f := fun f : S ↦ f.val)
  simp only [Function.comp_def, Subtype.range_coe] at h
  rw [h]
  constructor
  · rintro ⟨U, hU, hS⟩
    exact mem_of_superset hU (((topDualPairing 𝕜 E).polar_gc S _).mpr hS)
  · exact fun h ↦ ⟨_, h, (topDualPairing 𝕜 E).subset_bipolar S⟩

end LinearMap
