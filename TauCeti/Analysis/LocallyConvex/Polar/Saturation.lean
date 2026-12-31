/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Polar.Topology

/-!
# Saturation of polar topologies

For a pairing `B` over a partially ordered seminormed commutative ring, saturation closes a
family under subsets, finite unions, scalar multiples and weakly closed absolutely convex
hulls. The least such family is described by `LinearMap.polarSaturation_min`. Saturation is
idempotent over the same ring.

Over the real or complex numbers, saturation preserves the topology of uniform convergence
(`LinearMap.polarTopology_polarSaturation`). By `LinearMap.hasBasis_nhds_zero_polarTopology`
and `LinearMap.IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero`, if some member
is nonempty, saturation gives exactly the sets whose polars are neighbourhoods of zero.
The closed absolutely convex hull of the empty set is empty, whereas its bipolar contains zero.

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
  {S | ∃ T : Set (Set F), T.Finite ∧ T ⊆ (univ : Set 𝕜) • 𝔖 ∧
    S ⊆ closedAbsConvexHull 𝕜 (⋃₀ T)}

variable {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set F)} {S : Set F}

/-- Membership in the saturation in terms of finite unions of scalar multiples. -/
theorem mem_polarSaturation_iff :
    S ∈ B.polarSaturation 𝔖 ↔
      let _ := weakTopology B.flip
      ∃ T : Set (Set F), T.Finite ∧ T ⊆ (univ : Set 𝕜) • 𝔖 ∧
        S ⊆ closedAbsConvexHull 𝕜 (⋃₀ T) :=
  Iff.rfl

/-- Membership in the saturation when `F` already carries the weak topology. -/
theorem mem_polarSaturation_iff_of_isWeak [TopologicalSpace F] [hB : B.flip.IsWeak] :
    S ∈ B.polarSaturation 𝔖 ↔ ∃ T : Set (Set F), T.Finite ∧ T ⊆ (univ : Set 𝕜) • 𝔖 ∧
      S ⊆ closedAbsConvexHull 𝕜 (⋃₀ T) := by
  rw [mem_polarSaturation_iff, ← (isWeak_iff_eq_weakTopology B.flip).mp hB]

variable (B) in
/-- A larger family has a larger saturation. -/
theorem polarSaturation_monotone : Monotone B.polarSaturation := by
  intro 𝔖 𝔗 h S hS
  obtain ⟨T, ht, hT, hsub⟩ := mem_polarSaturation_iff.mp hS
  exact mem_polarSaturation_iff.mpr ⟨T, ht, hT.trans (smul_subset_smul_left h), hsub⟩

variable (B 𝔖) in
/-- Every member of the family belongs to its saturation. -/
theorem subset_polarSaturation : 𝔖 ⊆ B.polarSaturation 𝔖 := by
  let _ := weakTopology B.flip
  intro S hS
  refine mem_polarSaturation_iff.mpr ⟨{S}, finite_singleton _, singleton_subset_iff.mpr ?_, ?_⟩
  · simpa only [one_smul] using smul_mem_smul (mem_univ (1 : 𝕜)) hS
  · rw [sUnion_singleton]
    exact subset_closedAbsConvexHull

/-- The empty union belongs to every saturation. -/
@[simp]
theorem empty_mem_polarSaturation : ∅ ∈ B.polarSaturation 𝔖 :=
  mem_polarSaturation_iff.mpr ⟨∅, finite_empty, empty_subset _, empty_subset _⟩

/-- A saturation is closed under taking subsets. -/
theorem mem_polarSaturation_of_subset {U : Set F} (h : S ⊆ U) (hU : U ∈ B.polarSaturation 𝔖) :
    S ∈ B.polarSaturation 𝔖 := by
  obtain ⟨T, ht, hT, hsub⟩ := mem_polarSaturation_iff.mp hU
  exact mem_polarSaturation_iff.mpr ⟨T, ht, hT, h.trans hsub⟩

/-- A saturation is closed under binary unions. -/
theorem union_mem_polarSaturation {U : Set F} (hS : S ∈ B.polarSaturation 𝔖)
    (hU : U ∈ B.polarSaturation 𝔖) : S ∪ U ∈ B.polarSaturation 𝔖 := by
  let _ := weakTopology B.flip
  obtain ⟨T, ht, hT, hs⟩ := mem_polarSaturation_iff.mp hS
  obtain ⟨V, hv, hV, hu⟩ := mem_polarSaturation_iff.mp hU
  refine mem_polarSaturation_iff.mpr ⟨T ∪ V, ht.union hv, union_subset hT hV, ?_⟩
  rw [sUnion_union]
  exact union_subset (hs.trans ((closedAbsConvexHull 𝕜).monotone subset_union_left))
    (hu.trans ((closedAbsConvexHull 𝕜).monotone subset_union_right))

/-- A saturation is closed under finite unions, including the empty union. -/
theorem sUnion_mem_polarSaturation {T : Set (Set F)} (ht : T.Finite)
    (hT : T ⊆ B.polarSaturation 𝔖) : ⋃₀ T ∈ B.polarSaturation 𝔖 := by
  induction T, ht using Set.Finite.induction_on with
  | empty => simp
  | @insert U T _ _ ih =>
    rw [sUnion_insert]
    exact union_mem_polarSaturation (hT (mem_insert _ _)) (ih (subset_insert _ _ |>.trans hT))

/-- A saturation is closed under weakly closed absolutely convex hulls. -/
theorem closedAbsConvexHull_mem_polarSaturation (hS : S ∈ B.polarSaturation 𝔖) :
    let _ := weakTopology B.flip
    closedAbsConvexHull 𝕜 S ∈ B.polarSaturation 𝔖 := by
  let _ := weakTopology B.flip
  obtain ⟨T, ht, hT, hs⟩ := mem_polarSaturation_iff.mp hS
  exact mem_polarSaturation_iff.mpr ⟨T, ht, hT,
    closedAbsConvexHull_min hs absConvex_convexClosedHull isClosed_closedAbsConvexHull⟩

/-- A saturation is closed under multiplication by any scalar. -/
theorem smul_mem_polarSaturation (c : 𝕜) (hS : S ∈ B.polarSaturation 𝔖) :
    c • S ∈ B.polarSaturation 𝔖 := by
  let _ := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  have := IsWeak.continuousSMul B.flip
  obtain ⟨T, ht, hT, hs⟩ := mem_polarSaturation_iff.mp hS
  refine mem_polarSaturation_iff.mpr ⟨(fun U ↦ c • U) '' T, ht.image _, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨a, -, V, hV, rfl⟩ := Set.mem_smul.mp (hT hU)
    simpa only [smul_smul] using smul_mem_smul (mem_univ (c * a)) hV
  rw [sUnion_image, ← smul_set_sUnion]
  -- Pull the hull back along scalar multiplication, which need not be invertible.
  let K := closedAbsConvexHull 𝕜 (c • ⋃₀ T)
  have hK : AbsConvex 𝕜 K := absConvex_convexClosedHull
  have hpre : closedAbsConvexHull 𝕜 (⋃₀ T) ⊆ (fun x ↦ c • x) ⁻¹' K := by
    refine closedAbsConvexHull_min (fun x hx ↦ subset_closedAbsConvexHull
      (smul_mem_smul_set hx)) ⟨?_, hK.2.smul_preimage c⟩
      (isClosed_closedAbsConvexHull.preimage (continuous_const_smul c))
    refine balanced_iff_smul_mem.mpr fun a ha x hx ↦ ?_
    rw [mem_preimage, smul_comm]
    exact hK.1.smul_mem ha hx
  exact smul_set_subset_iff.mpr fun _ hx ↦ hpre (hs hx)

/-- The saturation is the least family containing `𝔖` closed under subsets, finite unions,
scalar multiples and weakly closed absolutely convex hulls. -/
theorem polarSaturation_min {𝔗 : Set (Set F)} (h : 𝔖 ⊆ 𝔗)
    (hsub : ∀ ⦃S U⦄, S ⊆ U → U ∈ 𝔗 → S ∈ 𝔗)
    (hunion : ∀ ⦃T : Set (Set F)⦄, T.Finite → T ⊆ 𝔗 → ⋃₀ T ∈ 𝔗)
    (hsmul : ∀ (c : 𝕜) ⦃U⦄, U ∈ 𝔗 → c • U ∈ 𝔗)
    (hhull : let _ := weakTopology B.flip
             ∀ ⦃U⦄, U ∈ 𝔗 → closedAbsConvexHull 𝕜 U ∈ 𝔗) :
    B.polarSaturation 𝔖 ⊆ 𝔗 := by
  intro S hS
  obtain ⟨T, ht, hT, hs⟩ := mem_polarSaturation_iff.mp hS
  refine hsub hs (hhull (hunion ht ?_))
  intro U hU
  obtain ⟨c, -, V, hV, rfl⟩ := Set.mem_smul.mp (hT hU)
  exact hsmul c (h hV)

variable (B 𝔖) in
/-- Saturation is idempotent over any partially ordered seminormed commutative ring. -/
@[simp]
theorem polarSaturation_polarSaturation :
    B.polarSaturation (B.polarSaturation 𝔖) = B.polarSaturation 𝔖 :=
  subset_antisymm (polarSaturation_min subset_rfl
    (fun _ _ ↦ mem_polarSaturation_of_subset) (fun _ ↦ sUnion_mem_polarSaturation)
    (fun c _ ↦ smul_mem_polarSaturation c) (fun _ ↦ closedAbsConvexHull_mem_polarSaturation))
    (B.subset_polarSaturation _)

/-- A family with empty union has only the empty set in its saturation. -/
@[simp]
theorem polarSaturation_eq_singleton_empty_of_sUnion_eq_empty (h : ⋃₀ 𝔖 = ∅) :
    B.polarSaturation 𝔖 = {∅} := by
  let _ := weakTopology B.flip
  refine subset_antisymm ?_ (singleton_subset_iff.mpr empty_mem_polarSaturation)
  intro S hS
  obtain ⟨T, -, hT, hs⟩ := mem_polarSaturation_iff.mp hS
  have hzero : ⋃₀ T = ∅ := by
    refine sUnion_eq_empty.mpr fun U hU ↦ ?_
    obtain ⟨c, -, V, hV, rfl⟩ := Set.mem_smul.mp (hT hU)
    rw [sUnion_eq_empty.mp h V hV, smul_set_empty]
  rw [hzero] at hs
  exact mem_singleton_iff.mpr (subset_empty_iff.mp
    (hs.trans (closedAbsConvexHull_min subset_rfl AbsConvex.empty isClosed_empty)))

end SeminormedCommRing

variable [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
  {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {𝔖 : Set (Set F)} {S : Set F}

/-- Over the real or complex numbers, saturation consists of the sets with neighbourhood
polars, with the proviso that a nonempty set requires a nonempty original member. -/
theorem mem_polarSaturation_iff_polar_mem_nhds_zero_and_nonempty_imp :
    S ∈ B.polarSaturation 𝔖 ↔
      B.flip.polar S ∈ @nhds E (B.polarTopology 𝔖) 0 ∧ (S.Nonempty → (⋃₀ 𝔖).Nonempty) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup 𝕜
  let _ : AddCommGroup F := Module.addCommMonoidToAddCommGroup 𝕜
  let _ := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  let _ := B.polarTopology 𝔖
  constructor
  · intro hS
    constructor
    · obtain ⟨T, ht, hT, hs⟩ := mem_polarSaturation_iff.mp hS
      have hU : B.flip.polar (⋃₀ T) ∈ 𝓝 (0 : E) := by
        simp only [sUnion_eq_biUnion, polar_iUnion, biInter_mem ht]
        intro U hU
        obtain ⟨c, -, A, hA, rfl⟩ := Set.mem_smul.mp (hT hU)
        exact flip_polar_smul_mem_nhds_zero_polarTopology hA c
      rw [← B.flip.tripolar_eq_polar (⋃₀ T)] at hU
      refine mem_of_superset hU (B.flip.polar_antitone ?_)
      rw [IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero]
      exact hs.trans ((closedAbsConvexHull 𝕜).monotone (subset_insert _ _))
    · intro hne
      by_contra! hempty
      rw [polarSaturation_eq_singleton_empty_of_sUnion_eq_empty hempty] at hS
      exact hne.ne_empty (mem_singleton_iff.mp hS)
  rintro ⟨hS, hne⟩
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact empty_mem_polarSaturation
  obtain ⟨A, hA, ha⟩ := nonempty_sUnion.mp (hne h)
  obtain ⟨⟨T, c⟩, ⟨ht, hT⟩, hsub⟩ := (B.hasBasis_nhds_zero_polarTopology 𝔖).mem_iff.mp hS
  have hb : S ⊆ B.flip.flip.polar (B.flip.polar (c • ⋃₀ T)) :=
    (B.flip.polar_gc S _).mp hsub
  rw [IsWeak.flip_polar_polar_eq_closedAbsConvexHull_insert_zero] at hb
  refine mem_polarSaturation_of_subset hb (closedAbsConvexHull_mem_polarSaturation ?_)
  have hz := smul_mem_polarSaturation (0 : 𝕜) (B.subset_polarSaturation 𝔖 hA)
  rw [zero_smul_set ha, ← Set.singleton_zero] at hz
  rw [← singleton_union]
  exact union_mem_polarSaturation hz
    (smul_mem_polarSaturation c <| sUnion_mem_polarSaturation ht <|
      hT.trans (B.subset_polarSaturation 𝔖))

variable (B 𝔖)

/-- Over the real or complex numbers, saturating the family preserves the polar topology.
Neither weak boundedness nor separation of the pairing is required. -/
@[simp]
theorem polarTopology_polarSaturation :
    B.polarTopology (B.polarSaturation 𝔖) = B.polarTopology 𝔖 := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup 𝕜
  refine (B.polarTopology_antitone (B.subset_polarSaturation 𝔖)).antisymm ?_
  let _ := B.polarTopology 𝔖
  have := B.isTopologicalAddGroup_polarTopology 𝔖
  have := B.continuousConstSMul_polarTopology 𝔖
  exact (B.le_polarTopology_iff _).mpr fun _ h ↦
    (mem_polarSaturation_iff_polar_mem_nhds_zero_and_nonempty_imp.mp h).1

end LinearMap
