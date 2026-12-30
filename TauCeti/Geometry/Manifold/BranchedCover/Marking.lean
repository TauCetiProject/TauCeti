/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.BranchedCover

/-!
# The least marking of a surface branched cover

A finite set of interior values is a marking of a surface branched cover exactly when it contains
all values that have no evenly covered neighbourhood. These values themselves form a finite
marking, which is the least one under inclusion.

Every image of a point of local degree different from `1` belongs to the least marking. For a
closed map with Hausdorff source, the local homeomorphism criterion for closed maps with finite
fibres gives the reverse inclusion.

## Main results

* `TauCeti.IsBranchedCover.isLocalHomeomorphOn_iff_local_degree_one` identifies where the map is
  a local homeomorphism using the exponents.
* `TauCeti.IsBranchedCover.marking_iff` characterizes all finite markings.
* `TauCeti.IsBranchedCover.exists_isLeast_marking` gives the least marking as the set of values
  that have no evenly covered neighbourhood.
* `TauCeti.IsBranchedCover.marking_iff_of_isClosedMap` characterizes markings of a closed map with
  Hausdorff source by the images of points with exponent different from `1`.

## References

* The covering argument on the complement of the images of ramification points follows the
  proof pattern for holomorphic maps in Rado Kirov's *Jacobians*.
  [Original source](https://github.com/rkirov/jacobian-claude/blob/73212f7ef2bb46a7884710b18fe1e18b8509e3e5/Jacobians/JacobianConstruction/PeriodLattice.lean),
  [public integration](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/Jacobians/JacobianConstruction/PeriodLattice.lean#L489-L540),
  [provenance](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/Jacobians/PROVENANCE.md),
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/Jacobians/LICENSE).
-/

public section

open Set Topology

open scoped Manifold

namespace TauCeti.IsBranchedCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
  [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {B B' : Finset Y} {e : X → ℕ}

/-- A branched cover is a local homeomorphism along `S` exactly when its exponents there are `1`. -/
theorem isLocalHomeomorphOn_iff_local_degree_one (hp : IsBranchedCover p B e) {S : Set X} :
    IsLocalHomeomorphOn p S ↔ ∀ x ∈ S, e x = 1 := by
  constructor
  · intro h x hx
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hxi | hxb
    · obtain ⟨φ, hxφ, hφ⟩ := h x hx
      refine (hp.local_power x hxi).eq_one_iff_exists_injOn.2
        ⟨φ.source, φ.open_source.mem_nhds hxφ, ?_⟩
      rw [hφ]
      exact φ.injOn
    · exact hp.local_degree_one_boundary x hxb
  · intro h
    refine IsLocalHomeomorphOn.mk p S fun x hx ↦ ?_
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hxi | hxb
    · obtain ⟨φ, ψ, hxφ, hmaps, -, -, hpow⟩ := isLocalPowerAt_iff.1 (hp.local_power x hxi)
      rw [h x hx] at hpow
      have hmodel {z : X} (hz : z ∈ φ.source) : ψ (p z) = φ z := by
        simpa only [φ.left_inv hz, pow_one] using hpow _ (φ.map_source hz)
      refine ⟨φ.trans ψ.symm, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨hxφ, mem_preimage.2 (hmodel hxφ ▸ ψ.map_source (hmaps hxφ))⟩
      · intro z hz
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
        rw [OpenPartialHomeomorph.trans_apply]
        exact (ψ.eq_symm_apply (hmaps hz.1) (mem_preimage.1 hz.2)).2 (hmodel hz.1)
    · obtain ⟨φ, hxφ, hφ⟩ := hp.boundary_unramified x hxb
      exact ⟨φ, hxφ, fun z _ ↦ congrFun hφ z⟩

/-- A branched cover is a covering map on the complement of its marking, in the ambient spaces. -/
theorem isCoveringMapOn_compl_marking (hp : IsBranchedCover p B e) :
    IsCoveringMapOn p (B : Set Y)ᶜ := by
  have : T1Space Y := (𝓡∂ 2).t1Space Y
  have hB : IsOpen (B : Set Y)ᶜ := B.isClosed.isOpen_compl
  exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hB (hB.preimage hp.continuous)
    hp.covering_off_branch

/-- Every value with no evenly covered neighbourhood belongs to the marking. -/
theorem not_isEvenlyCovered_subset_marking (hp : IsBranchedCover p B e) :
    {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} ⊆ (B : Set Y) :=
  (compl_subset_comm (s := {y | IsEvenlyCovered p y (p ⁻¹' {y})})).2
    hp.isCoveringMapOn_compl_marking

/-- Only finitely many values of a branched cover have no evenly covered neighbourhood. -/
theorem finite_not_isEvenlyCovered (hp : IsBranchedCover p B e) :
    {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})}.Finite :=
  B.finite_toSet.subset hp.not_isEvenlyCovered_subset_marking

/-- A replacement marking is admissible if and only if it consists of interior values and contains
all values with no evenly covered neighbourhood. -/
theorem marking_iff (hp : IsBranchedCover p B e) :
    IsBranchedCover p B' e ↔
      {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} ⊆ (B' : Set Y) ∧
        (B' : Set Y) ⊆ (𝓡∂ 2).interior Y := by
  refine ⟨fun hp' ↦ ⟨hp'.not_isEvenlyCovered_subset_marking, hp'.branch_values_interior⟩, ?_⟩
  rintro ⟨hD, hInt⟩
  have hcover : IsCoveringMapOn p (B' : Set Y)ᶜ :=
    (compl_subset_comm (s := {y | IsEvenlyCovered p y (p ⁻¹' {y})})).1 hD
  exact { hp with
    branch_values_interior := hInt
    covering_off_branch := hcover.isCoveringMap_restrictPreimage
    local_degree_one_off_branch :=
      hp.isLocalHomeomorphOn_iff_local_degree_one.1 hcover.isLocalHomeomorphOn }

/-- The values with no evenly covered neighbourhood form the least marking. -/
theorem exists_isLeast_marking (hp : IsBranchedCover p B e) :
    ∃ B₀ : Finset Y, (B₀ : Set Y) = {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} ∧
      IsLeast {B' : Finset Y | IsBranchedCover p B' e} B₀ := by
  let hD := hp.finite_not_isEvenlyCovered
  refine ⟨hD.toFinset, hD.coe_toFinset, ?_, ?_⟩
  · apply hp.marking_iff.2
    rw [hD.coe_toFinset]
    exact ⟨Subset.rfl, hp.not_isEvenlyCovered_subset_marking.trans hp.branch_values_interior⟩
  · intro B' (hB' : IsBranchedCover p B' e)
    apply Finset.coe_subset.1
    simpa only [hD.coe_toFinset] using hB'.not_isEvenlyCovered_subset_marking

/-- The intersection of two admissible markings is admissible. -/
theorem inter_marking [DecidableEq Y] {e' : X → ℕ} (hp : IsBranchedCover p B e)
    (hp' : IsBranchedCover p B' e') : IsBranchedCover p (B ∩ B') e := by
  apply hp.marking_iff.2
  rw [Finset.coe_inter]
  exact ⟨subset_inter hp.not_isEvenlyCovered_subset_marking hp'.not_isEvenlyCovered_subset_marking,
    inter_subset_left.trans hp.branch_values_interior⟩

/-- The image of every point with exponent different from `1` has no evenly covered
neighbourhood. -/
theorem image_ne_one_subset_not_isEvenlyCovered (hp : IsBranchedCover p B e) :
    p '' {x | e x ≠ 1} ⊆ {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} := by
  have hcover : IsCoveringMapOn p {y | IsEvenlyCovered p y (p ⁻¹' {y})} := fun _ hy ↦ hy
  have hone := hp.isLocalHomeomorphOn_iff_local_degree_one.1 hcover.isLocalHomeomorphOn
  exact image_subset_iff.2 fun x hx hy ↦ hx (hone x hy)

/-- For a closed branched cover with Hausdorff source, the values with no evenly covered
neighbourhood are precisely the images of points with exponent different from `1`. -/
theorem not_isEvenlyCovered_eq_image_ne_one [T2Space X] (hp : IsBranchedCover p B e)
    (hclosed : IsClosedMap p) :
    {y | ¬ IsEvenlyCovered p y (p ⁻¹' {y})} = p '' {x | e x ≠ 1} := by
  have hcover : IsCoveringMapOn p (p '' {x | e x ≠ 1})ᶜ := by
    refine hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ ↦ hp.finite_fibers y) <|
      hp.isLocalHomeomorphOn_iff_local_degree_one.2 fun x hx ↦ ?_
    by_contra he
    exact hx ⟨x, he, rfl⟩
  exact subset_antisymm
    ((compl_subset_comm (s := {y | IsEvenlyCovered p y (p ⁻¹' {y})})).2 hcover)
    hp.image_ne_one_subset_not_isEvenlyCovered

/-- For a closed branched cover with Hausdorff source, a replacement marking is admissible exactly
when it consists of interior values and contains the images of all points with exponent different
from `1`. -/
theorem marking_iff_of_isClosedMap [T2Space X] (hp : IsBranchedCover p B e)
    (hclosed : IsClosedMap p) :
    IsBranchedCover p B' e ↔
      p '' {x | e x ≠ 1} ⊆ (B' : Set Y) ∧ (B' : Set Y) ⊆ (𝓡∂ 2).interior Y := by
  rw [hp.marking_iff, hp.not_isEvenlyCovered_eq_image_ne_one hclosed]

end TauCeti.IsBranchedCover
