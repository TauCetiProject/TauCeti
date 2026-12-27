/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Archimedean.Submonoid
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Topology.Algebra.Order.Submonoid
import TauCeti.Topology.Compactness.Compact

/-!
# Trapping regions, attracting blocks, and compact attractors

For `f : X → X` on a topological space, an open set `U` is a *trapping region*
(`TauCeti.IsTrappingRegion f U`) when `f '' closure U ⊆ U`, and a closed set `D` is an *attracting
block* (`TauCeti.IsAttractingBlock f D`) when `f '' D ⊆ interior D`. Dually, an open set `W` is a
*repelling region* (`TauCeti.IsRepellingRegion f W`) when `f ⁻¹' closure W ⊆ W`, and a closed set
`R` is a *repelling block* (`TauCeti.IsRepellingBlock f R`) when `f ⁻¹' R ⊆ interior R`. No
continuity is assumed in these definitions.

Complements exchange attracting and repelling notions; closures send regions to blocks and
interiors send blocks to regions; all four notions pass to positive iterates, finite intersections
and unions, and topological conjugacies, and for `h : X ≃ₜ X` the repelling notions of `h` are the
trapping/attracting notions of `h.symm`. For a compact attracting block `D` of a continuous map on a
Hausdorff space, `Λ = ⋂ n : ℕ, f^[n] '' D` is a compact invariant attractor in `interior D` whose
basin `TauCeti.attractingBasin f Λ = ⋃ n : ℕ, f^[n] ⁻¹' D` is open; conversely, every compact
invariant set with a uniformly attracted compact neighbourhood arises from a compact attracting
block and a trapping region with compact closure. We also establish the flow and semiflow
counterparts (compactness, invariance, uniform attraction, and openness of the continuous-time
basin).

## Main declarations

* `TauCeti.IsTrappingRegion`, `TauCeti.IsAttractingBlock`, `TauCeti.IsRepellingRegion`,
  `TauCeti.IsRepellingBlock`, `TauCeti.attractingBasin`.
* `TauCeti.IsTrappingRegion.isAttractingBlock_closure`,
  `TauCeti.IsAttractingBlock.isTrappingRegion_interior`, `TauCeti.IsTrappingRegion.iterate`,
  `TauCeti.IsAttractingBlock.iterate`, `Homeomorph.isRepellingRegion_iff`,
  `Homeomorph.isRepellingBlock_iff`.
* `TauCeti.IsAttractingBlock.isCompact_iInter_image_iterate`,
  `TauCeti.IsAttractingBlock.image_iInter_image_iterate`,
  `TauCeti.IsAttractingBlock.eventually_image_iterate_subset`,
  `TauCeti.exists_isAttractingBlock_iff_isCompact_attractor`,
  `TauCeti.IsAttractingBlock.isOpen_attractingBasin`.
* `Flow.iInter_image_eq_iInter_iterate`, `Flow.isCompact_iInter_image`,
  `Flow.image_iInter_image_nonneg`, `Flow.eventually_image_subset`,
  `Flow.setOf_tendsto_nonneg_nhdsSet_eq_attractingBasin`,
  `Flow.isOpen_setOf_tendsto_nonneg_nhdsSet_iInter`, and ordered-group/real-flow counterparts.

## References

* C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS 38, AMS, 1978.
* C. Robinson, *Dynamical Systems: Stability, Symbolic Dynamics, and Chaos*, 2nd ed., CRC Press,
  1999.
-/

public section

open Filter Function Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {f : X → X} {U V W W' D D' R R' Λ K : Set X}

/-! ### Definitions and basic properties -/

/-- An open set `U` is a **trapping region** of `f` if `f '' closure U ⊆ U`. -/
structure IsTrappingRegion (f : X → X) (U : Set X) : Prop where
  /-- A trapping region is open. -/
  isOpen : IsOpen U
  /-- The image of the closure lies inside the region. -/
  image_closure_subset : f '' closure U ⊆ U

/-- A closed set `D` is an **attracting block** of `f` if `f '' D ⊆ interior D`. -/
structure IsAttractingBlock (f : X → X) (D : Set X) : Prop where
  /-- An attracting block is closed. -/
  isClosed : IsClosed D
  /-- The image of the block lies inside its interior. -/
  image_subset_interior : f '' D ⊆ interior D

/-- An open set `W` is a **repelling region** of `f` if `f ⁻¹' closure W ⊆ W`. -/
structure IsRepellingRegion (f : X → X) (W : Set X) : Prop where
  /-- A repelling region is open. -/
  isOpen : IsOpen W
  /-- The preimage of the closure lies inside the region. -/
  preimage_closure_subset : f ⁻¹' closure W ⊆ W

/-- A closed set `R` is a **repelling block** of `f` if `f ⁻¹' R ⊆ interior R`. -/
structure IsRepellingBlock (f : X → X) (R : Set X) : Prop where
  /-- A repelling block is closed. -/
  isClosed : IsClosed R
  /-- The preimage of the block lies inside its interior. -/
  preimage_subset_interior : f ⁻¹' R ⊆ interior R

theorem isTrappingRegion_iff : IsTrappingRegion f U ↔ IsOpen U ∧ f '' closure U ⊆ U :=
  ⟨fun h ↦ ⟨h.isOpen, h.image_closure_subset⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isAttractingBlock_iff : IsAttractingBlock f D ↔ IsClosed D ∧ f '' D ⊆ interior D :=
  ⟨fun h ↦ ⟨h.isClosed, h.image_subset_interior⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isRepellingRegion_iff : IsRepellingRegion f W ↔ IsOpen W ∧ f ⁻¹' closure W ⊆ W :=
  ⟨fun h ↦ ⟨h.isOpen, h.preimage_closure_subset⟩, fun h ↦ ⟨h.left, h.right⟩⟩
theorem isRepellingBlock_iff : IsRepellingBlock f R ↔ IsClosed R ∧ f ⁻¹' R ⊆ interior R :=
  ⟨fun h ↦ ⟨h.isClosed, h.preimage_subset_interior⟩, fun h ↦ ⟨h.left, h.right⟩⟩

/-- The empty set is a trapping region for every map. -/
@[simp] theorem isTrappingRegion_empty (f : X → X) : IsTrappingRegion f ∅ := ⟨isOpen_empty, by simp⟩
/-- The whole space is a trapping region for every map. -/
@[simp] theorem isTrappingRegion_univ (f : X → X) : IsTrappingRegion f univ :=
  ⟨isOpen_univ, subset_univ _⟩
/-- The empty set is an attracting block for every map. -/
@[simp] theorem isAttractingBlock_empty (f : X → X) : IsAttractingBlock f ∅ :=
  ⟨isClosed_empty, by simp⟩
/-- The whole space is an attracting block for every map. -/
@[simp] theorem isAttractingBlock_univ (f : X → X) : IsAttractingBlock f univ :=
  ⟨isClosed_univ, by simp⟩
/-- The empty set is a repelling region for every map. -/
@[simp] theorem isRepellingRegion_empty (f : X → X) : IsRepellingRegion f ∅ :=
  ⟨isOpen_empty, by simp⟩
/-- The whole space is a repelling region for every map. -/
@[simp] theorem isRepellingRegion_univ (f : X → X) : IsRepellingRegion f univ :=
  ⟨isOpen_univ, subset_univ _⟩
/-- The empty set is a repelling block for every map. -/
@[simp] theorem isRepellingBlock_empty (f : X → X) : IsRepellingBlock f ∅ :=
  ⟨isClosed_empty, by simp⟩
/-- The whole space is a repelling block for every map. -/
@[simp] theorem isRepellingBlock_univ (f : X → X) : IsRepellingBlock f univ :=
  ⟨isClosed_univ, by simp⟩

theorem IsTrappingRegion.mapsTo (h : IsTrappingRegion f U) : MapsTo f U U :=
  mapsTo_iff_image_subset.mpr ((image_mono subset_closure).trans h.image_closure_subset)
theorem IsAttractingBlock.mapsTo (h : IsAttractingBlock f D) : MapsTo f D D :=
  mapsTo_iff_image_subset.mpr (h.image_subset_interior.trans interior_subset)
theorem IsRepellingRegion.preimage_subset (h : IsRepellingRegion f W) : f ⁻¹' W ⊆ W :=
  (preimage_mono subset_closure).trans h.preimage_closure_subset
theorem IsRepellingBlock.preimage_subset (h : IsRepellingBlock f R) : f ⁻¹' R ⊆ R :=
  h.preimage_subset_interior.trans interior_subset

/-! ### Complement duality, lattice operations, and the identity map -/

/-- The complement of a set is a repelling region iff the set is an attracting block. -/
@[simp] theorem isRepellingRegion_compl_iff : IsRepellingRegion f Dᶜ ↔ IsAttractingBlock f D := by
  rw [isRepellingRegion_iff, isAttractingBlock_iff, isOpen_compl_iff, closure_compl,
    image_subset_iff, ← compl_subset_compl, preimage_compl, compl_compl, compl_compl]
/-- The complement of a set is a repelling block iff the set is a trapping region. -/
@[simp] theorem isRepellingBlock_compl_iff : IsRepellingBlock f Uᶜ ↔ IsTrappingRegion f U := by
  rw [isRepellingBlock_iff, isTrappingRegion_iff, isClosed_compl_iff, interior_compl,
    image_subset_iff, ← compl_subset_compl, preimage_compl, compl_compl, compl_compl]
/-- The complement of a set is an attracting block iff the set is a repelling region. -/
@[simp] theorem isAttractingBlock_compl_iff : IsAttractingBlock f Wᶜ ↔ IsRepellingRegion f W := by
  rw [← isRepellingRegion_compl_iff, compl_compl]
/-- The complement of a set is a trapping region iff the set is a repelling block. -/
@[simp] theorem isTrappingRegion_compl_iff : IsTrappingRegion f Rᶜ ↔ IsRepellingBlock f R := by
  rw [← isRepellingBlock_compl_iff, compl_compl]

theorem IsTrappingRegion.inter (hU : IsTrappingRegion f U) (hV : IsTrappingRegion f V) :
    IsTrappingRegion f (U ∩ V) :=
  ⟨hU.isOpen.inter hV.isOpen, (image_mono closure_inter_subset).trans <|
    (image_inter_subset f _ _).trans (inter_subset_inter hU.image_closure_subset
      hV.image_closure_subset)⟩
theorem IsAttractingBlock.inter (hD : IsAttractingBlock f D) (hD' : IsAttractingBlock f D') :
    IsAttractingBlock f (D ∩ D') :=
  ⟨hD.isClosed.inter hD'.isClosed, interior_inter (s := D) (t := D') ▸
    (image_inter_subset f D D').trans
      (inter_subset_inter hD.image_subset_interior hD'.image_subset_interior)⟩
theorem IsRepellingRegion.inter (hW : IsRepellingRegion f W) (hW' : IsRepellingRegion f W') :
    IsRepellingRegion f (W ∩ W') :=
  ⟨hW.isOpen.inter hW'.isOpen, (preimage_mono closure_inter_subset).trans
    (inter_subset_inter hW.preimage_closure_subset hW'.preimage_closure_subset)⟩
theorem IsRepellingBlock.inter (hR : IsRepellingBlock f R) (hR' : IsRepellingBlock f R') :
    IsRepellingBlock f (R ∩ R') :=
  ⟨hR.isClosed.inter hR'.isClosed, interior_inter (s := R) (t := R') ▸
    inter_subset_inter hR.preimage_subset_interior hR'.preimage_subset_interior⟩

theorem IsTrappingRegion.union (hU : IsTrappingRegion f U) (hV : IsTrappingRegion f V) :
    IsTrappingRegion f (U ∪ V) :=
  ⟨hU.isOpen.union hV.isOpen, by
    rw [closure_union, image_union]
    exact union_subset_union hU.image_closure_subset hV.image_closure_subset⟩
theorem IsAttractingBlock.union (hD : IsAttractingBlock f D) (hD' : IsAttractingBlock f D') :
    IsAttractingBlock f (D ∪ D') :=
  ⟨hD.isClosed.union hD'.isClosed, by
    rw [image_union]; exact union_subset
      (hD.image_subset_interior.trans (interior_mono subset_union_left))
      (hD'.image_subset_interior.trans (interior_mono subset_union_right))⟩
theorem IsRepellingRegion.union (hW : IsRepellingRegion f W) (hW' : IsRepellingRegion f W') :
    IsRepellingRegion f (W ∪ W') := by
  rw [← isAttractingBlock_compl_iff, compl_union]
  exact (isAttractingBlock_compl_iff.mpr hW).inter (isAttractingBlock_compl_iff.mpr hW')
theorem IsRepellingBlock.union (hR : IsRepellingBlock f R) (hR' : IsRepellingBlock f R') :
    IsRepellingBlock f (R ∪ R') := by
  rw [← isTrappingRegion_compl_iff, compl_union]
  exact (isTrappingRegion_compl_iff.mpr hR).inter (isTrappingRegion_compl_iff.mpr hR')

/-- A set is a trapping region of `id` iff it is clopen. -/
@[simp] theorem isTrappingRegion_id_iff : IsTrappingRegion (id : X → X) U ↔ IsClopen U := by
  rw [isTrappingRegion_iff, image_id, closure_subset_iff_isClosed, IsClopen, and_comm]
/-- A set is an attracting block of `id` iff it is clopen. -/
@[simp] theorem isAttractingBlock_id_iff : IsAttractingBlock (id : X → X) D ↔ IsClopen D := by
  rw [isAttractingBlock_iff, image_id, subset_interior_iff_isOpen, IsClopen]
/-- A set is a repelling region of `id` iff it is clopen. -/
@[simp] theorem isRepellingRegion_id_iff : IsRepellingRegion (id : X → X) W ↔ IsClopen W := by
  rw [isRepellingRegion_iff, preimage_id, closure_subset_iff_isClosed, IsClopen, and_comm]
/-- A set is a repelling block of `id` iff it is clopen. -/
@[simp] theorem isRepellingBlock_id_iff : IsRepellingBlock (id : X → X) R ↔ IsClopen R := by
  rw [isRepellingBlock_iff, preimage_id, subset_interior_iff_isOpen, IsClopen]

/-- On a preconnected space, the only trapping regions of `id` are `∅` and `univ`. -/
theorem isTrappingRegion_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsTrappingRegion (id : X → X) U ↔ U = ∅ ∨ U = univ :=
  isTrappingRegion_id_iff.trans isClopen_iff
theorem isAttractingBlock_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsAttractingBlock (id : X → X) D ↔ D = ∅ ∨ D = univ :=
  isAttractingBlock_id_iff.trans isClopen_iff
theorem isRepellingRegion_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsRepellingRegion (id : X → X) W ↔ W = ∅ ∨ W = univ :=
  isRepellingRegion_id_iff.trans isClopen_iff
theorem isRepellingBlock_id_iff_eq_empty_or_univ [PreconnectedSpace X] :
    IsRepellingBlock (id : X → X) R ↔ R = ∅ ∨ R = univ :=
  isRepellingBlock_id_iff.trans isClopen_iff

/-! ### Passage between regions and blocks, and positive iterates -/

/-- The closure of a trapping region is an attracting block. -/
theorem IsTrappingRegion.isAttractingBlock_closure (h : IsTrappingRegion f U) :
    IsAttractingBlock f (closure U) :=
  ⟨isClosed_closure, h.image_closure_subset.trans (interior_maximal subset_closure h.isOpen)⟩
/-- The interior of an attracting block is a trapping region. -/
theorem IsAttractingBlock.isTrappingRegion_interior (h : IsAttractingBlock f D) :
    IsTrappingRegion f (interior D) :=
  ⟨isOpen_interior,
    (image_mono (closure_minimal interior_subset h.isClosed)).trans h.image_subset_interior⟩
theorem IsRepellingRegion.isRepellingBlock_closure (h : IsRepellingRegion f W) :
    IsRepellingBlock f (closure W) :=
  ⟨isClosed_closure, h.preimage_closure_subset.trans (interior_maximal subset_closure h.isOpen)⟩
theorem IsRepellingBlock.isRepellingRegion_interior (h : IsRepellingBlock f R) :
    IsRepellingRegion f (interior R) :=
  ⟨isOpen_interior,
    (preimage_mono (closure_minimal interior_subset h.isClosed)).trans h.preimage_subset_interior⟩

/-- A trapping region of `f` is a trapping region of every positive iterate `f^[k]`. -/
theorem IsTrappingRegion.iterate (h : IsTrappingRegion f U) {k : ℕ} (hk : 0 < k) :
    IsTrappingRegion f^[k] U := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨h.isOpen, ?_⟩; rw [iterate_succ, image_comp]
  exact (image_mono h.image_closure_subset).trans (h.mapsTo.iterate m).image_subset
/-- An attracting block of `f` is an attracting block of every positive iterate `f^[k]`. -/
theorem IsAttractingBlock.iterate (h : IsAttractingBlock f D) {k : ℕ} (hk : 0 < k) :
    IsAttractingBlock f^[k] D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨h.isClosed, ?_⟩; rw [iterate_succ', image_comp]
  exact (image_mono (h.mapsTo.iterate m).image_subset).trans h.image_subset_interior
theorem IsRepellingRegion.iterate (h : IsRepellingRegion f W) {k : ℕ} (hk : 0 < k) :
    IsRepellingRegion f^[k] W :=
  isAttractingBlock_compl_iff.mp ((isAttractingBlock_compl_iff.mpr h).iterate hk)
theorem IsRepellingBlock.iterate (h : IsRepellingBlock f R) {k : ℕ} (hk : 0 < k) :
    IsRepellingBlock f^[k] R :=
  isTrappingRegion_compl_iff.mp ((isTrappingRegion_compl_iff.mpr h).iterate hk)

theorem IsTrappingRegion.iInter_image_iterate_closure (h : IsTrappingRegion f U) :
    (⋂ n : ℕ, f^[n] '' closure U) = ⋂ n : ℕ, f^[n] '' U :=
  Subset.antisymm (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans <| by
    rw [iterate_succ, image_comp]; exact image_mono h.image_closure_subset)
    (iInter_mono fun _ ↦ image_mono subset_closure)
theorem IsAttractingBlock.iInter_image_iterate_interior (h : IsAttractingBlock f D) :
    (⋂ n : ℕ, f^[n] '' interior D) = ⋂ n : ℕ, f^[n] '' D :=
  Subset.antisymm (iInter_mono fun _ ↦ image_mono interior_subset)
    (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans <| by
      rw [iterate_succ, image_comp]; exact image_mono h.image_subset_interior)
theorem IsAttractingBlock.iInter_image_iterate_subset_interior (h : IsAttractingBlock f D) :
    (⋂ n : ℕ, f^[n] '' D) ⊆ interior D :=
  (iInter_subset _ 1).trans (by rw [iterate_one]; exact h.image_subset_interior)

/-! ### The attractor of a compact forward-invariant set and attracting block -/

omit [TopologicalSpace X] in
/-- For a forward-invariant set `D`, `⋂ n, f^[n] '' D` is forward invariant under `f`. -/
theorem image_iInter_image_iterate_subset (hmap : MapsTo f D D) :
    f '' (⋂ n : ℕ, f^[n] '' D) ⊆ ⋂ n : ℕ, f^[n] '' D := by
  rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun n ↦ ?_
  cases n with
  | zero =>
    rw [iterate_zero, image_id]; have hx0 := mem_iInter.mp hx 0
    rw [iterate_zero, image_id] at hx0; exact hmap hx0
  | succ m => rw [iterate_succ', image_comp]; exact mem_image_of_mem f (mem_iInter.mp hx m)

omit [TopologicalSpace X] in
/-- Every subset `B ⊆ D` with `B ⊆ f '' B` is contained in `⋂ n, f^[n] '' D`. -/
theorem subset_iInter_image_iterate_of_subset_image {B : Set X} (hBD : B ⊆ D)
    (hB : B ⊆ f '' B) : B ⊆ ⋂ n : ℕ, f^[n] '' D :=
  subset_iInter fun n ↦ (by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ', image_comp]; exact hB.trans (image_mono ih) :
      B ⊆ f^[n] '' B).trans (image_mono hBD)

/-- For compact forward-invariant `D` in a Hausdorff space and `f` continuous on `D`,
`⋂ n, f^[n] '' D` is compact. -/
theorem isCompact_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) : IsCompact (⋂ n : ℕ, f^[n] '' D) :=
  hK.of_isClosed_subset
    (isClosed_iInter fun n ↦ (hK.image_of_continuousOn (hf.iterate hmap n)).isClosed)
    ((iInter_subset (fun n : ℕ ↦ f^[n] '' D) 0).trans (by rw [iterate_zero, image_id]))

/-- For nonempty compact forward-invariant `D` in a Hausdorff space and `f` continuous on `D`,
`⋂ n, f^[n] '' D` is nonempty. -/
theorem nonempty_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (hne : D.Nonempty) :
    (⋂ n : ℕ, f^[n] '' D).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ f^[n] '' D)
    (fun n ↦ by rw [iterate_succ, image_comp]; exact image_mono hmap.image_subset)
    (fun _ ↦ hne.image _) (by rw [iterate_zero, image_id]; exact hK)
    (fun n ↦ (hK.image_of_continuousOn (hf.iterate hmap n)).isClosed)

/-- For compact forward-invariant `D` in a Hausdorff space and `f` continuous on `D`,
`f` maps `⋂ n, f^[n] '' D` onto itself. -/
theorem image_iInter_image_iterate_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) :
    f '' (⋂ n : ℕ, f^[n] '' D) = ⋂ n : ℕ, f^[n] '' D := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hK
  have hanti : Antitone fun n : ℕ ↦ f^[n] '' D := by
    simpa only [image_iterate_eq] using monotone_image.antitone_iterate_of_map_le hmap.image_subset
  have hdom (n : ℕ) : D.domRestrict f '' ((Subtype.val : D → X) ⁻¹' (f^[n] '' D)) =
      f^[n + 1] '' D := by
    rw [image_domRestrict, inter_eq_left.mpr (hmap.iterate n).image_subset, ← image_comp,
      ← iterate_succ']
  have hcomm := hf.domRestrict.image_iInter_of_isClosed
    (fun n : ℕ ↦ (Subtype.val : D → X) ⁻¹' (f^[n] '' D))
    (fun n ↦ (hK.image_of_continuousOn (hf.iterate hmap n)).isClosed.preimage continuous_subtypeVal)
    (Antitone.directed_ge fun _ _ hmn ↦ preimage_mono (hanti hmn))
  rw [← preimage_iInter, image_domRestrict,
    inter_eq_left.mpr ((iInter_subset _ 0).trans (by rw [iterate_zero, image_id]))] at hcomm
  exact hcomm.trans (Subset.antisymm
    (subset_iInter fun n ↦ (iInter_subset _ n).trans (hdom n ▸ hanti (Nat.le_succ n)))
    (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans (hdom n).superset))

/-- For compact forward-invariant `D` in a Hausdorff space and `f` continuous on `D`, `f^[n] '' D`
eventually lies in every neighbourhood `O ∈ 𝓝ˢ (⋂ n, f^[n] '' D)`. -/
theorem eventually_image_iterate_subset_of_mapsTo [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) {O : Set X}
    (hO : O ∈ 𝓝ˢ (⋂ n : ℕ, f^[n] '' D)) : ∀ᶠ n in atTop, f^[n] '' D ⊆ O := by
  have hanti : Antitone fun n : ℕ ↦ f^[n] '' D := by
    simpa only [image_iterate_eq] using monotone_image.antitone_iterate_of_map_le hmap.image_subset
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hanti.directed_ge
    (fun k ↦ hK.image_of_continuousOn (hf.iterate hmap k)) hO
  exact eventually_atTop.mpr ⟨n, fun m hm ↦ (hanti hm).trans hn⟩

theorem IsAttractingBlock.isCompact_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) : IsCompact (⋂ n : ℕ, f^[n] '' D) :=
  isCompact_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf
theorem IsAttractingBlock.nonempty_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (hne : D.Nonempty) :
    (⋂ n : ℕ, f^[n] '' D).Nonempty :=
  nonempty_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf hne
theorem IsAttractingBlock.image_iInter_image_iterate [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) :
    f '' (⋂ n : ℕ, f^[n] '' D) = ⋂ n : ℕ, f^[n] '' D :=
  image_iInter_image_iterate_of_mapsTo hD.mapsTo hK hf
theorem IsAttractingBlock.eventually_image_iterate_subset [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : ContinuousOn f D) {O : Set X}
    (hO : O ∈ 𝓝ˢ (⋂ n : ℕ, f^[n] '' D)) : ∀ᶠ n in atTop, f^[n] '' D ⊆ O :=
  eventually_image_iterate_subset_of_mapsTo hD.mapsTo hK hf hO

/-! ### Characterization of compact attractors -/

private theorem isTrappingRegion_nested_iInter (hf : Continuous f) {G : ℕ → Set X} {m : ℕ}
    (hm : 0 < m) (hGopen : ∀ r < m, IsOpen (G r))
    (hGstep : ∀ r, r + 1 < m → closure (G r) ⊆ G (r + 1))
    (hGcl : closure (G (m - 1)) ⊆ interior K) (hmK : f^[m] '' K ⊆ G 0) :
    let U : Set X := ⋂ j : Fin m, f^[j.val] ⁻¹' G (m - 1 - j.val)
    IsTrappingRegion f U ∧ closure U ⊆ interior K := by
  intro U
  have hUcl : closure U ⊆ interior K := (closure_mono (iInter_subset _ ⟨0, hm⟩)).trans
    (by rw [iterate_zero, preimage_id, Nat.sub_zero]; exact hGcl)
  refine ⟨⟨isOpen_iInter_of_finite fun j ↦ (hGopen _ (by omega)).preimage (hf.iterate j.val),
    ?_⟩, hUcl⟩
  rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.mpr fun j ↦ ?_
  rw [mem_preimage, ← iterate_succ_apply, Nat.succ_eq_add_one]
  by_cases hlt : j.val + 1 < m
  · have hx' := closure_mono (iInter_subset _ ⟨j.val + 1, hlt⟩) hx
    have hfx := closure_mono (image_preimage_subset _ _)
      (image_closure_subset_closure_image (hf.iterate (j.val + 1)) ⟨x, hx', rfl⟩)
    rw [show m - 1 - j.val = (m - 1 - (j.val + 1)) + 1 by omega]; exact hGstep _ (by omega) hfx
  · rw [show j.val + 1 = m by omega, show m - 1 - j.val = 0 by omega]
    exact hmK (mem_image_of_mem _ (interior_subset (hUcl hx)))

/-- Every set `Λ` with `Λ ⊆ f '' Λ` and a compact neighbourhood `K` uniformly attracted to `Λ` is
`⋂ n, f^[n] '' U` for a trapping region `U` with compact closure inside `interior K`. In a
Hausdorff space, compactness and exact invariance `f '' Λ = Λ` follow automatically. -/
theorem exists_isTrappingRegion_iInter_eq [T2Space X] (hf : Continuous f)
    (hΛ : Λ ⊆ f '' Λ) (hK : IsCompact K) (hΛK : Λ ⊆ interior K)
    (hatt : ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O) :
    ∃ U : Set X, IsCompact (closure U) ∧ IsTrappingRegion f U ∧ closure U ⊆ interior K ∧
      Λ = ⋂ n : ℕ, f^[n] '' U := by
  have hΛsub (n : ℕ) : Λ ⊆ f^[n] '' K := (subset_iInter_image_iterate_of_subset_image
    (hΛK.trans interior_subset) hΛ).trans (iInter_subset _ n)
  have hsep : ∀ y ∉ Λ, ∃ N : ℕ, ∀ n ≥ N, y ∉ f^[n] '' K := fun y hyΛ ↦
    let ⟨N, hN⟩ := eventually_atTop.mp
      (hatt {y}ᶜ isClosed_singleton.isOpen_compl (subset_compl_singleton_iff.mpr hyΛ))
    ⟨N, fun n hn hmem ↦ hN n hn hmem rfl⟩
  have hΛinv : f '' Λ ⊆ Λ := fun y hy ↦ by_contra fun hyΛ ↦ let ⟨N, hN⟩ := hsep y hyΛ
    hN (N + 1) (Nat.le_succ N) (by rw [iterate_succ', image_comp]; exact image_mono (hΛsub N) hy)
  have hΛc : IsCompact Λ := hK.of_isClosed_subset (closure_subset_iff_isClosed.mp fun y hy ↦
    by_contra fun hyΛ ↦ let ⟨N, hN⟩ := hsep y hyΛ
      hN N le_rfl (closure_minimal (hΛsub N) (hK.image (hf.iterate N)).isClosed hy))
    (hΛK.trans interior_subset)
  have hstep : ∀ C : Set X, IsCompact C → C ⊆ interior K →
      ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ closure V ⊆ interior K := fun C hC hCK ↦ by
    obtain ⟨U₁, U₂, hU₁, hU₂, hCU₁, hBU₂, hU₁₂⟩ := SeparatedNhds.of_isCompact_isCompact hC
      (hK.diff isOpen_interior) (disjoint_left.mpr fun _ hxC hxB ↦ hxB.right (hCK hxC))
    exact ⟨U₁ ∩ interior K, hU₁.inter isOpen_interior, subset_inter hCU₁ hCK, fun x hx ↦
      by_contra fun hnot ↦ disjoint_left.mp (hU₁₂.closure_left hU₂)
        (closure_mono inter_subset_left hx)
        (hBU₂ ⟨closure_minimal (inter_subset_right.trans interior_subset) hK.isClosed hx, hnot⟩)⟩
  obtain ⟨W, hW, hΛW, hWK⟩ := hstep Λ hΛc hΛK
  choose next hopen hsub hcl using fun V (hVK : closure V ⊆ interior K) ↦
    hstep (closure V) (hK.of_isClosed_subset isClosed_closure (hVK.trans interior_subset)) hVK
  let seq : ℕ → {V : Set X // IsOpen V ∧ closure V ⊆ interior K} :=
    Nat.rec ⟨W, hW, hWK⟩ fun _ s ↦ ⟨next s.val s.property.right, hopen _ _, hcl _ _⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hatt W hW hΛW)
  obtain ⟨htrap, hUcl⟩ := isTrappingRegion_nested_iInter hf (Nat.succ_pos m0)
    (fun r _ ↦ (seq r).property.left) (fun r _ ↦ hsub (seq r).val (seq r).property.right)
    (seq m0).property.right (hm0 (m0 + 1) (Nat.le_succ m0))
  let U : Set X := ⋂ j : Fin (m0 + 1), f^[j.val] ⁻¹' (seq (m0 + 1 - 1 - j.val)).val
  have hGmono : Monotone fun r ↦ (seq r).val :=
    monotone_nat_of_le_succ fun r ↦ subset_closure.trans (hsub (seq r).val (seq r).property.right)
  have hΛU : Λ ⊆ U := subset_iInter fun j x hx ↦ hGmono (Nat.zero_le _)
    (hΛW ((mapsTo_iff_image_subset.mpr hΛinv).iterate _ hx))
  exact ⟨U, hK.of_isClosed_subset isClosed_closure (hUcl.trans interior_subset), htrap, hUcl,
    Subset.antisymm (subset_iInter_image_iterate_of_subset_image hΛU hΛ) fun y hy ↦
      by_contra fun hyΛ ↦ let ⟨N, hN⟩ := hsep y hyΛ
        hN N le_rfl (image_mono (subset_closure.trans (hUcl.trans interior_subset))
          (mem_iInter.mp hy N))⟩

/-- Every set `Λ` with `Λ ⊆ f '' Λ` and a compact neighbourhood `K` uniformly attracted to `Λ` is
`⋂ n, f^[n] '' D` for a compact attracting block `D ⊆ interior K`. -/
theorem exists_isAttractingBlock_iInter_eq [T2Space X] (hf : Continuous f)
    (hΛ : Λ ⊆ f '' Λ) (hK : IsCompact K) (hΛK : Λ ⊆ interior K)
    (hatt : ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O) :
    ∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ D ⊆ interior K ∧
      Λ = ⋂ n : ℕ, f^[n] '' D := by
  obtain ⟨U, hKc, hU, hUcl, hΛU⟩ := exists_isTrappingRegion_iInter_eq hf hΛ hK hΛK hatt
  exact ⟨closure U, hKc, hU.isAttractingBlock_closure, hUcl,
    hΛU.trans hU.iInter_image_iterate_closure.symm⟩

/-- **Characterization of compact attractors by compact attracting blocks.** A set `Λ` is
`⋂ n, f^[n] '' D` for some compact attracting block `D` iff `Λ` is compact, satisfies `f '' Λ = Λ`,
and has a compact neighbourhood uniformly attracted to `Λ`. -/
theorem exists_isAttractingBlock_iff_isCompact_attractor [T2Space X] (hf : Continuous f) :
    (∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ Λ = ⋂ n : ℕ, f^[n] '' D) ↔
      IsCompact Λ ∧ f '' Λ = Λ ∧
        ∃ K : Set X, IsCompact K ∧ Λ ⊆ interior K ∧
          ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] '' K ⊆ O :=
  ⟨fun ⟨D, hK, hD, hEq⟩ ↦ hEq ▸ ⟨hD.isCompact_iInter_image_iterate hK hf.continuousOn,
    hD.image_iInter_image_iterate hK hf.continuousOn, D, hK,
    hD.iInter_image_iterate_subset_interior,
    fun _ hO hsub ↦ hD.eventually_image_iterate_subset hK hf.continuousOn (hO.mem_nhdsSet.2 hsub)⟩,
   fun ⟨_, hΛinv, _, hK, hΛK, hatt⟩ ↦
    let ⟨D, hDc, hD, _, hEq⟩ := exists_isAttractingBlock_iInter_eq hf hΛinv.superset hK hΛK hatt
    ⟨D, hDc, hD, hEq⟩⟩

/-- A set `Λ` arises as `⋂ n, f^[n] '' U` from a trapping region `U` with compact closure iff it
arises as `⋂ n, f^[n] '' D` from a compact attracting block `D`. -/
theorem exists_isTrappingRegion_iff_exists_isAttractingBlock :
    (∃ U : Set X, IsCompact (closure U) ∧ IsTrappingRegion f U ∧ Λ = ⋂ n : ℕ, f^[n] '' U) ↔
      ∃ D : Set X, IsCompact D ∧ IsAttractingBlock f D ∧ Λ = ⋂ n : ℕ, f^[n] '' D :=
  ⟨fun ⟨U, hK, hU, hEq⟩ ↦
    ⟨closure U, hK, hU.isAttractingBlock_closure, hEq.trans hU.iInter_image_iterate_closure.symm⟩,
   fun ⟨D, hK, hD, hEq⟩ ↦ ⟨interior D,
    hK.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hD.isClosed),
    hD.isTrappingRegion_interior, hEq.trans hD.iInter_image_iterate_interior.symm⟩⟩

/-! ### Basin of attraction and openness -/

/-- The **basin of attraction** of `Λ` under `f`: points whose forward iterates tend to `𝓝ˢ Λ`. -/
def attractingBasin (f : X → X) (Λ : Set X) : Set X :=
  {x | Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝ˢ Λ)}

/-- Membership characterization for `attractingBasin`. -/
@[simp] theorem mem_attractingBasin_iff {x : X} :
    x ∈ attractingBasin f Λ ↔ Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝ˢ Λ) := Iff.rfl

theorem mem_attractingBasin_iff_forall_isOpen {x : X} :
    x ∈ attractingBasin f Λ ↔ ∀ O : Set X, IsOpen O → Λ ⊆ O → ∀ᶠ n in atTop, f^[n] x ∈ O := by
  rw [mem_attractingBasin_iff, (hasBasis_nhdsSet Λ).tendsto_right_iff]; simp only [and_imp]

/-- The basin of attraction is completely invariant under `f` (equal to its own preimage). -/
@[simp] theorem preimage_attractingBasin (f : X → X) (Λ : Set X) :
    f ⁻¹' attractingBasin f Λ = attractingBasin f Λ := by
  ext x
  simp only [mem_preimage, mem_attractingBasin_iff, ← iterate_succ_apply, Nat.succ_eq_add_one]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ f^[n] x) 1

theorem IsAttractingBlock.iUnion_preimage_interior_eq (hD : IsAttractingBlock f D) :
    (⋃ n : ℕ, f^[n] ⁻¹' interior D) = ⋃ n : ℕ, f^[n] ⁻¹' D :=
  Subset.antisymm (iUnion_mono fun _ ↦ preimage_mono interior_subset)
    (iUnion_subset fun n x hx ↦ mem_iUnion.mpr ⟨n + 1, by
      rw [mem_preimage, iterate_succ_apply']
      exact hD.image_subset_interior (mem_image_of_mem f hx)⟩)

theorem IsAttractingBlock.isOpen_iUnion_preimage (hD : IsAttractingBlock f D) (hf : Continuous f) :
    IsOpen (⋃ n : ℕ, f^[n] ⁻¹' D) :=
  hD.iUnion_preimage_interior_eq ▸ isOpen_iUnion fun n ↦ isOpen_interior.preimage (hf.iterate n)

/-- For compact forward-invariant `D` in a Hausdorff space with `f` continuous on `D` and
`⋂ n, f^[n] '' D ⊆ interior D`, the basin of attraction of `⋂ n, f^[n] '' D` is
`⋃ n, f^[n] ⁻¹' D`. -/
theorem attractingBasin_iInter_image_iterate_eq_iUnion_preimage [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : ContinuousOn f D) (hsub : (⋂ n : ℕ, f^[n] '' D) ⊆ interior D) :
    attractingBasin f (⋂ n : ℕ, f^[n] '' D) = ⋃ n : ℕ, f^[n] ⁻¹' D := by
  ext x; rw [mem_attractingBasin_iff, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ tendsto_def.mpr fun O hO ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hx.eventually (isOpen_interior.mem_nhdsSet.2 hsub)).exists
    exact ⟨n, mem_preimage.mpr (interior_subset hn)⟩
  · obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (eventually_image_iterate_subset_of_mapsTo hmap hK hf hO)
    refine eventually_atTop.mpr ⟨N + m, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_left m N) hn)
    dsimp only; rw [add_comm m k, iterate_add_apply]; exact hN k (by omega) (mem_image_of_mem _ hm)

/-- For continuous `f` on a Hausdorff space and compact forward-invariant `D` with
`⋂ n, f^[n] '' D ⊆ interior D`, the basin of attraction of `⋂ n, f^[n] '' D` is open. -/
theorem isOpen_attractingBasin_iInter_image_iterate [T2Space X] (hmap : MapsTo f D D)
    (hK : IsCompact D) (hf : Continuous f) (hsub : (⋂ n : ℕ, f^[n] '' D) ⊆ interior D) :
    IsOpen (attractingBasin f (⋂ n : ℕ, f^[n] '' D)) := by
  rw [attractingBasin_iInter_image_iterate_eq_iUnion_preimage hmap hK hf.continuousOn hsub]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_image_iterate_subset_of_mapsTo hmap hK
    hf.continuousOn (isOpen_interior.mem_nhdsSet.2 hsub))
  have heq : (⋃ n : ℕ, f^[n] ⁻¹' D) = ⋃ n : ℕ, f^[n] ⁻¹' interior D :=
    Subset.antisymm (iUnion_subset fun n x hx ↦ mem_iUnion.mpr ⟨N + n, by
      rw [mem_preimage, iterate_add_apply]; exact hN N le_rfl (mem_image_of_mem _ hx)⟩)
      (iUnion_mono fun _ ↦ preimage_mono interior_subset)
  exact heq ▸ isOpen_iUnion fun n ↦ isOpen_interior.preimage (hf.iterate n)

/-- The basin of attraction of `⋂ n, f^[n] '' D` for a compact attracting block is
`⋃ n, f^[n] ⁻¹' D`. -/
theorem IsAttractingBlock.attractingBasin_eq_iUnion_preimage [T2Space X]
    (hD : IsAttractingBlock f D) (hK : IsCompact D) (hf : ContinuousOn f D) :
    attractingBasin f (⋂ n : ℕ, f^[n] '' D) = ⋃ n : ℕ, f^[n] ⁻¹' D :=
  attractingBasin_iInter_image_iterate_eq_iUnion_preimage hD.mapsTo hK hf
    hD.iInter_image_iterate_subset_interior
/-- The basin of attraction of the attractor of a compact attracting block is open. -/
theorem IsAttractingBlock.isOpen_attractingBasin [T2Space X] (hD : IsAttractingBlock f D)
    (hK : IsCompact D) (hf : Continuous f) : IsOpen (attractingBasin f (⋂ n : ℕ, f^[n] '' D)) :=
  isOpen_attractingBasin_iInter_image_iterate hD.mapsTo hK hf
    hD.iInter_image_iterate_subset_interior
theorem IsTrappingRegion.attractingBasin_eq_iUnion_preimage [T2Space X]
    (hU : IsTrappingRegion f U) (hK : IsCompact (closure U)) (hf : ContinuousOn f (closure U)) :
    attractingBasin f (⋂ n : ℕ, f^[n] '' U) = ⋃ n : ℕ, f^[n] ⁻¹' U := by
  rw [← hU.iInter_image_iterate_closure,
    hU.isAttractingBlock_closure.attractingBasin_eq_iUnion_preimage hK hf]
  refine Subset.antisymm (iUnion_subset fun n x hx ↦ mem_iUnion.mpr ⟨n + 1, ?_⟩)
    (iUnion_mono fun _ ↦ preimage_mono subset_closure)
  rw [mem_preimage, iterate_succ_apply']; exact hU.image_closure_subset (mem_image_of_mem f hx)
theorem IsTrappingRegion.isOpen_attractingBasin [T2Space X] (hU : IsTrappingRegion f U)
    (hK : IsCompact (closure U)) (hf : Continuous f) :
    IsOpen (attractingBasin f (⋂ n : ℕ, f^[n] '' U)) :=
  hU.attractingBasin_eq_iUnion_preimage hK hf.continuousOn ▸
    isOpen_iUnion fun n ↦ hU.isOpen.preimage (hf.iterate n)

end TauCeti

/-! ### Homeomorphisms and topological conjugacy -/

namespace Homeomorph
open TauCeti
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
  {U W D R : Set X}

/-- For a homeomorphism `h`, repelling regions of `h` are trapping regions of `h.symm`. -/
@[simp] theorem isRepellingRegion_iff (h : X ≃ₜ X) :
    IsRepellingRegion h W ↔ IsTrappingRegion h.symm W := by
  simp only [TauCeti.isRepellingRegion_iff, isTrappingRegion_iff, Homeomorph.image_symm]
/-- For a homeomorphism `h`, repelling blocks of `h` are attracting blocks of `h.symm`. -/
@[simp] theorem isRepellingBlock_iff (h : X ≃ₜ X) :
    IsRepellingBlock h R ↔ IsAttractingBlock h.symm R := by
  simp only [TauCeti.isRepellingBlock_iff, isAttractingBlock_iff, Homeomorph.image_symm]
/-- A topological conjugacy preserves trapping regions. -/
theorem isTrappingRegion_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsTrappingRegion g (e '' U) ↔ IsTrappingRegion f U := by
  simp only [isTrappingRegion_iff, e.isOpen_image, ← e.image_closure, (hfg.set_image _).symm,
    Set.image_subset_image_iff e.injective]
/-- A topological conjugacy preserves attracting blocks. -/
theorem isAttractingBlock_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsAttractingBlock g (e '' D) ↔ IsAttractingBlock f D := by
  simp only [isAttractingBlock_iff, e.isClosed_image, ← e.image_interior, (hfg.set_image _).symm,
    Set.image_subset_image_iff e.injective]
theorem isRepellingRegion_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsRepellingRegion g (e '' W) ↔ IsRepellingRegion f W := by
  rw [← isAttractingBlock_compl_iff, ← e.image_compl,
    e.isAttractingBlock_image_iff_of_semiconj hfg, isAttractingBlock_compl_iff]
theorem isRepellingBlock_image_iff_of_semiconj (e : X ≃ₜ Y) (hfg : Semiconj e f g) :
    IsRepellingBlock g (e '' R) ↔ IsRepellingBlock f R := by
  rw [← isTrappingRegion_compl_iff, ← e.image_compl,
    e.isTrappingRegion_image_iff_of_semiconj hfg, isTrappingRegion_compl_iff]
end Homeomorph

/-! ### Continuous-time flows and semiflows -/

namespace Flow
open TauCeti
variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

section AddZero
variable [AddZero τ] (φ : Flow τ X) {D A N : Set X}

/-- For a compact set `D` in a Hausdorff space, `⋂ t, φ t '' D` is compact. -/
theorem isCompact_iInter_image [T2Space X] (hK : IsCompact D) : IsCompact (⋂ t : τ, φ t '' D) :=
  hK.of_isClosed_subset (isClosed_iInter fun t ↦ (hK.image (φ.continuous_toFun t)).isClosed)
    ((iInter_subset (fun t : τ ↦ φ t '' D) 0).trans (by rw [φ.map_zero, image_id]))

/-- For a compact set `D` in a Hausdorff space and a directed time preorder, any neighbourhood
`O ∈ 𝓝ˢ (⋂ s, φ s '' D)` already contains `⋂ s ≤ T, φ s '' D` for some finite horizon `T`. -/
theorem exists_iInter_le_image_subset [Preorder τ] [IsDirectedOrder τ] [T2Space X]
    (hK : IsCompact D) {O : Set X} (hO : O ∈ 𝓝ˢ (⋂ s : τ, φ s '' D)) :
    ∃ T : τ, (⋂ s ≤ T, φ s '' D) ⊆ O := by
  obtain ⟨U, hU, hΛU, hUO⟩ := mem_nhdsSet_iff_exists.mp hO
  obtain ⟨F, hF⟩ := (hK.diff hU).elim_finite_subfamily_closed (fun s ↦ φ s '' D)
    (fun s ↦ (hK.image (φ.continuous_toFun s)).isClosed)
    (disjoint_left.mpr fun _ hz hΛz ↦ hz.right (hΛU hΛz))
  have : Nonempty τ := ⟨0⟩
  obtain ⟨T₁, hT₁⟩ := F.exists_le
  obtain ⟨T, h0T, hT₁T⟩ := exists_ge_ge (0 : τ) T₁
  refine ⟨T, fun z hz ↦ hUO (by_contra fun hzU ↦ ?_)⟩
  have hzD : z ∈ D := by
    have h0 := mem_iInter₂.mp hz 0 h0T; rwa [φ.map_zero, image_id] at h0
  exact disjoint_left.mp hF ⟨hzD, hzU⟩
    (mem_iInter₂.mpr fun s hs ↦ mem_iInter₂.mp hz s ((hT₁ s hs).trans hT₁T))

/-- If `N` is closed in an invariant set `A`, `V` is open with `V ∩ A ⊆ N`, and
`φ t '' (N ∩ A) ⊆ V`, then `N` (in `A`) is an attracting block of `φ.restrict hA t`. -/
theorem isAttractingBlock_restrict (hA : IsInvariant φ A) (t : τ)
    (hN : IsClosed ((Subtype.val : A → X) ⁻¹' N)) {V : Set X} (hV : IsOpen V) (hVN : V ∩ A ⊆ N)
    (htrap : φ t '' (N ∩ A) ⊆ V) :
    IsAttractingBlock (φ.restrict hA t) ((Subtype.val : A → X) ⁻¹' N) := by
  refine ⟨hN, Subset.trans ?_
    (interior_maximal (fun a ha ↦ hVN ⟨ha, a.property⟩) (hV.preimage continuous_subtypeVal))⟩
  rintro _ ⟨a, ha, rfl⟩; exact htrap ⟨a.val, ⟨ha, a.property⟩, rfl⟩

theorem isTrappingRegion_interior_restrict (hA : IsInvariant φ A) (t : τ)
    (hN : IsClosed ((Subtype.val : A → X) ⁻¹' N)) {V : Set X} (hV : IsOpen V) (hVN : V ∩ A ⊆ N)
    (htrap : φ t '' (N ∩ A) ⊆ V) :
    IsTrappingRegion (φ.restrict hA t) (interior ((Subtype.val : A → X) ⁻¹' N)) :=
  (φ.isAttractingBlock_restrict hA t hN hV hVN htrap).isTrappingRegion_interior
end AddZero

section Monoid
variable [AddMonoid τ] (φ : Flow τ X) {U D W R : Set X}

theorem isTrappingRegion_nsmul {t : τ} (h : IsTrappingRegion (φ t) U) {k : ℕ} (hk : 0 < k) :
    IsTrappingRegion (φ (k • t)) U := by rw [φ.map_nsmul]; exact h.iterate hk
theorem isAttractingBlock_nsmul {t : τ} (h : IsAttractingBlock (φ t) D) {k : ℕ} (hk : 0 < k) :
    IsAttractingBlock (φ (k • t)) D := by rw [φ.map_nsmul]; exact h.iterate hk
theorem isRepellingRegion_nsmul {t : τ} (h : IsRepellingRegion (φ t) W) {k : ℕ} (hk : 0 < k) :
    IsRepellingRegion (φ (k • t)) W := by rw [φ.map_nsmul]; exact h.iterate hk
theorem isRepellingBlock_nsmul {t : τ} (h : IsRepellingBlock (φ t) R) {k : ℕ} (hk : 0 < k) :
    IsRepellingBlock (φ (k • t)) R := by rw [φ.map_nsmul]; exact h.iterate hk

/-- For an invariant set `D` of an Archimedean monoid flow with `ExistsAddOfLE` and `t₀ > 0`,
`⋂ t, φ t '' D = ⋂ n : ℕ, (φ t₀)^[n] '' D`. -/
theorem iInter_image_eq_iInter_iterate {σ : Type*} [TopologicalSpace σ] [AddCommMonoid σ]
    [PartialOrder σ] [Archimedean σ] [ExistsAddOfLE σ] (ψ : Flow σ X) (hinv : IsInvariant ψ D)
    {t₀ : σ} (ht₀ : 0 < t₀) : (⋂ t : σ, ψ t '' D) = ⋂ n : ℕ, (ψ t₀)^[n] '' D := by
  refine Subset.antisymm (subset_iInter fun n ↦ ?_) (subset_iInter fun t ↦ ?_)
  · rw [← ψ.map_nsmul]; exact iInter_subset _ (n • t₀)
  · obtain ⟨n, hn⟩ := Archimedean.arch t ht₀
    obtain ⟨r, hr⟩ := exists_add_of_le hn
    refine (iInter_subset _ n).trans ?_; rintro _ ⟨x, hx, rfl⟩
    rw [← ψ.map_nsmul, hr, ψ.map_add]; exact mem_image_of_mem _ (hinv r hx)

/-- For a compact invariant set `D` of a flow by a preordered monoid with `ExistsAddOfLE` on a
Hausdorff space, `φ t '' D` eventually lies in every neighbourhood `O ∈ 𝓝ˢ (⋂ s, φ s '' D)`. -/
theorem eventually_image_subset [Preorder τ] [ExistsAddOfLE τ] [T2Space X] (hK : IsCompact D)
    (hinv : IsInvariant φ D) {O : Set X} (hO : O ∈ 𝓝ˢ (⋂ s : τ, φ s '' D)) :
    ∀ᶠ t : τ in atTop, φ t '' D ⊆ O := by
  have hanti : Antitone fun s : τ ↦ φ s '' D := fun s t hst ↦ by
    obtain ⟨r, rfl⟩ := exists_add_of_le hst
    rintro _ ⟨x, hx, rfl⟩; rw [φ.map_add]; exact mem_image_of_mem _ (hinv r hx)
  by_cases hdir : ∀ a b : τ, ∃ c, a ≤ c ∧ b ≤ c
  · have : IsDirectedOrder τ := ⟨hdir⟩
    obtain ⟨T, hT⟩ := exists_subset_nhds_of_isCompact hanti.directed_ge
      (fun s ↦ hK.image (φ.continuous_toFun s)) hO
    exact eventually_atTop.mpr ⟨T, fun t ht ↦ (hanti ht).trans hT⟩
  · push Not at hdir; obtain ⟨a, b, hab⟩ := hdir
    have hbot : (atTop : Filter τ) = ⊥ := Filter.empty_mem_iff_bot.mp <|
      (eq_empty_iff_forall_notMem.mpr fun c (hc : c ∈ Ici a ∩ Ici b) ↦ hab c hc.left hc.right) ▸
        inter_mem (mem_atTop a) (mem_atTop b)
    simp [hbot]

theorem biInter_image_nonneg_eq_iInter_restrictNonneg [Preorder τ] [AddLeftMono τ] (D : Set X) :
    (⋂ (t : τ) (_ : 0 ≤ t), φ t '' D) = ⋂ t : AddSubmonoid.nonneg τ, φ.restrictNonneg t '' D := by
  ext x; simp only [mem_iInter, Subtype.forall, Flow.restrictNonneg,
    Flow.restrictAddSubmonoid_apply]
  exact ⟨fun h t ht ↦ h t ht, fun h t ht ↦ h t ht⟩

/-- For a compact set `D` in a Hausdorff space, `⋂ t ≥ 0, φ t '' D` is compact. -/
theorem isCompact_biInter_image_nonneg [Preorder τ] [AddLeftMono τ] [T2Space X]
    (hK : IsCompact D) : IsCompact (⋂ (t : τ) (_ : 0 ≤ t), φ t '' D) :=
  φ.biInter_image_nonneg_eq_iInter_restrictNonneg D ▸ φ.restrictNonneg.isCompact_iInter_image hK
end Monoid

section Group
variable [AddGroup τ] (φ : Flow τ X) {U D W R : Set X}

/-- For a group flow, repelling regions of `φ t` are trapping regions of `φ (-t)`. -/
theorem isRepellingRegion_iff_isTrappingRegion_neg (t : τ) :
    IsRepellingRegion (φ t) W ↔ IsTrappingRegion (φ (-t)) W :=
  (φ.toHomeomorph t).isRepellingRegion_iff
/-- For a group flow, repelling blocks of `φ t` are attracting blocks of `φ (-t)`. -/
theorem isRepellingBlock_iff_isAttractingBlock_neg (t : τ) :
    IsRepellingBlock (φ t) R ↔ IsAttractingBlock (φ (-t)) R :=
  (φ.toHomeomorph t).isRepellingBlock_iff

/-- Every time map `φ t` of a flow by a directed preordered additive group carries the
nonnegative-time intersection `⋂ s ≥ 0, φ s '' D` of a forward-invariant set `D` onto itself. -/
theorem image_biInter_image_nonneg [Preorder τ] [AddLeftMono τ] [IsDirectedOrder τ]
    (hinv : IsForwardInvariant φ D) (t : τ) :
    φ t '' (⋂ (s : τ) (_ : 0 ≤ s), φ s '' D) = ⋂ (s : τ) (_ : 0 ≤ s), φ s '' D := by
  have hanti : Antitone fun s : τ ↦ φ s '' D := fun a b hab ↦ by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ (-a + b) x, hinv (by simpa only [neg_add_cancel] using add_le_add_right hab (-a)) hx,
      by rw [← φ.map_add, add_neg_cancel_left]⟩
  have hpush : φ t '' (⋂ (s : τ) (_ : 0 ≤ s), φ s '' D) =
      ⋂ (s : τ) (_ : 0 ≤ s), φ (t + s) '' D := by
    simp only [← φ.coe_toHomeomorph t, image_iInter (φ.toHomeomorph t).bijective, ← image_comp]
    exact iInter₂_congr fun s _ ↦ image_congr fun x _ ↦ (φ.map_add t s x).symm
  rw [hpush]
  refine Subset.antisymm (subset_iInter₂ fun r _ ↦ ?_) (subset_iInter₂ fun s _ ↦ ?_)
  · obtain ⟨s, hs, htr⟩ := exists_ge_ge (0 : τ) (-t + r)
    exact (iInter₂_subset s hs).trans
      (hanti (by simpa only [add_neg_cancel_left] using add_le_add_right htr t))
  · obtain ⟨r, hr, hts⟩ := exists_ge_ge (0 : τ) (t + s)
    exact (iInter₂_subset r hr).trans (hanti hts)

/-- For a compact forward-invariant set `D` of a flow by a preordered additive group on a Hausdorff
space, `φ t '' D` eventually lies in every neighbourhood `O ∈ 𝓝ˢ (⋂ s ≥ 0, φ s '' D)`. -/
theorem eventually_image_atTop_subset [Preorder τ] [AddLeftMono τ] [T2Space X] (hK : IsCompact D)
    (hinv : IsForwardInvariant φ D) {O : Set X}
    (hO : O ∈ 𝓝ˢ (⋂ (s : τ) (_ : 0 ≤ s), φ s '' D)) : ∀ᶠ t : τ in atTop, φ t '' D ⊆ O := by
  have h := φ.restrictNonneg.eventually_image_subset hK (fun s ↦ hinv s.property)
    (φ.biInter_image_nonneg_eq_iInter_restrictNonneg D ▸ hO)
  by_cases hdir : ∀ a b : AddSubmonoid.nonneg τ, ∃ c, a ≤ c ∧ b ≤ c
  · have : IsDirectedOrder (AddSubmonoid.nonneg τ) := ⟨hdir⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp h
    exact (eventually_ge_atTop (T : τ)).mono fun t ht ↦ hT ⟨t, le_trans T.property ht⟩ ht
  · push Not at hdir; obtain ⟨a, b, hab⟩ := hdir
    have hbot : (atTop : Filter τ) = ⊥ := Filter.empty_mem_iff_bot.mp <|
      (eq_empty_iff_forall_notMem.mpr fun c (hc : c ∈ Ici (a : τ) ∩ Ici (b : τ)) ↦
        hab ⟨c, le_trans a.property hc.left⟩ hc.left hc.right) ▸
        inter_mem (mem_atTop (a : τ)) (mem_atTop (b : τ))
    simp [hbot]
end Group

section Reverse
variable [AddCommGroup τ] [ContinuousNeg τ] (φ : Flow τ X) {U D W R : Set X}

theorem isTrappingRegion_reverse_iff (t : τ) :
    IsTrappingRegion (φ.reverse t) U ↔ IsRepellingRegion (φ t) U :=
  (φ.isRepellingRegion_iff_isTrappingRegion_neg t).symm
theorem isAttractingBlock_reverse_iff (t : τ) :
    IsAttractingBlock (φ.reverse t) D ↔ IsRepellingBlock (φ t) D :=
  (φ.isRepellingBlock_iff_isAttractingBlock_neg t).symm
theorem isRepellingRegion_reverse_iff (t : τ) :
    IsRepellingRegion (φ.reverse t) W ↔ IsTrappingRegion (φ t) W := by
  rw [← isAttractingBlock_compl_iff, φ.isAttractingBlock_reverse_iff, isRepellingBlock_compl_iff]
theorem isRepellingBlock_reverse_iff (t : τ) :
    IsRepellingBlock (φ.reverse t) R ↔ IsAttractingBlock (φ t) R := by
  rw [← isTrappingRegion_compl_iff, φ.isTrappingRegion_reverse_iff, isRepellingRegion_compl_iff]
end Reverse

section Semiflow
variable (φ : Flow (AddSubmonoid.nonneg ℝ) X) {D Λ : Set X}

/-- Every time map `φ t` of a semiflow on a Hausdorff space carries `⋂ s, φ s '' D` onto itself
for compact forward-invariant `D`. -/
theorem image_iInter_image_nonneg [T2Space X] (hK : IsCompact D) (hinv : IsInvariant φ D)
    (t : AddSubmonoid.nonneg ℝ) :
    φ t '' (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) = ⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D := by
  have h0 : (0 : AddSubmonoid.nonneg ℝ) ≤ t := Subtype.coe_le_coe.mp
    ((AddSubmonoid.coe_zero (AddSubmonoid.nonneg ℝ)).symm ▸ AddSubmonoid.mem_nonneg.mp t.property)
  rcases eq_or_lt_of_le h0 with ht | ht
  · rw [← ht, φ.map_zero, image_id]
  · rw [φ.iInter_image_eq_iInter_iterate hinv ht]
    exact image_iInter_image_iterate_of_mapsTo (hinv t) hK (φ.continuous_toFun t).continuousOn

/-- If `D` is closed and `(⋂ s ≤ T₀, φ s '' D) ⊆ interior D`, then any semiflow trajectory that
stays in `interior D` throughout `[T₁, T₁ + T₀]` remains in `interior D` for all `t ≥ T₁`. -/
theorem forall_mem_interior_of_Icc_mem_interior (hD : IsClosed D)
    {T₀ T₁ : AddSubmonoid.nonneg ℝ} (hT₀ : (⋂ s ≤ T₀, φ s '' D) ⊆ interior D) {y : X}
    (hIcc : ∀ t ∈ Icc T₁ (T₁ + T₀), φ t y ∈ interior D) {t : AddSubmonoid.nonneg ℝ}
    (ht : T₁ ≤ t) : φ t y ∈ interior D := by
  by_contra hnot
  let clamp : ℝ → AddSubmonoid.nonneg ℝ := fun r ↦ ⟨max r 0, le_max_right r 0⟩
  have hclamp : Continuous clamp := Continuous.subtype_mk (continuous_id.max continuous_const) _
  let S : Set ℝ := {r : ℝ | (T₁ : ℝ) ≤ r ∧ φ (clamp r) y ∉ interior D}
  have hScl : IsClosed S := isClosed_Ici.inter
    (isOpen_interior.isClosed_compl.preimage (φ.continuous hclamp continuous_const))
  have hSbdd : BddBelow S := ⟨(T₁ : ℝ), fun _ (h' : _ ∈ S) ↦ h'.left⟩
  have hrS : sInf S ∈ S := hScl.csInf_mem ⟨(t : ℝ), Subtype.coe_le_coe.mpr ht,
    by rwa [show clamp (t : ℝ) = t from Subtype.ext (max_eq_left t.property)]⟩ hSbdd
  have hgt : (T₁ : ℝ) + (T₀ : ℝ) < sInf S := lt_of_not_ge fun hle ↦ hrS.right <|
    hIcc (clamp (sInf S)) ⟨Subtype.coe_le_coe.mp (le_trans hrS.left (le_max_left _ _)),
      Subtype.coe_le_coe.mp ((AddSubmonoid.coe_add (AddSubmonoid.nonneg ℝ) T₁ T₀).symm ▸
        max_le hle (add_nonneg T₁.property T₀.property))⟩
  refine hrS.right (hT₀ (mem_iInter₂.mpr fun s hs ↦ ?_))
  have hsle : (s : ℝ) ≤ (T₀ : ℝ) := Subtype.coe_le_coe.mpr hs
  rcases eq_or_lt_of_le (AddSubmonoid.mem_nonneg.mp s.property) with hs0 | hspos
  · rw [show s = 0 from Subtype.ext hs0.symm, φ.map_zero, image_id]
    refine hD.mem_of_tendsto ((φ.continuous hclamp continuous_const).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (sInf S))))
      (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
        ⟨sInf S - (T₁ : ℝ), by linarith [T₀.property], fun r hr hlt ↦ interior_subset <|
          by_contra fun h ↦ not_lt.mpr (csInf_le hSbdd
            ⟨by have := abs_lt.mp (Real.dist_eq r (sInf S) ▸ hr); linarith, h⟩) hlt⟩))
  · have hsub_ge : (T₁ : ℝ) ≤ sInf S - (s : ℝ) := by linarith
    refine ⟨_, interior_subset (by_contra fun h ↦
      not_lt.mpr (csInf_le hSbdd ⟨hsub_ge, h⟩) (by linarith)), ?_⟩
    rw [← φ.map_add]; congr 1; ext
    simp only [clamp, AddSubmonoid.coe_add, max_eq_left (le_trans T₁.property hsub_ge),
      max_eq_left (le_trans T₁.property hrS.left)]; ring

/-- For any forward-invariant set `Λ` of a semiflow and `t₀ > 0`, the continuous-time basin of
attraction of `Λ` coincides with the discrete-time basin `attractingBasin (φ t₀) Λ`. -/
theorem setOf_tendsto_nonneg_nhdsSet_eq_attractingBasin (hinv : IsInvariant φ Λ)
    {t₀ : AddSubmonoid.nonneg ℝ} (ht₀ : 0 < t₀) :
    {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ t x) atTop (𝓝ˢ Λ)} =
      attractingBasin (φ t₀) Λ := by
  ext x
  rw [mem_ofPred_eq, (hasBasis_nhdsSet Λ).tendsto_right_iff, mem_attractingBasin_iff_forall_isOpen]
  refine ⟨fun hx O hO hΛO ↦ ?_, fun hx O ⟨hO, hΛO⟩ ↦ ?_⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.mp (hx O ⟨hO, hΛO⟩)
    obtain ⟨N, hN⟩ := Archimedean.arch T ht₀
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩; rw [← φ.map_nsmul]
    exact hT (n • t₀) (hN.trans (nsmul_le_nsmul_left (Subtype.coe_le_coe.mp
      ((AddSubmonoid.coe_zero (AddSubmonoid.nonneg ℝ)).symm ▸
        AddSubmonoid.mem_nonneg.mp t₀.property)) hn))
  · have hIcc : IsCompact (Icc (0 : AddSubmonoid.nonneg ℝ) t₀) := preimage_subtypeVal_Icc 0 t₀ ▸
      (AddSubmonoid.isClosedEmbedding_coe_nonneg ℝ).isCompact_preimage isCompact_Icc
    let S : Set X := {y | ∀ s ∈ Icc (0 : AddSubmonoid.nonneg ℝ) t₀, φ s y ∈ O}
    have hSopen : IsOpen S := isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
      obtain ⟨_, V, _, hV, hsubI, hyV, hprod⟩ := generalized_tube_lemma hIcc isCompact_singleton
        (hO.preimage φ.cont') (by rintro ⟨s, z⟩ ⟨hs, rfl⟩; exact hy s hs)
      exact ⟨V, fun z hz s hs ↦ hprod (mk_mem_prod (hsubI hs) hz), hV, hyV rfl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx S hSopen fun y hy s _ ↦ hΛO (hinv s hy))
    refine eventually_atTop.mpr ⟨N • t₀, fun t ht ↦ ?_⟩
    have ht₀pos : (0 : ℝ) < (t₀ : ℝ) :=
      AddSubmonoid.coe_zero (AddSubmonoid.nonneg ℝ) ▸ Subtype.coe_lt_coe.mpr ht₀
    let n : ℕ := ⌊(t : ℝ) / (t₀ : ℝ)⌋₊
    have hle : (n : ℝ) * (t₀ : ℝ) ≤ (t : ℝ) :=
      (le_div_iff₀ ht₀pos).mp (Nat.floor_le (div_nonneg t.property ht₀pos.le))
    let s : AddSubmonoid.nonneg ℝ := ⟨(t : ℝ) - (n : ℝ) * (t₀ : ℝ), sub_nonneg.mpr hle⟩
    have hs : s ∈ Icc (0 : AddSubmonoid.nonneg ℝ) t₀ := ⟨Subtype.coe_le_coe.mp
      ((AddSubmonoid.coe_zero (AddSubmonoid.nonneg ℝ)).symm ▸
        AddSubmonoid.mem_nonneg.mp s.property),
      Subtype.coe_le_coe.mp <| by
        have := (div_lt_iff₀ ht₀pos).mp (Nat.lt_floor_add_one ((t : ℝ) / (t₀ : ℝ)))
        dsimp [s]; linarith⟩
    have hnN : N ≤ n := Nat.le_floor ((le_div_iff₀ ht₀pos).mpr <| by
      simpa only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using Subtype.coe_le_coe.mpr ht)
    rw [show t = s + n • t₀ by ext; simp [s, nsmul_eq_mul], φ.map_add, φ.map_nsmul]
    exact hN n hnN s hs

/-- For a compact set `D` in a Hausdorff space whose limit intersection `⋂ s, φ s '' D` lies in
`interior D`, the continuous-time basin of attraction of `⋂ s, φ s '' D` is open. -/
theorem isOpen_setOf_tendsto_nonneg_nhdsSet_iInter [T2Space X] (hK : IsCompact D)
    (hsub : (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D) ⊆ interior D) :
    IsOpen {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ t x) atTop
      (𝓝ˢ (⋂ s : AddSubmonoid.nonneg ℝ, φ s '' D))} := by
  obtain ⟨T₀, hT₀⟩ := φ.exists_iInter_le_image_subset hK (isOpen_interior.mem_nhdsSet.2 hsub)
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨T₁, hT₁⟩ :=
    eventually_atTop.mp (mem_ofPred_eq.mp hx (isOpen_interior.mem_nhdsSet.2 hsub))
  have hIcc : IsCompact (Icc T₁ (T₁ + T₀)) := preimage_subtypeVal_Icc T₁ (T₁ + T₀) ▸
    (AddSubmonoid.isClosedEmbedding_coe_nonneg ℝ).isCompact_preimage isCompact_Icc
  obtain ⟨_, U, _, hU, hsubI, hxU, hprod⟩ := generalized_tube_lemma hIcc isCompact_singleton
    (isOpen_interior.preimage φ.cont') (by rintro ⟨t, z⟩ ⟨ht, rfl⟩; exact hT₁ t ht.left)
  refine ⟨U, fun y hyU ↦ tendsto_def.mpr fun O hO ↦ ?_, hU, hxU rfl⟩
  obtain ⟨TO, hTO⟩ := φ.exists_iInter_le_image_subset hK hO
  refine eventually_atTop.mpr ⟨T₁ + TO, fun t ht ↦ hTO (mem_iInter₂.mpr fun s hs ↦ ?_)⟩
  have hle : (T₁ : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
    have ht' : (T₁ : ℝ) + (TO : ℝ) ≤ (t : ℝ) :=
      AddSubmonoid.coe_add (AddSubmonoid.nonneg ℝ) T₁ TO ▸ Subtype.coe_le_coe.mpr ht
    have hs' : (s : ℝ) ≤ (TO : ℝ) := Subtype.coe_le_coe.mpr hs
    linarith
  let r : AddSubmonoid.nonneg ℝ := ⟨(t : ℝ) - (s : ℝ), le_trans T₁.property hle⟩
  refine ⟨φ r y, interior_subset (φ.forall_mem_interior_of_Icc_mem_interior hK.isClosed hT₀
    (fun u hu ↦ hprod (mk_mem_prod (hsubI hu) hyU)) (Subtype.coe_le_coe.mp hle)), ?_⟩
  rw [← φ.map_add]; congr 1; ext; simp [r]
end Semiflow

/-- For a compact set `D` in a Hausdorff space whose nonnegative-time limit intersection
`Λ = ⋂ s ≥ 0, φ s '' D` lies in `interior D`, the continuous-time basin
`{x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ Λ)}` is open. -/
theorem isOpen_setOf_tendsto_atTop_nhdsSet_biInter [T2Space X] (φ : Flow ℝ X) {D : Set X}
    (hK : IsCompact D) (hsub : (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D) ⊆ interior D) :
    IsOpen {x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D))} := by
  have heq : {x | Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝ˢ (⋂ (s : ℝ) (_ : 0 ≤ s), φ s '' D))} =
      {x | Tendsto (fun t : AddSubmonoid.nonneg ℝ ↦ φ.restrictNonneg t x) atTop
        (𝓝ˢ (⋂ s : AddSubmonoid.nonneg ℝ, φ.restrictNonneg s '' D))} := by
    rw [φ.biInter_image_nonneg_eq_iInter_restrictNonneg]; ext x
    simp only [mem_ofPred_eq, tendsto_def, mem_atTop_sets, mem_preimage, Flow.restrictNonneg,
      Flow.restrictAddSubmonoid_apply]
    exact forall₂_congr fun _ _ ↦ ⟨fun ⟨T, hT⟩ ↦ ⟨⟨max T 0, le_max_right _ _⟩, fun t ht ↦
      hT t.val (le_trans (le_max_left _ _) (Subtype.coe_le_coe.mpr ht))⟩,
      fun ⟨T, hT⟩ ↦ ⟨T.val, fun t ht ↦ hT ⟨t, le_trans T.property ht⟩ (Subtype.coe_le_coe.mp ht)⟩⟩
  exact heq ▸ φ.restrictNonneg.isOpen_setOf_tendsto_nonneg_nhdsSet_iInter hK
    (φ.biInter_image_nonneg_eq_iInter_restrictNonneg D ▸ hsub)
end Flow

/-! ### Concrete checks -/

section Examples
open TauCeti

private theorem not_isTrappingRegion_id_Ioo : ¬ IsTrappingRegion (id : ℝ → ℝ) (Ioo (-1) 1) := by
  intro h; rcases isTrappingRegion_id_iff_eq_empty_or_univ.mp h with h | h
  · exact Set.notMem_empty (0 : ℝ) (h ▸ ⟨by norm_num, by norm_num⟩)
  · have h2 : (2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := h.symm ▸ mem_univ 2; linarith [h2.right]

/-- Check: `x / 2` traps `(-1, 1)` (not at `k = 0`), has attracting block `[-1, 1]` and Λ = {0}. -/
example : IsTrappingRegion (fun x : ℝ ↦ x / 2) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ x / 2)^[0] (Ioo (-1) 1) ∧
    IsAttractingBlock (fun x : ℝ ↦ x / 2) (Icc (-1) 1) ∧
    (⋂ n : ℕ, (fun x : ℝ ↦ x / 2)^[n] '' Icc (-1) 1) = {0} := by
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  have htrap : IsTrappingRegion (fun x : ℝ ↦ x / 2) (Ioo (-1) 1) :=
    ⟨isOpen_Ioo, by rw [hcl]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩⟩
  have hiter (k : ℕ) (x : ℝ) : (fun z : ℝ ↦ z / 2)^[k] x = x * (1 / 2) ^ k := by
    rw [show (fun z : ℝ ↦ z / 2) = (· * (1 / 2 : ℝ)) by ext z; ring, mul_right_iterate]
  refine ⟨htrap, iterate_zero _ ▸ not_isTrappingRegion_id_Ioo,
    hcl ▸ htrap.isAttractingBlock_closure,
    Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr <| by_contra fun hy0 ↦ ?_)
      (singleton_subset_iff.mpr (mem_iInter.mpr fun n ↦
        ⟨0, ⟨by norm_num, by norm_num⟩, by rw [hiter, zero_mul]⟩))⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hy0) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := mem_iInter.mp hy n
  rw [hiter, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n)] at hn
  nlinarith [abs_le.mpr ⟨hx1, hx2⟩, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

/-- Check: `(-1, 1)` is forward invariant for `id` on `ℝ`, but not a trapping region. -/
example : MapsTo (id : ℝ → ℝ) (Ioo (-1) 1) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (id : ℝ → ℝ) (Ioo (-1) 1) := ⟨mapsTo_id _, not_isTrappingRegion_id_Ioo⟩

/-- Check: for `-x / 2` on `ℝ`, `(-1, 3)` is trapped by `f^[2]` but not by `f`. -/
example : IsTrappingRegion (fun x : ℝ ↦ -x / 2)^[2] (Ioo (-1) 3) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ -x / 2) (Ioo (-1) 3) := by
  have hcl : closure (Ioo (-1 : ℝ) 3) = Icc (-1) 3 := closure_Ioo (by norm_num)
  refine ⟨⟨isOpen_Ioo, by rw [hcl]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; simp only [iterate_succ,
    iterate_zero, Function.comp_apply, id_eq]; exact ⟨by linarith, by linarith⟩⟩, fun h ↦ ?_⟩
  linarith [(h.image_closure_subset (mem_image_of_mem _
    (hcl.symm ▸ ⟨by norm_num, le_rfl⟩ : (3 : ℝ) ∈ closure (Ioo (-1) 3)))).left]

/-- Check: for `2 * x` on `ℝ`, `(-1, 1)` is a repelling region and not a trapping region. -/
example : IsRepellingRegion (fun x : ℝ ↦ 2 * x) (Ioo (-1) 1) ∧
    ¬ IsTrappingRegion (fun x : ℝ ↦ 2 * x) (Ioo (-1) 1) := by
  have hcl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
  refine ⟨⟨isOpen_Ioo, ?_⟩, fun h ↦ ?_⟩
  · rw [hcl]; rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · linarith [(h.image_closure_subset (mem_image_of_mem _ (hcl.symm ▸
      ⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ closure (Ioo (-1) 1)))).right]
end Examples
