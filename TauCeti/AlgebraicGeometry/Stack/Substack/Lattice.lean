/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Substack

/-!
# The lattice of substacks

The substacks of a stack in groupoids `X` form a complete lattice: the objects of an intersection of
substacks are the objects which belong to all of them. Inverse images commute with intersections,
and the inclusion of `Z ⊓ W` in `X` is, up to equivalence, the inclusion in `Z` of the inverse image
of `W`, followed by the inclusion of `Z`. So intersections of two open, closed or locally closed
substacks are of the same kind.

## Main declarations

* `TauCeti.AlgebraicGeometry.Substack.completeLattice`: the complete lattice of substacks.
* `TauCeti.AlgebraicGeometry.Substack.sInf_prop_iff`,
  `TauCeti.AlgebraicGeometry.Substack.inf_prop_iff`: the objects of an intersection.
* `TauCeti.AlgebraicGeometry.Substack.range_comap_ι_comp_ι_eq_inf`: the intersection as an iterated
  substack.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry (Scheme)

universe u

variable {X Y : StackInGroupoids.{u}}

/-- The intersection of a set of substacks consists of the objects which belong to all of them. -/
instance instInfSet : InfSet (Substack X) where
  sInf s :=
    { prop S x := ∀ Z ∈ s, Z.prop S x
      isClosedUnderMapObj := ⟨fun hx g Z hZ ↦ Z.map_obj (hx Z hZ) g⟩
      isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx Z hZ ↦ (Z.prop _).prop_of_iso e (hx Z hZ)⟩⟩
      isLocal := ⟨fun hR h Z hZ ↦ Z.isLocal.prop_of_covering hR fun _ g hg ↦ h g hg Z hZ⟩ }

/-- An object belongs to an intersection of substacks exactly when it belongs to all of them. -/
@[simp]
theorem sInf_prop_iff {s : Set (Substack X)} {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x : X.toSchPseudofunctor.obj S} : (sInf s).prop S x ↔ ∀ Z ∈ s, Z.prop S x :=
  Iff.rfl

/-- The intersection of two substacks consists of the objects which belong to both. -/
instance instMin : Min (Substack X) where
  min Z W :=
    { prop S x := Z.prop S x ∧ W.prop S x
      isClosedUnderMapObj := ⟨fun hx g ↦ ⟨Z.map_obj hx.1 g, W.map_obj hx.2 g⟩⟩
      isClosedUnderIsomorphisms := ⟨fun _ ↦ ⟨fun e hx ↦
        ⟨(Z.prop _).prop_of_iso e hx.1, (W.prop _).prop_of_iso e hx.2⟩⟩⟩
      isLocal := ⟨fun hR h ↦ ⟨Z.isLocal.prop_of_covering hR fun _ g hg ↦ (h g hg).1,
        W.isLocal.prop_of_covering hR fun _ g hg ↦ (h g hg).2⟩⟩ }

/-- An object belongs to the intersection of two substacks exactly when it belongs to both. -/
@[simp]
theorem inf_prop_iff {Z W : Substack X} {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x : X.toSchPseudofunctor.obj S} : (Z ⊓ W).prop S x ↔ Z.prop S x ∧ W.prop S x :=
  Iff.rfl

/-- The substacks of a stack in groupoids form a complete lattice. -/
instance completeLattice : CompleteLattice (Substack X) :=
  { completeLatticeOfInf (Substack X) fun _ ↦
      ⟨fun _ hZ ↦ le_iff.2 fun _ _ hx ↦ sInf_prop_iff.1 hx _ hZ,
        fun _ hW ↦ le_iff.2 fun _ x hx ↦ sInf_prop_iff.2 fun _ hZ ↦ le_iff.1 (hW hZ) x hx⟩,
    orderTop (X := X) with
    inf := (· ⊓ ·)
    inf_le_left _ _ := le_iff.2 fun _ _ hx ↦ (inf_prop_iff.1 hx).1
    inf_le_right _ _ := le_iff.2 fun _ _ hx ↦ (inf_prop_iff.1 hx).2
    le_inf _ _ _ h h' := le_iff.2 fun _ x hx ↦
      inf_prop_iff.2 ⟨le_iff.1 h x hx, le_iff.1 h' x hx⟩ }

/-- Inverse images commute with intersections. -/
@[simp]
theorem comap_inf (f : Y.Hom X) (Z W : Substack X) :
    (Z ⊓ W).comap f = Z.comap f ⊓ W.comap f :=
  Substack.ext fun _ _ ↦ by simp only [comap_prop_iff, inf_prop_iff]

/-- Inverse images commute with intersections of sets of substacks. -/
theorem comap_sInf (f : Y.Hom X) (s : Set (Substack X)) :
    (sInf s).comap f = ⨅ Z ∈ s, Z.comap f :=
  Substack.ext fun _ _ ↦ by
    rw [← sInf_image, comap_prop_iff, sInf_prop_iff, sInf_prop_iff, Set.forall_mem_image]
    exact forall₂_congr fun _ _ ↦ (comap_prop_iff _ _ _).symm

/-- The intersection `Z ⊓ W` as a substack of `Z`: it is the range of the inclusion in `Z` of the
inverse image of `W`, followed by the inclusion of `Z`. -/
theorem range_comap_ι_comp_ι_eq_inf (Z W : Substack X) :
    range (Pseudofunctor.StrongTrans.vcomp (W.comap Z.ι).ι Z.ι)
      ((W.comap Z.ι).isFiberwiseFullyFaithful_ι.comp Z.isFiberwiseFullyFaithful_ι) = Z ⊓ W := by
  refine Substack.ext fun T x ↦ (range_prop_iff _ _ x).trans ⟨fun ⟨y, ⟨e⟩⟩ ↦ ?_, fun hx ↦ ?_⟩
  · exact ((Z ⊓ W).prop _).prop_of_iso e
      (inf_prop_iff.2 ⟨y.obj.property, (comap_prop_iff Z.ι W y.obj).1 y.property⟩)
  · let z : Z.toStack.toSchPseudofunctor.obj (.mk (op T)) := ⟨x, (inf_prop_iff.1 hx).1⟩
    exact ⟨⟨z, (comap_prop_iff Z.ι W z).2 (inf_prop_iff.1 hx).2⟩, ⟨Iso.refl _⟩⟩

variable {Z W : Substack X}

/-- The intersection of two locally closed substacks is locally closed. -/
theorem IsLocallyClosed.inf (hZ : Z.IsLocallyClosed) (hW : W.IsLocallyClosed) :
    (Z ⊓ W).IsLocallyClosed := by
  rw [← range_comap_ι_comp_ι_eq_inf, isLocallyClosed_range_iff]
  exact ((isLocallyClosed_iff _).1 (hW.comap Z.ι)).comp (Z.isLocallyClosed_iff.1 hZ)

/-- The intersection of two closed substacks is closed. -/
theorem IsClosed.inf (hZ : Z.IsClosed) (hW : W.IsClosed) : (Z ⊓ W).IsClosed := by
  rw [← range_comap_ι_comp_ι_eq_inf, isClosed_range_iff]
  exact ((isClosed_iff _).1 (hW.comap Z.ι)).comp (Z.isClosed_iff.1 hZ)

/-- The intersection of two open substacks is open. -/
theorem IsOpen.inf (hZ : Z.IsOpen) (hW : W.IsOpen) : (Z ⊓ W).IsOpen := by
  rw [← range_comap_ι_comp_ι_eq_inf, isOpen_range_iff]
  exact ((isOpen_iff _).1 (hW.comap Z.ι)).comp (Z.isOpen_iff.1 hZ)

end TauCeti.AlgebraicGeometry.Substack
