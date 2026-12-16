/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Ranges and preimages of subfunctors

A subfunctor equal to the range of a monomorphism is isomorphic to its source
(`CategoryTheory.Subfunctor.isoOfRangeEq`); in particular pulling a subfunctor `U` back to a
subfunctor `G` gives `G ⊓ U` (`CategoryTheory.Subfunctor.preimageιIso`), and the preimage of a
subfunctor along an isomorphism is isomorphic to it. The range of the inclusion of two subfunctors
is a preimage (`CategoryTheory.Subfunctor.range_homOfLe`). Image and preimage form a Galois
connection (`CategoryTheory.Subfunctor.gc_image_preimage`), so preimages are monotone
(`CategoryTheory.Subfunctor.preimage_mono`). Preimages commute with intersections
(`CategoryTheory.Subfunctor.preimage_inf`), the preimage of a subfunctor under its own inclusion is
everything (`CategoryTheory.Subfunctor.preimage_ι_self`), and inside `A` the intersection `A ⊓ B`
is the preimage of `B` (`CategoryTheory.Subfunctor.preimage_ι_inf`), so the preimage of `U` in `A`
depends only on `U ⊓ A` (`CategoryTheory.Subfunctor.preimage_ι_eq_of_inf_eq`); inclusions
`A ⟶ B` respect these preimages (`CategoryTheory.Subfunctor.preimage_ι_le_preimage_homOfLe`).
-/

public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Subfunctor

section Range

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor :=
  asIso (toRange p) ≪≫
    { hom := homOfLe h.le
      inv := homOfLe h.ge
      hom_inv_id := by rw [← cancel_mono (range p).ι]; simp [homOfLe_ι]
      inv_hom_id := by rw [← cancel_mono G.ι]; simp [homOfLe_ι] }

/-- The isomorphism `isoOfRangeEq` is compatible with the inclusion of the subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  simp [isoOfRangeEq, homOfLe_ι, toRange_ι]

/-- The image of the preimage of `G` along `p` is the part of `G` inside the range of `p`. -/
theorem image_preimage_eq_range_inf (G : Subfunctor F) (p : F' ⟶ F) :
    (G.preimage p).image p = range p ⊓ G := by
  ext X x
  simp only [image_obj, preimage_obj, min_obj, range_obj, Set.mem_image, Set.mem_preimage,
    Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hyx⟩, hyx ▸ hy⟩, fun ⟨⟨y, hyx⟩, hx⟩ ↦ ⟨y, hyx ▸ hx, hyx⟩⟩

/-- Pulling a subfunctor `U` back to a subfunctor `G` gives the subfunctor `G ⊓ U`, up to
isomorphism. -/
noncomputable def preimageιIso {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (U.preimage G.ι).toFunctor ≅ V.toFunctor :=
  isoOfRangeEq ((U.preimage G.ι).ι ≫ G.ι) (by
    rw [range_comp, range_ι, image_preimage_eq_range_inf, range_ι, h])

/-- The isomorphism `preimageιIso` is compatible with the inclusions into `F`. -/
@[reassoc (attr := simp)]
theorem preimageιIso_hom_ι {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (preimageιIso h).hom ≫ V.ι = (U.preimage G.ι).ι ≫ G.ι :=
  isoOfRangeEq_hom_ι _ _

/-- Along an isomorphism `p`, the canonical map from the preimage of `G` to `G` is an
isomorphism. -/
instance isIso_fromPreimage (G : Subfunctor F) (p : F' ⟶ F) [IsIso p] :
    IsIso (G.fromPreimage p) := by
  have (X : C) : IsIso ((G.fromPreimage p).app X) := by
    rw [isIso_iff_bijective]
    exact Set.restrictPreimage_bijective (G.obj X) (asIso (p.app X)).toEquiv.bijective
  exact NatIso.isIso_of_isIso_app _

/-- The range of the inclusion `A ⟶ B` of two subfunctors of `F` is the preimage of `A` in `B`. -/
@[simp]
theorem range_homOfLe {A B : Subfunctor F} (h : A ≤ B) : range (homOfLe h) = A.preimage B.ι := by
  ext d x
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  subst ha
  exact a.prop

/-- The preimage of an intersection is the intersection of the preimages. -/
@[simp]
theorem preimage_inf (A B : Subfunctor F) (p : F' ⟶ F) :
    (A ⊓ B).preimage p = A.preimage p ⊓ B.preimage p :=
  rfl

/-- Image and preimage of subfunctors along `p : F' ⟶ F` form a Galois connection. -/
theorem gc_image_preimage (p : F' ⟶ F) :
    GaloisConnection (fun A : Subfunctor F' ↦ A.image p) (fun B : Subfunctor F ↦ B.preimage p) :=
  fun A B ↦ image_le_iff A p B

/-- Preimage of subfunctors along `p : F' ⟶ F` is monotone. -/
theorem preimage_mono (A : Subfunctor F) {B : Subfunctor F} (h : A ≤ B) (p : F' ⟶ F) :
    A.preimage p ≤ B.preimage p :=
  (gc_image_preimage p).monotone_u h

/-- The preimage of a subfunctor under its own inclusion is everything. -/
@[simp]
theorem preimage_ι_self (A : Subfunctor F) : A.preimage A.ι = ⊤ :=
  (preimage_eq_top_iff A A.ι).2 (range_ι A).le

/-- Inside `A`, the intersection `A ⊓ B` is the preimage of `B`. -/
theorem preimage_ι_inf (A B : Subfunctor F) : (A ⊓ B).preimage A.ι = B.preimage A.ι := by
  rw [preimage_inf, preimage_ι_self, top_inf_eq]

/-- The preimage of `U` in `A` depends only on `U ⊓ A`. -/
theorem preimage_ι_eq_of_inf_eq (U U' A : Subfunctor F) (h : U' ⊓ A = U ⊓ A) :
    U'.preimage A.ι = U.preimage A.ι := by
  rw [← preimage_ι_inf A U', ← preimage_ι_inf A U, inf_comm A, inf_comm A, h]

/-- For `A ≤ B`, the inclusion `A ⟶ B` carries the preimage of `U` in `A` into that in `B`. -/
theorem preimage_ι_le_preimage_homOfLe (U : Subfunctor F) {A B : Subfunctor F} (h : A ≤ B) :
    U.preimage A.ι ≤ (U.preimage B.ι).preimage (homOfLe h) :=
  fun _ _ hx ↦ hx

end Range

end CategoryTheory.Subfunctor
