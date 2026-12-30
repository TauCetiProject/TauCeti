/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# Essential images and essentially surjective functors

The essential image of the opposite of a functor consists of the opposites of the objects in its
essential image (`CategoryTheory.Functor.essImage_op`). Following a functor by an equivalence `e`
replaces its essential image by the inverse image along `e.inverse`
(`CategoryTheory.Functor.essImage_comp_equivalence_functor`). Along a square of functors commuting
up to a natural isomorphism `H ⋙ G ≅ F ⋙ K`, the functor `K` maps the essential image of `F` into
that of `G` (`CategoryTheory.Functor.essImage.ofCompIso`). The essential image of the inclusion of
one full subcategory in a larger one is computed in
`CategoryTheory.ObjectProperty.essImage_ιOfLE`, and for a smaller one closed under isomorphisms in
`CategoryTheory.ObjectProperty.essImage_ιOfLE_eq_inverseImage`.

Natural transformations between functors out of the target of an essentially surjective functor are
determined by their components on the image of that functor
(`CategoryTheory.NatTrans.ext_of_essSurj`). The supremum of an isomorphism-invariant function over
the target of such a functor is the supremum over its values
(`CategoryTheory.Functor.iSup_comp_obj`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- An object is in the essential image of `F.op` if and only if its opposite is in the essential
image of `F`. -/
@[simp]
lemma essImage_op (F : C ⥤ D) : F.op.essImage = F.essImage.op := by
  ext Y
  exact ⟨fun ⟨X, ⟨e⟩⟩ ↦ ⟨X.unop, ⟨e.symm.unop⟩⟩, fun ⟨X, ⟨e⟩⟩ ↦ ⟨.op X, ⟨e.symm.op⟩⟩⟩

/-- The essential image of `F ⋙ e.functor`, for an equivalence `e`, is the inverse image of the
essential image of `F` along the inverse of `e`. -/
lemma essImage_comp_equivalence_functor {E : Type*} [Category* E] (F : C ⥤ D) (e : D ≌ E) :
    (F ⋙ e.functor).essImage = F.essImage.inverseImage e.inverse := by
  ext Y
  exact ⟨fun ⟨X, ⟨i⟩⟩ ↦ ⟨X, ⟨e.unitIso.app _ ≪≫ e.inverse.mapIso i⟩⟩,
    fun ⟨X, ⟨i⟩⟩ ↦ ⟨X, ⟨e.functor.mapIso i ≪≫ e.counitIso.app Y⟩⟩⟩

/-- Along a square of functors commuting up to a natural isomorphism `e : H ⋙ G ≅ F ⋙ K`, the
functor `K` maps the essential image of `F` into the essential image of `G`. -/
theorem essImage.ofCompIso {C' D' : Type*} [Category* C'] [Category* D'] {F : C ⥤ D}
    {G : C' ⥤ D'} {H : C ⥤ C'} {K : D ⥤ D'} (e : H ⋙ G ≅ F ⋙ K) {Y : D} (hY : F.essImage Y) :
    G.essImage (K.obj Y) :=
  let ⟨X, ⟨i⟩⟩ := hY
  ⟨H.obj X, ⟨e.app X ≪≫ K.mapIso i⟩⟩

/-- For an essentially surjective functor `F : C ⥤ D` and a function `f` on the objects of `D` that
takes equal values at isomorphic objects, the supremum of `f` over the objects `F.obj X` is its
supremum over all objects of `D`. -/
theorem iSup_comp_obj (F : C ⥤ D) [F.EssSurj] {α : Type*} [SupSet α] {f : D → α}
    (hf : ∀ ⦃X Y : D⦄, (X ≅ Y) → f X = f Y) : ⨆ X, f (F.obj X) = ⨆ Y, f Y :=
  congrArg sSup ((Set.range_comp_subset_range F.obj f).antisymm
    (Set.range_subset_iff.2 fun Y ↦ ⟨F.objPreimage Y, hf (F.objObjPreimageIso Y)⟩))

end CategoryTheory.Functor

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] {P Q : ObjectProperty C}

/-- For `h : P ≤ Q`, the essential image of the inclusion of the full subcategory on `P` in the one
on `Q` consists of the objects isomorphic to an object satisfying `P`. -/
lemma essImage_ιOfLE (h : P ≤ Q) : (ιOfLE h).essImage = P.isoClosure.inverseImage Q.ι := by
  -- `ιOfLE h` is by definition the lift of `P.ι` to the full subcategory on `Q`.
  rw [← P.essImage_ι]
  exact Q.essImage_lift P.ι fun X ↦ h _ X.property

/-- For `h : P ≤ Q` with `P` closed under isomorphisms, the essential image of the inclusion of the
full subcategory on `P` in the one on `Q` consists of the objects satisfying `P`. -/
lemma essImage_ιOfLE_eq_inverseImage [P.IsClosedUnderIsomorphisms] (h : P ≤ Q) :
    (ιOfLE h).essImage = P.inverseImage Q.ι := by
  rw [essImage_ιOfLE, isoClosure_eq_self]

end CategoryTheory.ObjectProperty

namespace CategoryTheory.NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Two natural transformations between functors out of the target of an essentially surjective
functor `L` are equal if their components agree on the image of `L`. -/
lemma ext_of_essSurj (L : C ⥤ D) [L.EssSurj] {G H : D ⥤ E} {α β : G ⟶ H}
    (h : ∀ x, α.app (L.obj x) = β.app (L.obj x)) : α = β := by
  ext y
  rw [← cancel_epi (G.map (L.objObjPreimageIso y).hom), α.naturality, β.naturality, h]

end CategoryTheory.NatTrans
