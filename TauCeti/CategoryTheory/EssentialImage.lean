/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Yoneda

/-!
# Natural transformations and representations determined on an essential image

Natural transformations between functors out of the target of an essentially surjective functor are
determined by their components on the image of that functor.

Let `L : C ⥤ D` be full and let `F` be a presheaf on `D` which is empty outside the essential image
of `L`. If the restriction of `F` to `C` is represented by `X`, then `F` is represented by `L.obj X`
(`CategoryTheory.Functor.RepresentableBy.ofFull`): both `F` and `Hom(-, L.obj X)` are empty outside
the essential image of `L`, and on it they are compared through `C`.
-/

public section

open Opposite

namespace CategoryTheory

namespace NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Two natural transformations between functors out of the target of an essentially surjective
functor `L` are equal if their components agree on the image of `L`. -/
lemma ext_of_essSurj (L : C ⥤ D) [L.EssSurj] {G H : D ⥤ E} {α β : G ⟶ H}
    (h : ∀ x, α.app (L.obj x) = β.app (L.obj x)) : α = β := by
  ext y
  rw [← cancel_epi (G.map (L.objObjPreimageIso y).hom), α.naturality, β.naturality, h]

end NatTrans

namespace Functor.RepresentableBy

universe w

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} [L.Full] {F : Dᵒᵖ ⥤ Type w}
  {X : C}

private theorem map_homEquiv_id_bijective (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) (Y : D) :
    Function.Bijective fun f : Y ⟶ L.obj X ↦ F.map f.op (R.homEquiv (𝟙 X)) := by
  -- on the image of `L`, the map is the given representation
  have key {Z : C} (g : Z ⟶ X) : F.map (L.map g).op (R.homEquiv (𝟙 X)) = R.homEquiv g :=
    (R.homEquiv_eq g).symm
  -- an object receiving either side lies in the essential image of `L`
  have hY (y : F.obj (op Y)) : ∃ Z, Nonempty (L.obj Z ≅ Y) := hF Y ⟨y⟩
  constructor
  · intro f f' h
    obtain ⟨Z, ⟨e⟩⟩ := hY (F.map f.op (R.homEquiv (𝟙 X)))
    obtain ⟨g, hg⟩ := L.map_surjective (e.hom ≫ f)
    obtain ⟨g', hg'⟩ := L.map_surjective (e.hom ≫ f')
    have : g = g' := R.homEquiv.injective <| (key g).symm.trans <| .trans (by
      rw [hg, hg', op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg _ h) (key g')
    rw [← cancel_epi e.hom, ← hg, ← hg', this]
  · intro y
    obtain ⟨Z, ⟨e⟩⟩ := hY y
    refine ⟨e.inv ≫ L.map (R.homEquiv.symm (F.map e.hom.op y)), ?_⟩
    dsimp only
    rw [op_comp, Functor.map_comp_apply, key]
    refine (congrArg _ (R.homEquiv.apply_symm_apply _)).trans ?_
    rw [← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, Functor.map_id_apply]

/-- **Representability is detected on the essential image of a full functor.** Let
`L : C ⥤ D` be full and let `F` be a presheaf on `D` which is empty outside the essential image of
`L`. If the restriction of `F` along `L` is represented by `X`, then `F` is represented by
`L.obj X`. An arrow `f : Y ⟶ L.obj X` corresponds to the pull-back along `f` of the universal
element of the restriction (`ofFull_homEquiv_apply`). -/
noncomputable def ofFull (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) :
    F.RepresentableBy (L.obj X) where
  homEquiv := Equiv.ofBijective _ (map_homEquiv_id_bijective hF R _)
  homEquiv_comp f g := by simp

/-- The representation `ofFull` sends `f : Y ⟶ L.obj X` to the pull-back along `f` of the
universal element. -/
theorem ofFull_homEquiv_apply (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) {Y : D}
    (f : Y ⟶ L.obj X) :
    (ofFull hF R).homEquiv f = F.map f.op (R.homEquiv (𝟙 X)) :=
  (rfl)

/-- On the image of `L`, the representation `ofFull` is the given one. -/
@[simp]
theorem ofFull_homEquiv_map (hF : ∀ Y, Nonempty (F.obj (op Y)) → L.essImage Y)
    (R : (L.op ⋙ F).RepresentableBy X) {Z : C}
    (g : Z ⟶ X) : (ofFull hF R).homEquiv (L.map g) = R.homEquiv g :=
  (R.homEquiv_eq g).symm

end Functor.RepresentableBy

end CategoryTheory
