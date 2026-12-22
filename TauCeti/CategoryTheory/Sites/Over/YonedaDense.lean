/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import TauCeti.CategoryTheory.Sites.Over.Yoneda

/-!
# Representable presheaves over a representable presheaf

Let `X` be an object of a category `C`. The functor `Over.post yoneda` sends an object `T` over `X`
to the representable presheaf of `T` over `yoneda.obj X`. It is dense: every presheaf over
`yoneda.obj X` is the colimit of the representable presheaves over it
(`TauCeti.isDense_overPost_yoneda`).

Suppose that `yoneda.obj X` is a sheaf, for example because the topology is subcanonical. For a
presheaf `F` over `yoneda.obj X` whose underlying presheaf is a sheaf, the presheaf
`T ↦ (yoneda.obj T ⟶ F)` of morphisms over `yoneda.obj X` is then a sheaf on `Over X`
(`TauCeti.isSheaf_overPost_yoneda_op_comp`).
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C]

/-- Every presheaf over `yoneda.obj X` is the colimit of the representable presheaves over it. -/
instance isDense_overPost_yoneda (X : C) : (Over.post (X := X) yoneda).IsDense := by
  rw [← Functor.IsDense.comp_right_iff_of_isEquivalence _ (overYonedaEquivPresheafOver X).functor]
  exact .of_iso (overYonedaEquivPresheafOverYonedaIso X).symm

/-- Let `X` be an object such that `yoneda.obj X` is a sheaf, and `F` a presheaf over
`yoneda.obj X` whose underlying presheaf is a sheaf. Then morphisms over
`yoneda.obj X` from representable presheaves to `F` form a sheaf on `Over X`. -/
theorem isSheaf_overPost_yoneda_op_comp (J : GrothendieckTopology C) {X : C}
    (hX : Presieve.IsSheaf J (yoneda.obj X)) (F : Over (yoneda.obj X))
    (hF : Presieve.IsSheaf J F.left) :
    Presieve.IsSheaf (J.over X) ((Over.post yoneda).op ⋙ yoneda.obj F) := by
  intro U R hR
  refine Presieve.isSheafFor_of_nat_equiv
    (P₁ := (overYonedaEquivPresheafOver X).functor.obj F)
    (fun T ↦ yonedaEquiv.symm.trans (Over.overYonedaEquivPresheafOverHomEquiv T F).symm) ?_
    ((J.isSheaf_overYonedaEquivPresheafOver_iff hX F).mpr hF R hR)
  intro T T' f x
  obtain ⟨y, rfl⟩ := yonedaEquiv.surjective x
  obtain ⟨g, rfl⟩ := (Over.overYonedaEquivPresheafOverHomEquiv T' F).surjective y
  -- Both bijections are natural in the object `T` over `X`.
  have h : Over.overYonedaEquivPresheafOverHomEquiv T F ((Over.post yoneda).map f ≫ g) =
      yoneda.map f ≫ Over.overYonedaEquivPresheafOverHomEquiv T' F g := by
    rw [Over.overYonedaEquivPresheafOverHomEquiv_apply,
      Over.overYonedaEquivPresheafOverHomEquiv_apply, Functor.map_comp]
    exact ((overYonedaEquivPresheafOverYonedaIso X).inv.naturality_assoc f _).symm
  have hv (V : Over X) (k : Over.mk (yoneda.map V.hom) ⟶ F) :
      yonedaEquiv.symm.trans (Over.overYonedaEquivPresheafOverHomEquiv V F).symm
        (yonedaEquiv (Over.overYonedaEquivPresheafOverHomEquiv V F k)) = k := by
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [yonedaEquiv_naturality, ← h]
  exact (hv T _).trans (congrArg ((Over.post yoneda).map f ≫ ·) (hv T' g).symm)

end TauCeti
