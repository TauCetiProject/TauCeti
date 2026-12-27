/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda

/-!
# Extension by zero of free Yoneda module sheaves

For a ring sheaf `R` on a site `(C, J)`, assume weak abelian sheafification and
`WEqualsLocallyBijective` on the site and its slice over `U`. The adjunction identifies maps
from the extension by zero of the free sheaf on `V : Over U` with sections at `V.left`.
This gives `SheafOfModules.pullbackFreeYonedaNatIso`, natural in `V`.
-/

public section

open CategoryTheory

namespace SheafOfModules

noncomputable section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{v}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{v}]


/-- Both sources represent sections at the underlying object of the slice object. -/
def pullbackFreeYonedaHomEquiv (V : Over U) (M : SheafOfModules.{v} R) :
    ((pullback.{v} (F := Over.forget U) (𝟙 (R.over U))).obj
      ((freeYonedaFunctor (R.over U)).obj V) ⟶ M) ≃
      ((freeYonedaFunctor R).obj V.left ⟶ M) :=
  ((pullbackPushforwardAdjunction.{v} (F := Over.forget U) (𝟙 (R.over U))).homEquiv _ M).trans
    ((freeYonedaEquiv (R.over U) V _).trans (freeYonedaEquiv R V.left M).symm)

/-- The correspondence respects postcomposition. -/
@[simp]
lemma pullbackFreeYonedaHomEquiv_comp (V : Over U) {M N : SheafOfModules.{v} R}
    (f : (pullback.{v} (F := Over.forget U) (𝟙 (R.over U))).obj
      ((freeYonedaFunctor (R.over U)).obj V) ⟶ M)
    (g : M ⟶ N) :
    pullbackFreeYonedaHomEquiv R U V N (f ≫ g) =
      pullbackFreeYonedaHomEquiv R U V M f ≫ g := by
  apply (freeYonedaEquiv R V.left N).injective
  unfold pullbackFreeYonedaHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_right, freeYonedaEquiv_comp]
  refine (Equiv.apply_symm_apply (freeYonedaEquiv R V.left N) _).trans ?_
  refine Eq.trans ?_ (congrArg (g.val.app (Opposite.op V.left))
    (Equiv.apply_symm_apply (freeYonedaEquiv R V.left M) _).symm)
  exact freeYonedaEquiv_comp (R.over U) _ _

/-- The inverse correspondence respects postcomposition. -/
@[simp]
lemma pullbackFreeYonedaHomEquiv_symm_comp (V : Over U) {M N : SheafOfModules.{v} R}
    (f : (freeYonedaFunctor R).obj V.left ⟶ M) (g : M ⟶ N) :
    (pullbackFreeYonedaHomEquiv R U V N).symm (f ≫ g) =
      (pullbackFreeYonedaHomEquiv R U V M).symm f ≫ g := by
  apply (pullbackFreeYonedaHomEquiv R U V N).injective
  rw [pullbackFreeYonedaHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The correspondence respects precomposition by maps of slice objects. -/
lemma pullbackFreeYonedaHomEquiv_naturality {V W : Over U} (i : V ⟶ W)
    (M : SheafOfModules.{v} R)
    (f : (pullback.{v} (F := Over.forget U) (𝟙 (R.over U))).obj
      ((freeYonedaFunctor (R.over U)).obj W) ⟶ M) :
    pullbackFreeYonedaHomEquiv R U V M
      ((pullback.{v} (F := Over.forget U) (𝟙 (R.over U))).map
        ((freeYonedaFunctor (R.over U)).map i) ≫ f) =
      (freeYonedaFunctor R).map i.left ≫ pullbackFreeYonedaHomEquiv R U W M f := by
  apply (freeYonedaEquiv R V.left M).injective
  unfold pullbackFreeYonedaHomEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, freeYonedaEquiv_naturality]
  refine (Equiv.apply_symm_apply (freeYonedaEquiv R V.left M) _).trans ?_
  refine Eq.trans ?_ (congrArg (M.val.map i.left.op)
    (Equiv.apply_symm_apply (freeYonedaEquiv R W.left M) _).symm)
  exact freeYonedaEquiv_naturality (R.over U) i _ _

/-- Extension by zero carries the free sheaf on a slice object to the free sheaf on its
underlying object, naturally in the slice object. -/
def pullbackFreeYonedaNatIso :
    freeYonedaFunctor (R.over U) ⋙ pullback.{v} (F := Over.forget U) (𝟙 (R.over U)) ≅
      Over.forget U ⋙ freeYonedaFunctor R :=
  NatIso.ofComponents (fun V ↦
    { hom := (pullbackFreeYonedaHomEquiv R U V _).symm (𝟙 _)
      inv := pullbackFreeYonedaHomEquiv R U V _ (𝟙 _)
      hom_inv_id := by
        apply (pullbackFreeYonedaHomEquiv R U V _).injective
        simp
      inv_hom_id := by
        apply (pullbackFreeYonedaHomEquiv R U V _).symm.injective
        simp }) (by
    intro V W i
    apply (pullbackFreeYonedaHomEquiv R U V _).injective
    dsimp only [Functor.comp_obj, Functor.comp_map, Over.forget_obj, Over.forget_map]
    rw [pullbackFreeYonedaHomEquiv_naturality, pullbackFreeYonedaHomEquiv_comp]
    simp)

/-- Precomposition with the forward map gives the inverse correspondence. -/
@[reassoc]
lemma pullbackFreeYonedaNatIso_hom_app_comp (V : Over U) {M : SheafOfModules.{v} R}
    (f : (freeYonedaFunctor R).obj V.left ⟶ M) :
    (pullbackFreeYonedaNatIso R U).hom.app V ≫ f =
      (pullbackFreeYonedaHomEquiv R U V M).symm f := by
  unfold pullbackFreeYonedaNatIso
  dsimp only [NatIso.ofComponents, Functor.comp_obj, Over.forget_obj]
  simp only [← pullbackFreeYonedaHomEquiv_symm_comp, Category.id_comp]

/-- Precomposition with the inverse map gives the forward correspondence. -/
@[reassoc]
lemma pullbackFreeYonedaNatIso_inv_app_comp (V : Over U) {M : SheafOfModules.{v} R}
    (f : (pullback.{v} (F := Over.forget U) (𝟙 (R.over U))).obj
      ((freeYonedaFunctor (R.over U)).obj V) ⟶ M) :
    (pullbackFreeYonedaNatIso R U).inv.app V ≫ f =
      pullbackFreeYonedaHomEquiv R U V M f := by
  unfold pullbackFreeYonedaNatIso
  dsimp only [NatIso.ofComponents, Functor.comp_obj, Over.forget_obj]
  simp only [← pullbackFreeYonedaHomEquiv_comp, Category.id_comp]

end

end SheafOfModules
