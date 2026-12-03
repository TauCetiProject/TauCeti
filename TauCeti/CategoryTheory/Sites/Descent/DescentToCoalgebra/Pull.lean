/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Equivalence

/-!
# Pullback and refinement of descent data as coalgebras

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat` be a pseudofunctor to adjunctions satisfying
`Pseudofunctor.HasPullbackBaseChange`, in a category `C` with pullbacks. Given families
`f i : X i ⟶ S` and `f' j : X' j ⟶ S'` and commutative squares `p' j ≫ f (α j) = f' j ≫ p`,
Mathlib's `Pseudofunctor.DescentData.pullFunctor` pulls descent data back along these squares.
This file transports it to coalgebras: `Pseudofunctor.DescentDataAsCoalgebra.pullFunctor` is
`coalgebraToDescent`, followed by `DescentData.pullFunctor` and `descentToCoalgebra`. It keeps
the pulled-back local objects `p'_j^* K_{α j}` (`DescentDataAsCoalgebra.pullFunctor_obj_obj`).

The comparison functor `descentToCoalgebra` commutes with pullback
(`DescentDataAsCoalgebra.descentToCoalgebraCompPullFunctorIso`), and so does Mathlib's canonical
functor `toDescentDataAsCoalgebra` from the fibre over `S`
(`DescentDataAsCoalgebra.toDescentDataAsCoalgebraCompPullFunctorIso`): pulling the coalgebra of
`M` back is the coalgebra of `p^* M`. The case `p = 𝟙 S` is refinement of a family. Up to
isomorphism the pullback does not depend on the chosen squares
(`DescentDataAsCoalgebra.pullFunctorIso`), and families generating the same sieve have equivalent
categories of coalgebras, compatibly with `toDescentDataAsCoalgebra`
(`DescentDataAsCoalgebra.exists_equivalence_of_sieve_eq`).
-/

public section

universe t t' v' v u' u

namespace CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra

open Bicategory Opposite Limits

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Adj Cat.{v', u'})
  [HasPullbacks C] (hBC : F.HasPullbackBaseChange)
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {S' : C} {p : S' ⟶ S} {ι' : Type t'} {X' : ι' → C} {f' : ∀ j, X' j ⟶ S'}
  {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)} (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/-- The pullback of coalgebras along commutative squares `p' j ≫ f (α j) = f' j ≫ p`: the
pullback functor `DescentData.pullFunctor` of descent data, transported along the equivalence
between descent data and coalgebras. -/
@[expose] noncomputable def pullFunctor :
    F.DescentDataAsCoalgebra f ⥤ F.DescentDataAsCoalgebra f' :=
  coalgebraToDescent F f ⋙ DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙
    descentToCoalgebra F hBC f'

/-- The local objects of the pullback of `K` are the pullbacks `p'_j^* K_{α j}`. -/
@[simp]
lemma pullFunctor_obj_obj (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctor F hBC w).obj K).obj j =
      ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.obj (K.obj (α j)) := (rfl)

/-- The components of the pullback of a morphism `φ` are the pullbacks of the components of `φ`. -/
@[simp]
lemma pullFunctor_map_hom {K K' : F.DescentDataAsCoalgebra f} (φ : K ⟶ K') (j : ι') :
    ((pullFunctor F hBC w).map φ).hom j =
      ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map (φ.hom (α j)) := (rfl)

/-- The comparison functor `descentToCoalgebra` commutes with pullback. -/
noncomputable def descentToCoalgebraCompPullFunctorIso :
    descentToCoalgebra F hBC f ⋙ pullFunctor F hBC w ≅
      DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙ descentToCoalgebra F hBC f' :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (descentToCoalgebraEquivalence F hBC f).unitIso.symm _ ≪≫
    Functor.leftUnitor _

/-- Pullback of coalgebras is compatible with Mathlib's canonical functor
`toDescentDataAsCoalgebra`: pulling back the coalgebra of `M` gives the coalgebra of `p^* M`. -/
noncomputable def toDescentDataAsCoalgebraCompPullFunctorIso :
    F.toDescentDataAsCoalgebra f ⋙ pullFunctor F hBC w ≅
      ((F.comp Adj.forget₁).map p.op.toLoc).toFunctor ⋙ F.toDescentDataAsCoalgebra f' :=
  Functor.isoWhiskerRight
      (@asIso _ _ _ _ (descentComparison F hBC f) (descentComparison_isIso F hBC f)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (descentToCoalgebraCompPullFunctorIso F hBC w) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (@asIso _ _ _ _ (descentComparison F hBC f') (descentComparison_isIso F hBC f'))

/-- Up to isomorphism, the pullback of coalgebras depends only on the families `f` and `f'`. -/
noncomputable def pullFunctorIso {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) :
    pullFunctor F hBC w ≅ pullFunctor F hBC w' :=
  Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (DescentData.pullFunctorIso (F.comp Adj.forget₁) w w') _)

include hBC in
/-- Families generating the same sieve have equivalent categories of coalgebras, compatibly with
the canonical functors `toDescentDataAsCoalgebra`. -/
lemma exists_equivalence_of_sieve_eq {ι' : Type t'} {X' : ι' → C} (f' : ∀ i', X' i' ⟶ S)
    (h : Sieve.ofArrows _ f = Sieve.ofArrows _ f') :
    ∃ (e : F.DescentDataAsCoalgebra f ≌ F.DescentDataAsCoalgebra f'),
      Nonempty (F.toDescentDataAsCoalgebra f ⋙ e.functor ≅ F.toDescentDataAsCoalgebra f') := by
  obtain ⟨e, ⟨i⟩⟩ := DescentData.exists_equivalence_of_sieve_eq (F.comp Adj.forget₁) f f' h
  let c := @asIso _ _ _ _ (descentComparison F hBC f) (descentComparison_isIso F hBC f)
  let c' := @asIso _ _ _ _ (descentComparison F hBC f') (descentComparison_isIso F hBC f')
  refine ⟨(descentToCoalgebraEquivalence F hBC f).symm.trans
    (e.trans (descentToCoalgebraEquivalence F hBC f')), ⟨?_⟩⟩
  change F.toDescentDataAsCoalgebra f ⋙
    coalgebraToDescent F f ⋙ e.functor ⋙ descentToCoalgebra F hBC f' ≅ _
  exact Functor.isoWhiskerRight c.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (descentToCoalgebraEquivalence F hBC f).unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ c'

end CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra
