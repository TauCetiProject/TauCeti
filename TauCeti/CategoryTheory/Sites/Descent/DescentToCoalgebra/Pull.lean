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
(`DescentDataAsCoalgebra.pullFunctorIso`), it is compatible with identities and composition
(`DescentDataAsCoalgebra.pullFunctorIdIso`, `DescentDataAsCoalgebra.pullFunctorCompIso`), and
families generating the same sieve have equivalent
categories of coalgebras, compatibly with `toDescentDataAsCoalgebra`
(`DescentDataAsCoalgebra.exists_equivalence_of_sieve_eq`).

The file transports Mathlib's `DescentData.pullFunctor`,
`DescentData.toDescentDataCompPullFunctorIso`, `DescentData.pullFunctorIso` and
`DescentData.exists_equivalence_of_sieve_eq`, by Joël Riou and Christian Merten.
-/

public section

universe t t' t'' v' v u' u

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

/-- The coactions of the pullback of `K` are those of the pulled-back descent datum. -/
@[simp]
lemma pullFunctor_obj_hom (K : F.DescentDataAsCoalgebra f) (j₁ j₂ : ι') :
    ((pullFunctor F hBC w).obj K).hom j₁ j₂ = descentCoalgebraHom F hBC f'
      ((DescentData.pullFunctor (F.comp Adj.forget₁) w).obj ((coalgebraToDescent F f).obj K))
      j₁ j₂ := (rfl)

/-- The components of the pullback of a morphism `φ` are the pullbacks of the components of `φ`. -/
@[simp]
lemma pullFunctor_map_hom {K K' : F.DescentDataAsCoalgebra f} (φ : K ⟶ K') (j : ι') :
    ((pullFunctor F hBC w).map φ).hom j =
      ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map (φ.hom (α j)) := (rfl)

/-- The comparison functor `descentToCoalgebra` commutes with pullback. -/
noncomputable def descentToCoalgebraCompPullFunctorIso :
    descentToCoalgebra F hBC f ⋙ pullFunctor F hBC w ≅
      DescentData.pullFunctor (F.comp Adj.forget₁) w ⋙ descentToCoalgebra F hBC f' :=
  (descentToCoalgebraEquivalence F hBC f).funInvIdAssoc _

/-- The components of `descentToCoalgebraCompPullFunctorIso` are identities. -/
@[simp]
lemma descentToCoalgebraCompPullFunctorIso_hom_app_hom (D : (F.comp Adj.forget₁).DescentData f)
    (j : ι') : ((descentToCoalgebraCompPullFunctorIso F hBC w).hom.app D).hom j = 𝟙 _ := by
  -- `p'_j^*` of the inverse unit of `descentToCoalgebraEquivalence`, whose components are
  -- identities by definition.
  rw [descentToCoalgebraCompPullFunctorIso, Equivalence.funInvIdAssoc_hom_app]
  exact ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map_id (D.obj (α j))

/-- The components of the inverse of `descentToCoalgebraCompPullFunctorIso` are identities. -/
@[simp]
lemma descentToCoalgebraCompPullFunctorIso_inv_app_hom (D : (F.comp Adj.forget₁).DescentData f)
    (j : ι') : ((descentToCoalgebraCompPullFunctorIso F hBC w).inv.app D).hom j = 𝟙 _ := by
  rw [descentToCoalgebraCompPullFunctorIso, Equivalence.funInvIdAssoc_inv_app]
  exact ((F.comp Adj.forget₁).map (p' j).op.toLoc).toFunctor.map_id (D.obj (α j))

/-- Pullback of coalgebras is compatible with Mathlib's canonical functor
`toDescentDataAsCoalgebra`: pulling back the coalgebra of `M` gives the coalgebra of `p^* M`. -/
noncomputable def toDescentDataAsCoalgebraCompPullFunctorIso :
    F.toDescentDataAsCoalgebra f ⋙ pullFunctor F hBC w ≅
      ((F.comp Adj.forget₁).map p.op.toLoc).toFunctor ⋙ F.toDescentDataAsCoalgebra f' :=
  Functor.isoWhiskerRight
      (descentComparisonIso F hBC f).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (descentToCoalgebraCompPullFunctorIso F hBC w) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (descentComparisonIso F hBC f')

/-- Up to isomorphism, the pullback of coalgebras along `p` does not depend on the chosen squares,
i.e. on `α` and `p'`. Transported from `DescentData.pullFunctorIso`. -/
noncomputable def pullFunctorIso {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) :
    pullFunctor F hBC w ≅ pullFunctor F hBC w' :=
  Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (DescentData.pullFunctorIso (F.comp Adj.forget₁) w w') _)

/-- The components of `pullFunctorIso` are those of `DescentData.pullFunctorIso`. -/
@[simp]
lemma pullFunctorIso_hom_app_hom {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctorIso F hBC w w').hom.app K).hom j =
      ((DescentData.pullFunctorIso (F.comp Adj.forget₁) w w').hom.app
        ((coalgebraToDescent F f).obj K)).hom j := (rfl)

/-- The components of the inverse of `pullFunctorIso` are those of `DescentData.pullFunctorIso`. -/
@[simp]
lemma pullFunctorIso_inv_app_hom {β : ι' → ι} {p'' : ∀ j, X' j ⟶ X (β j)}
    (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p) (K : F.DescentDataAsCoalgebra f) (j : ι') :
    ((pullFunctorIso F hBC w w').inv.app K).hom j =
      ((DescentData.pullFunctorIso (F.comp Adj.forget₁) w w').inv.app
        ((coalgebraToDescent F f).obj K)).hom j := (rfl)

variable (S f) in
/-- Pullback of coalgebras along identities is isomorphic to the identity. Transported from
`DescentData.pullFunctorIdIso`. -/
noncomputable def pullFunctorIdIso :
    pullFunctor F hBC (p := 𝟙 S) (p' := fun _ ↦ 𝟙 _) (f' := f) (w := by simp) ≅
      𝟭 (F.DescentDataAsCoalgebra f) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S) _ ≪≫ Functor.leftUnitor _) ≪≫
    (descentToCoalgebraEquivalence F hBC f).counitIso

/-- The composition of two pullbacks of coalgebras is isomorphic to the pullback along the
composite squares. Transported from `DescentData.pullFunctorCompIso`. -/
noncomputable def pullFunctorCompIso
    {S'' : C} {q : S'' ⟶ S'} {ι'' : Type t''} {X'' : ι'' → C} {f'' : ∀ k, X'' k ⟶ S''}
    {β : ι'' → ι'} {q' : ∀ k, X'' k ⟶ X' (β k)} (w' : ∀ k, q' k ≫ f' (β k) = f'' k ≫ q)
    (r : S'' ⟶ S) {r' : ∀ k, X'' k ⟶ X (α (β k))}
    (hr : q ≫ p = r) (hr' : ∀ k, q' k ≫ p' (β k) = r' k) :
    pullFunctor F hBC w ⋙ pullFunctor F hBC w' ≅
      pullFunctor F hBC (p := r) (α := α ∘ β) (p' := r') (fun k ↦ by
        dsimp
        rw [← hr', Category.assoc, w, reassoc_of% w', hr]) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((descentToCoalgebraEquivalence F hBC f').funInvIdAssoc _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr') _)

include hBC in
/-- Families generating the same sieve have equivalent categories of coalgebras, compatibly with
the canonical functors `toDescentDataAsCoalgebra`. Transported from
`DescentData.exists_equivalence_of_sieve_eq`. -/
lemma exists_equivalence_of_sieve_eq {ι' : Type t'} {X' : ι' → C} (f' : ∀ i', X' i' ⟶ S)
    (h : Sieve.ofArrows _ f = Sieve.ofArrows _ f') :
    ∃ (e : F.DescentDataAsCoalgebra f ≌ F.DescentDataAsCoalgebra f'),
      Nonempty (F.toDescentDataAsCoalgebra f ⋙ e.functor ≅ F.toDescentDataAsCoalgebra f') := by
  obtain ⟨e, ⟨i⟩⟩ := DescentData.exists_equivalence_of_sieve_eq (F.comp Adj.forget₁) f f' h
  refine ⟨(descentToCoalgebraEquivalence F hBC f).symm.trans
    (e.trans (descentToCoalgebraEquivalence F hBC f')), ⟨?_⟩⟩
  rw [Equivalence.trans_functor, Equivalence.trans_functor, Equivalence.symm_functor,
    descentToCoalgebraEquivalence_inverse, descentToCoalgebraEquivalence_functor]
  exact Functor.isoWhiskerRight (descentComparisonIso F hBC f).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((descentToCoalgebraEquivalence F hBC f).funInvIdAssoc _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ descentComparisonIso F hBC f'

end CategoryTheory.Pseudofunctor.DescentDataAsCoalgebra
