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

/-- The components of `toDescentDataAsCoalgebraCompPullFunctorIso` are those of Mathlib's
`DescentData.toDescentDataCompPullFunctorIso`. -/
@[simp]
lemma toDescentDataAsCoalgebraCompPullFunctorIso_hom_app_hom (M : (F.obj (.mk (op S))).obj)
    (j : ι') : ((toDescentDataAsCoalgebraCompPullFunctorIso F hBC w).hom.app M).hom j =
      ((DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w).hom.app M).hom j := by
  dsimp [toDescentDataAsCoalgebraCompPullFunctorIso]
  erw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, pullFunctor_map_hom,
    descentComparisonIso_inv_app_hom, Functor.map_id, Category.id_comp,
    Functor.associator_hom_app, id_hom, Category.id_comp, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, descentToCoalgebraCompPullFunctorIso_hom_app_hom, Category.id_comp,
    Category.id_comp, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    comp_hom, comp_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    descentToCoalgebra_map_hom, Functor.associator_hom_app, id_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, descentComparisonIso_hom, descentComparison_app_hom,
    Category.comp_id, Category.comp_id]

/-- The components of the inverse of `toDescentDataAsCoalgebraCompPullFunctorIso` are those of
Mathlib's `DescentData.toDescentDataCompPullFunctorIso`. -/
@[simp]
lemma toDescentDataAsCoalgebraCompPullFunctorIso_inv_app_hom (M : (F.obj (.mk (op S))).obj)
    (j : ι') : ((toDescentDataAsCoalgebraCompPullFunctorIso F hBC w).inv.app M).hom j =
      ((DescentData.toDescentDataCompPullFunctorIso (F.comp Adj.forget₁) w).inv.app M).hom j := by
  dsimp [toDescentDataAsCoalgebraCompPullFunctorIso]
  erw [Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app, comp_hom, comp_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, descentComparisonIso_inv_app_hom,
    Category.id_comp, Functor.associator_inv_app, id_hom, Category.id_comp,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, descentToCoalgebra_map_hom,
    Functor.associator_hom_app, id_hom, Category.comp_id, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, descentToCoalgebraCompPullFunctorIso_inv_app_hom, Category.comp_id,
    Category.comp_id, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, Iso.symm_inv, pullFunctor_map_hom, descentComparisonIso_hom,
    descentComparison_app_hom, Functor.map_id, Category.comp_id]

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

/-- An isomorphism `e` from a descent datum `D` to the descent datum of a coalgebra `K` gives an
isomorphism from the coalgebra of `D` to `K` with the same components. -/
noncomputable def descentToCoalgebraObjIsoOfIso {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) :
    (descentToCoalgebra F hBC f₀).obj D ≅ K :=
  DescentDataAsCoalgebra.isoMk (fun i ↦
    { hom := e.hom.hom i
      inv := e.inv.hom i
      hom_inv_id := by
        have h := congrArg (fun φ ↦ DescentData.Hom.hom φ i) e.hom_inv_id
        simp only [DescentData.comp_hom, DescentData.id_hom] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun φ ↦ DescentData.Hom.hom φ i) e.inv_hom_id
        simp only [DescentData.comp_hom, DescentData.id_hom] at h
        exact h }) fun i j ↦ by
    have h := descentCoalgebraHom_naturality F hBC f₀ e.hom i j
    rw [descentCoalgebraHom_coalgebraToDescent_obj] at h
    exact h

@[simp]
lemma descentToCoalgebraObjIsoOfIso_hom_hom {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) (i : ι₀) :
    (descentToCoalgebraObjIsoOfIso F hBC e).hom.hom i = e.hom.hom i := (rfl)

@[simp]
lemma descentToCoalgebraObjIsoOfIso_inv_hom {ι₀ : Type*} {S₀ : C}
    {X₀ : ι₀ → C} {f₀ : ∀ i, X₀ i ⟶ S₀} {D : (F.comp Adj.forget₁).DescentData f₀}
    {K : F.DescentDataAsCoalgebra f₀} (e : D ≅ (coalgebraToDescent F f₀).obj K) (i : ι₀) :
    (descentToCoalgebraObjIsoOfIso F hBC e).inv.hom i = e.inv.hom i := (rfl)

variable (S f) in
/-- Pullback of coalgebras along identities is isomorphic to the identity. Transported from
`DescentData.pullFunctorIdIso`, whose components it has. -/
noncomputable def pullFunctorIdIso :
    pullFunctor F hBC (p := 𝟙 S) (p' := fun _ ↦ 𝟙 _) (f' := f) (w := by simp) ≅
      𝟭 (F.DescentDataAsCoalgebra f) :=
  NatIso.ofComponents
    (fun K ↦ descentToCoalgebraObjIsoOfIso F hBC
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).app ((coalgebraToDescent F f).obj K)))
    fun φ ↦ by
      ext i
      exact congrArg (fun ψ ↦ ψ.hom i)
        ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).hom.naturality
          ((coalgebraToDescent F f).map φ))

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

/-- The components of `pullFunctorIdIso` are those of `DescentData.pullFunctorIdIso`. -/
@[simp]
lemma pullFunctorIdIso_hom_app_hom (K : F.DescentDataAsCoalgebra f) (i : ι) :
    ((pullFunctorIdIso F hBC S f).hom.app K).hom i =
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).hom.app
        ((coalgebraToDescent F f).obj K)).hom i := (rfl)

/-- The components of the inverse of `pullFunctorIdIso` are those of
`DescentData.pullFunctorIdIso`. -/
@[simp]
lemma pullFunctorIdIso_inv_app_hom (K : F.DescentDataAsCoalgebra f) (i : ι) :
    ((pullFunctorIdIso F hBC S f).inv.app K).hom i =
      ((DescentData.pullFunctorIdIso (F.comp Adj.forget₁) S).inv.app
        ((coalgebraToDescent F f).obj K)).hom i := (rfl)

section

variable {S'' : C} {q : S'' ⟶ S'} {ι'' : Type t''} {X'' : ι'' → C} {f'' : ∀ k, X'' k ⟶ S''}
  {β : ι'' → ι'} {q' : ∀ k, X'' k ⟶ X' (β k)} (w' : ∀ k, q' k ≫ f' (β k) = f'' k ≫ q)
  (r : S'' ⟶ S) {r' : ∀ k, X'' k ⟶ X (α (β k))}
  (hr : q ≫ p = r) (hr' : ∀ k, q' k ≫ p' (β k) = r' k)

/-- The components of `pullFunctorCompIso` are those of `DescentData.pullFunctorCompIso`. -/
@[simp]
lemma pullFunctorCompIso_hom_app_hom (K : F.DescentDataAsCoalgebra f) (k : ι'') :
    ((pullFunctorCompIso F hBC w w' r hr hr').hom.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').hom.app
        ((coalgebraToDescent F f).obj K)).hom k := by
  dsimp [pullFunctorCompIso]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, comp_hom, comp_hom, comp_hom,
    comp_hom]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Iso.symm_hom, Functor.isoWhiskerRight_hom, id_hom]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Iso.trans_hom, NatTrans.comp_app,
    comp_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
    Functor.leftUnitor_hom_app, NatTrans.comp_app, comp_hom, Functor.whiskerLeft_app,
    Functor.associator_inv_app, id_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    descentToCoalgebra_map_hom, DescentData.pullFunctor_map_hom,
    descentToCoalgebraEquivalence_unitIso_inv_app_hom, Functor.map_id, Category.comp_id,
    Category.id_comp, Category.id_comp, descentToCoalgebra_map_hom]

/-- The components of the inverse of `pullFunctorCompIso` are those of
`DescentData.pullFunctorCompIso`. -/
@[simp]
lemma pullFunctorCompIso_inv_app_hom (K : F.DescentDataAsCoalgebra f) (k : ι'') :
    ((pullFunctorCompIso F hBC w w' r hr hr').inv.app K).hom k =
      ((DescentData.pullFunctorCompIso (F.comp Adj.forget₁) w w' r hr hr').inv.app
        ((coalgebraToDescent F f).obj K)).hom k := by
  dsimp [pullFunctorCompIso]
  erw [Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app,
    NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, comp_hom, comp_hom, comp_hom,
    comp_hom]
  simp only [Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Iso.symm_inv, Functor.isoWhiskerRight_inv, id_hom]
  erw [Category.comp_id, Category.comp_id, Functor.whiskerRight_app, descentToCoalgebra_map_hom,
    Category.comp_id, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Equivalence.funInvIdAssoc_inv_app, Functor.comp_map, descentToCoalgebra_map_hom,
    DescentData.pullFunctor_map_hom, descentToCoalgebraEquivalence_unitIso_hom_app_hom,
    Functor.map_id, Category.comp_id]

end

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
