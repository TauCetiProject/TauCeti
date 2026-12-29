/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# The pasting law on the left for site-level 2-fibre products

The pasting law `twoFiberProduct.pullbackRightPullbackFst` identifies `K ×_F (F ×_H G)` with
`K ×_H G`. This file gives the version for the other leg, which identifies `(F ×_H G) ×_G K` with
`F ×_H K`, compatibly with the projections to `F` and to `K` and with the structure `2`-cells.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSnd`: the comparison
  `(F ×_H G) ×_G K ⟶ F ×_H K`, whose components are equivalences.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndCompFst`,
  `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndCompSnd`: its compatibility with the
  projections to `F` and to `K`.
* `TauCeti.Stack.twoFiberProduct.pullbackLeftPullbackSndSquareIso`,
  `TauCeti.Stack.twoFiberProduct.whiskerLeft_pullbackLeftPullbackSnd_iso_hom`: the pasted `2`-cell,
  and its identification with the structure `2`-cell restricted along the comparison.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

variable (α : F ⟶ H) (β : G ⟶ H) (γ : K ⟶ G)

/-- The `2`-cell `(fst ≫ fst) ≫ α ≅ snd ≫ γ ≫ β` of the outer square obtained by pasting the
`2`-cells of `twoFiberProduct α β` and `twoFiberProduct (snd α β) γ`. -/
def pullbackLeftPullbackSndSquareIso :
    (fst (snd α β) γ ≫ fst α β) ≫ α ≅ snd (snd α β) γ ≫ γ ≫ β :=
  α_ _ _ _ ≪≫ whiskerLeftIso (fst (snd α β) γ) (iso α β) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (iso (snd α β) γ) β ≪≫ α_ _ _ _

/-- The component of `pullbackLeftPullbackSndSquareIso` at an object `k = ((x, y, e), t, e')` is
`e ≫ β e'`. -/
@[simp]
lemma pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct (snd α β) γ).obj X) :
    ((pullbackLeftPullbackSndSquareIso α β γ).hom.as.app X).toNatTrans.app k =
      k.fst.iso.hom ≫ (β.app X).toFunctor.map k.iso.hom := by
  -- The associators of `Cat` have identity components, at objects which agree only definitionally.
  change 𝟙 _ ≫ k.fst.iso.hom ≫ 𝟙 _ ≫ (β.app X).toFunctor.map k.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The pasting law on the left.** The comparison `(F ×_H G) ×_G K ⟶ F ×_H K`, induced by the
pasted `2`-cell `pullbackLeftPullbackSndSquareIso`. Its components are equivalences
(`isEquivalence_pullbackLeftPullbackSnd_app`). -/
def pullbackLeftPullbackSnd : twoFiberProduct (snd α β) γ ⟶ twoFiberProduct α (γ ≫ β) :=
  lift α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The first projection after the pasting comparison `pullbackLeftPullbackSnd` is the composite of
the first projections `twoFiberProduct (snd α β) γ ⟶ twoFiberProduct α β ⟶ F`. -/
def pullbackLeftPullbackSndCompFst :
    pullbackLeftPullbackSnd α β γ ≫ fst α (γ ≫ β) ≅ fst (snd α β) γ ≫ fst α β :=
  liftCompFst α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The second projection after the pasting comparison `pullbackLeftPullbackSnd` is the second
projection. -/
def pullbackLeftPullbackSndCompSnd :
    pullbackLeftPullbackSnd α β γ ≫ snd α (γ ≫ β) ≅ snd (snd α β) γ :=
  liftCompSnd α (γ ≫ β) _ _ (pullbackLeftPullbackSndSquareIso α β γ)

/-- The structure `2`-cell restricted along `pullbackLeftPullbackSnd` is the pasted `2`-cell
`pullbackLeftPullbackSndSquareIso`, up to the identifications of the projections. -/
lemma whiskerLeft_pullbackLeftPullbackSnd_iso_hom :
    pullbackLeftPullbackSnd α β γ ◁ (iso α (γ ≫ β)).hom =
      (α_ _ _ _).inv ≫ (pullbackLeftPullbackSndCompFst α β γ).hom ▷ α ≫
        (pullbackLeftPullbackSndSquareIso α β γ).hom ≫
          (pullbackLeftPullbackSndCompSnd α β γ).inv ▷ (γ ≫ β) ≫ (α_ _ _ _).hom :=
  whiskerLeft_lift_iso_hom _ _ _ _ _

/-- The square on the first factor in the proof that `pullbackLeftPullbackSnd` is full: if `s`
commutes with `i ≫ T e` and `i' ≫ T e'` over `c`, then it commutes with `i` and `i'` over the
conjugate of `c` by `e` and `e'`. -/
private lemma comp_eq_comp_map_of_comp_map_eq {A B : Type*} [Category* A] [Category* B] (T : A ⥤ B)
    {y y' z z' : A} (e : y ≅ z) (e' : y' ≅ z') (c : z ⟶ z') {p p' : B} (s : p ⟶ p')
    (i : p ⟶ T.obj y) (i' : p' ⟶ T.obj y')
    (h : s ≫ i' ≫ T.map e'.hom = (i ≫ T.map e.hom) ≫ T.map c) :
    s ≫ i' = i ≫ T.map (e.hom ≫ c ≫ e'.inv) := by
  rw [← cancel_mono (T.map e'.hom), Category.assoc, h]
  simp [← Functor.map_comp]

instance isEquivalence_pullbackLeftPullbackSnd_app (X : LocallyDiscrete Cᵒᵖ) :
    ((pullbackLeftPullbackSnd α β γ).app X).toFunctor.IsEquivalence where
  -- An object `k = ((x, y, e), t, e')` goes to `(x, t, e ≫ β e')`, and `e' : y ≅ γ t` recovers `y`.
  -- The fibers are categorical pullbacks only definitionally, so the squares are stated for the
  -- components and glued by unification.
  faithful.map_injective {k l} φ χ h := by
    have h₂ : φ.snd = χ.snd := congrArg (·.snd) h
    have hφ : φ.fst.snd ≫ l.iso.hom = k.iso.hom ≫ (γ.app X).toFunctor.map φ.snd := φ.w
    have hχ : χ.fst.snd ≫ l.iso.hom = k.iso.hom ≫ (γ.app X).toFunctor.map χ.snd := χ.w
    rw [← h₂, ← hφ] at hχ
    exact CategoricalPullback.hom_ext (CategoricalPullback.hom_ext (congrArg (·.fst) h)
      ((cancel_mono l.iso.hom).1 hχ.symm)) h₂
  full.map_surjective {k l} φ := by
    have hk := pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app α β γ X k
    have hl := pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app α β γ X l
    have hφ := (congrArg (_ ≫ ·) hl.symm).trans (φ.w.trans (congrArg (· ≫ _) hk))
    exact ⟨⟨⟨φ.fst, k.iso.hom ≫ (γ.app X).toFunctor.map φ.snd ≫ l.iso.inv,
      comp_eq_comp_map_of_comp_map_eq (β.app X).toFunctor k.iso l.iso _ _ _ _ hφ⟩, φ.snd,
      (Category.assoc _ _ _).trans (congrArg (k.iso.hom ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) l.iso.inv_hom_id).trans (Category.comp_id _))))⟩, rfl⟩
  essSurj.mem_essImage y := by
    let k : (twoFiberProduct (snd α β) γ).obj X :=
      ⟨⟨y.fst, (γ.app X).toFunctor.obj y.snd, y.iso⟩, y.snd, Iso.refl _⟩
    have hk : ((pullbackLeftPullbackSndSquareIso α β γ).hom.as.app X).toNatTrans.app k =
        y.iso.hom :=
      (pullbackLeftPullbackSndSquareIso_hom_as_app_toNatTrans_app α β γ X k).trans
        ((congrArg (y.iso.hom ≫ ·) ((β.app X).toFunctor.map_id _)).trans (Category.comp_id _))
    refine ⟨k, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    exact ((congrArg (· ≫ y.iso.hom) ((α.app X).toFunctor.map_id y.fst)).trans
      (Category.id_comp _)).trans (hk.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (Functor.map_id ((γ.app X).toFunctor ⋙ (β.app X).toFunctor)
          y.snd).symm)))

end TauCeti.Stack.twoFiberProduct
