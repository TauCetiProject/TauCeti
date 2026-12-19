/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHomComposition

/-!
# Enrichment from represented internal-Hom objects

A supplied family of right adjoints to fixed-object action functors gives an enriched
category. Mathlib composes hom objects in forward order, whereas EGNO composes them in
reverse order. Enrichment over the monoidal opposite records EGNO's convention without
requiring a braiding. The underlying hom objects, identities and compositions are precisely
the represented internal-Hom data.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  (R : M → M ⥤ C) (adj : ∀ m, actionRight C m ⊣ R m)

/-- Represented internal-Hom composition defines enrichment in Mathlib's forward convention
by taking the monoidal opposite of the acting category. -/
noncomputable abbrev internalHomEnrichedCategory : EnrichedCategory Cᴹᵒᵖ M where
  Hom m n := mop ((R m).obj n)
  id m := (internalEndOne (adj m)).mop
  comp m n p := (internalHomComp (adj m) (adj n) p).mop
  id_comp m n := by
    apply MonoidalOpposite.hom_ext
    change (ρ_ ((R m).obj n)).inv ≫ (R m).obj n ◁ internalEndOne (adj m) ≫
      internalHomComp (adj m) (adj m) n = 𝟙 _
    rw [internalHomComp_one_right, Iso.inv_hom_id]
  comp_id m n := by
    apply MonoidalOpposite.hom_ext
    change (λ_ ((R m).obj n)).inv ≫ internalEndOne (adj n) ▷ (R m).obj n ≫
      internalHomComp (adj m) (adj n) n = 𝟙 _
    rw [internalHomComp_one_left, Iso.inv_hom_id]
  assoc m n p q := by
    apply MonoidalOpposite.hom_ext
    change (α_ ((R p).obj q) ((R n).obj p) ((R m).obj n)).hom ≫
      (R p).obj q ◁ internalHomComp (adj m) (adj n) p ≫
        internalHomComp (adj m) (adj p) q =
      internalHomComp (adj n) (adj p) q ▷ (R m).obj n ≫
        internalHomComp (adj m) (adj n) q
    exact (internalHomComp_assoc (adj m) (adj n) (adj p) q).symm

/-- Unmopping the enriched hom object recovers the represented internal-Hom object. -/
@[simp] theorem internalHomEnrichedCategory_Hom_unmop (m n : M) :
    ((internalHomEnrichedCategory R adj).Hom m n).unmop = (R m).obj n := rfl

/-- The enriched identity is the transposed action unitor. -/
@[simp] theorem internalHomEnrichedCategory_id_unmop (m : M) :
    ((internalHomEnrichedCategory R adj).id m).unmop = internalEndOne (adj m) := rfl

/-- Unmopping the enriched composition gives EGNO's reverse-order internal-Hom composition. -/
@[simp] theorem internalHomEnrichedCategory_comp_unmop (m n p : M) :
    ((internalHomEnrichedCategory R adj).comp m n p).unmop =
      internalHomComp (adj m) (adj n) p := rfl

/-- Ordinary morphisms identify with unit-shaped elements of represented internal Homs. -/
noncomputable def internalHomHomEquiv {m n : M} : (m ⟶ n) ≃ (𝟙_ C ⟶ (R m).obj n) :=
  ((λₗ m).symm.homCongr (Iso.refl n)).trans ((adj m).homEquiv _ _)

/-- The ordinary hom equivalence is transposition after the action unitor. -/
theorem internalHomHomEquiv_apply {m n : M} (f : m ⟶ n) :
    internalHomHomEquiv R adj f = (adj m).homEquiv _ _ ((λₗ m).hom ≫ f) := by
  let e : (𝟙_ C ⊙ₗ m ⟶ n) ≃ (𝟙_ C ⟶ (R m).obj n) := (adj m).homEquiv _ _
  change e ((λₗ m).hom ≫ f ≫ 𝟙 n) = e ((λₗ m).hom ≫ f)
  rw [Category.comp_id]

/-- Evaluating an ordinary morphism's internal-Hom element gives that morphism. -/
@[simp] theorem internalHomHomEquiv_eval {m n : M} (f : m ⟶ n) :
    internalHomHomEquiv R adj f ⊵ₗ m ≫ internalHomEval (adj m) n = (λₗ m).hom ≫ f := by
  rw [internalHomHomEquiv_apply, internalHomEval_eq_counit_app]
  exact ((adj m).homEquiv _ _).symm_apply_apply _

/-- The ordinary identity identifies with the enriched identity. -/
@[simp] theorem internalHomHomEquiv_id (m : M) :
    internalHomHomEquiv R adj (𝟙 m) = internalEndOne (adj m) := by
  apply ((adj m).homEquiv _ m).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomHomEquiv R adj (𝟙 m) ⊵ₗ m ≫ internalHomEval (adj m) m =
    internalEndOne (adj m) ⊵ₗ m ≫ internalHomEval (adj m) m
  rw [internalHomHomEquiv_eval, internalHomEval_self, internalEndOne_eval, Category.comp_id]

/-- Ordinary composition identifies with internal-Hom composition in EGNO's order. -/
theorem internalHomHomEquiv_comp {m n p : M} (f : m ⟶ n) (g : n ⟶ p) :
    internalHomHomEquiv R adj (f ≫ g) = (ρ_ (𝟙_ C)).inv ≫
      (internalHomHomEquiv R adj g ⊗ₘ internalHomHomEquiv R adj f) ≫
        internalHomComp (adj m) (adj n) p := by
  apply ((adj m).homEquiv _ p).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  change internalHomHomEquiv R adj (f ≫ g) ⊵ₗ m ≫ internalHomEval (adj m) p =
    ((ρ_ (𝟙_ C)).inv ≫
      (internalHomHomEquiv R adj g ⊗ₘ internalHomHomEquiv R adj f) ≫
        internalHomComp (adj m) (adj n) p) ⊵ₗ m ≫ internalHomEval (adj m) p
  simp only [internalHomHomEquiv_eval, comp_actionHomLeft, Category.assoc,
    internalHomComp_eval, tensorHom_def', whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, ← actionHomRight_comp_assoc,
    internalHomHomEquiv_eval, internalHomHomEquiv_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [← rightUnitor_actionHom_assoc, ← comp_actionHomLeft_assoc, Iso.inv_hom_id,
    id_actionHomLeft, Category.id_comp, actionUnitIso_hom_naturality]
  rw [actionHomRight_comp, Category.assoc, actionUnitIso_hom_naturality]

/-- The enrichment identifies the original category's morphisms, identities and composition
with unit-shaped enriched elements. No rigidity or braiding is required. -/
noncomputable abbrev internalHomEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory Cᴹᵒᵖ M where
  toEnrichedCategory := internalHomEnrichedCategory R adj
  homEquiv := (internalHomHomEquiv R adj).trans
    { toFun := fun f => f.mop
      invFun := fun f => f.unmop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_id m := by
    apply MonoidalOpposite.hom_ext
    change internalHomHomEquiv R adj (𝟙 m) = internalEndOne (adj m)
    exact internalHomHomEquiv_id R adj m
  homEquiv_comp f g := by
    apply MonoidalOpposite.hom_ext
    change internalHomHomEquiv R adj (f ≫ g) = (ρ_ (𝟙_ C)).inv ≫
      (internalHomHomEquiv R adj g ⊗ₘ internalHomHomEquiv R adj f) ≫
        internalHomComp _ _ _
    exact internalHomHomEquiv_comp R adj f g

/-- Unmopping the ordinary enriched hom equivalence gives the represented transpose. -/
@[simp] theorem internalHomEnrichedOrdinaryCategory_homEquiv_unmop {m n : M} (f : m ⟶ n) :
    ((internalHomEnrichedOrdinaryCategory R adj).homEquiv f).unmop =
      internalHomHomEquiv R adj f := rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
