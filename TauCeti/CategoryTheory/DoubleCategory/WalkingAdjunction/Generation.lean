/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Generators of the walking adjunction's hom-categories

Each hom-category is generated under ordinary composition by units and counits
whiskered on both sides by paths. Unlike induction on the presentation's syntax,
this generation theorem requires no closure under whiskering: all whiskering is
absorbed into the two paths surrounding a single generating cell. It therefore
allows properties of a single hom-category to be checked on unit insertions and
counit deletions, as needed to compare that category with its finite-ordinal model.

The statements retain equality transport along boundary paths. The paths themselves
remain free; reassociation and identities are handled by Mathlib's strict bicategory
coherence and morphism-property transport API.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory

/-- The elementary cells in a fixed hom-category: insert one unit or delete one
counit, with arbitrary free paths before and after it. -/
inductive HomGenerator (a b : WalkingAdjunction) : MorphismProperty (a ⟶ b)
  | unit (l : a ⟶ plus) (r : plus ⟶ b) :
      HomGenerator a b ((l ◁ WalkingAdjunction.unit) ▷ r)
  | counit (l : a ⟶ minus) (r : minus ⟶ b) :
      HomGenerator a b ((l ◁ WalkingAdjunction.counit) ▷ r)

/-- Elementary unit insertions in a fixed hom-category, with arbitrary free paths before and
after `WalkingAdjunction.unit`. -/
inductive UnitGenerator (a b : WalkingAdjunction) : MorphismProperty (a ⟶ b)
  | unit (l : a ⟶ plus) (r : plus ⟶ b) :
      UnitGenerator a b ((l ◁ WalkingAdjunction.unit) ▷ r)

/-- Elementary counit deletions in a fixed hom-category, with arbitrary free paths before and
after `WalkingAdjunction.counit`. -/
inductive CounitGenerator (a b : WalkingAdjunction) : MorphismProperty (a ⟶ b)
  | counit (l : a ⟶ minus) (r : minus ⟶ b) :
      CounitGenerator a b ((l ◁ WalkingAdjunction.counit) ▷ r)

/-- Every elementary generator in `(a ⟶ b)` is either a doubly whiskered unit or a doubly
whiskered counit. -/
theorem homGenerator_eq_sup (a b : WalkingAdjunction) :
    HomGenerator a b = UnitGenerator a b ⊔ CounitGenerator a b := by
  ext p q α
  constructor
  · rintro (⟨l, r⟩ | ⟨l, r⟩)
    · exact Or.inl (.unit l r)
    · exact Or.inr (.counit l r)
  · rintro (⟨l, r⟩ | ⟨l, r⟩)
    · exact .unit l r
    · exact .counit l r

/-- Doubly whiskered units are elementary generators. -/
theorem unitGenerator_le_homGenerator (a b : WalkingAdjunction) :
    UnitGenerator a b ≤ HomGenerator a b := by
  rw [homGenerator_eq_sup]
  exact le_sup_left

/-- Doubly whiskered counits are elementary generators. -/
theorem counitGenerator_le_homGenerator (a b : WalkingAdjunction) :
    CounitGenerator a b ≤ HomGenerator a b := by
  rw [homGenerator_eq_sup]
  exact le_sup_right

end TauCeti.WalkingAdjunction

namespace CategoryTheory.MorphismProperty

open Bicategory TauCeti TauCeti.WalkingAdjunction

variable {a b : WalkingAdjunction}

private theorem whiskered_mem (W : MorphismProperty (a ⟶ b)) [W.IsMultiplicative]
    (hη : ∀ (l : a ⟶ plus) (r : plus ⟶ b), W ((l ◁ unit) ▷ r))
    (hε : ∀ (l : a ⟶ minus) (r : minus ⟶ b), W ((l ◁ counit) ▷ r))
    {c d : WalkingAdjunction} {p q : c ⟶ d} (α : p ⟶ q)
    (l : a ⟶ c) (r : d ⟶ b) : W ((l ◁ α) ▷ r) := by
  induction α using cell_induction with
  | id p => simpa only [whiskerLeft_id, id_whiskerRight] using W.id_mem ((l ≫ p) ≫ r)
  | unit => exact hη l r
  | counit => exact hε l r
  | comp α β hα hβ =>
      simpa only [whiskerLeft_comp, comp_whiskerRight] using
        W.comp_mem _ _ (hα l r) (hβ l r)
  | whiskerLeft p α ih =>
      apply W.of_eq (ih (l ≫ p) r)
        (congrArg (fun t ↦ t ≫ r) (Strict.assoc l p _))
        (congrArg (fun t ↦ t ≫ r) (Strict.assoc l p _))
      simp only [comp_whiskerLeft_symm, comp_whiskerRight,
        Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_whiskerRight]
  | whiskerRight α p ih =>
      apply W.of_eq (ih l (p ≫ r))
        ((Strict.assoc _ p r).symm.trans
          (congrArg (fun t ↦ t ≫ r) (Strict.assoc l _ p)))
        ((Strict.assoc _ p r).symm.trans
          (congrArg (fun t ↦ t ≫ r) (Strict.assoc l _ p)))
      simp only [whisker_assoc_symm, comp_whiskerRight, whiskerRight_comp_symm,
        Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_whiskerRight,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- A multiplicative property of one hom-category holds everywhere if it holds on
all the whiskered units and counits. No whiskering closure of the property is needed. -/
theorem eq_top_of_walkingAdjunction_generators (W : MorphismProperty (a ⟶ b))
    [W.IsMultiplicative]
    (hη : ∀ (l : a ⟶ plus) (r : plus ⟶ b), W ((l ◁ unit) ▷ r))
    (hε : ∀ (l : a ⟶ minus) (r : minus ⟶ b), W ((l ◁ counit) ▷ r)) : W = ⊤ := by
  apply top_unique
  intro p q α _
  apply W.of_eq (whiskered_mem W hη hε α (𝟙 a) (𝟙 b))
    ((Strict.comp_id _).trans (Strict.id_comp p))
    ((Strict.comp_id _).trans (Strict.id_comp q))
  simp only [id_whiskerLeft, whiskerRight_id,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

end CategoryTheory.MorphismProperty

namespace TauCeti.WalkingAdjunction

open CategoryTheory

/-- Every cell in any of the four hom-categories is a finite composite of
whiskered units and counits, allowing the empty composite and boundary transport. -/
@[simp]
theorem homGenerator_multiplicativeClosure (a b : WalkingAdjunction) :
    (HomGenerator a b).multiplicativeClosure = ⊤ := by
  apply MorphismProperty.eq_top_of_walkingAdjunction_generators
  · intro l r
    exact .of _ (.unit l r)
  · intro l r
    exact .of _ (.counit l r)

end TauCeti.WalkingAdjunction
