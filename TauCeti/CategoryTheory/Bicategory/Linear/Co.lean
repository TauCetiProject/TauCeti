/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Co
public import TauCeti.CategoryTheory.Bicategory.Linear.Basic

/-!
# The 2-cell dual of a locally linear bicategory

The 2-cell dual `TauCeti.Bicategory.Co B` of a bicategory, which reverses the `2`-morphisms, has
the opposite hom-categories; with their opposite preadditive and linear structures it is locally
preadditive, respectively locally linear, whenever `B` is.

## Main results

* `TauCeti.Bicategory.Co.instLocallyPreadditive`, `TauCeti.Bicategory.Co.instLocallyLinear`:
  the 2-cell dual of a locally linear bicategory is locally linear.

## References

* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, Math. Ann. **364** (2016),
  §2: the `2`-category `𝒞^opp` obtained by reversing `2`-morphisms.
-/

@[expose] public section

universe w' w v u

namespace TauCeti.Bicategory.Co

open CategoryTheory Bicategory Opposite

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The hom-categories of the 2-cell dual are the opposite preadditive categories. -/
instance instPreadditiveHom (a b : Co B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (a.unco ⟶ b.unco)ᵒᵖ)

@[simp]
lemma unop_zero₂ {a b : Co B} {f g : a ⟶ b} : (0 : f ⟶ g).unop = 0 :=
  rfl

@[simp]
lemma unop_add₂ {a b : Co B} {f g : a ⟶ b} (η θ : f ⟶ g) : (η + θ).unop = η.unop + θ.unop :=
  rfl

@[simp]
lemma unop_neg₂ {a b : Co B} {f g : a ⟶ b} (η : f ⟶ g) : (-η).unop = -η.unop :=
  rfl

@[simp]
lemma unop_sub₂ {a b : Co B} {f g : a ⟶ b} (η θ : f ⟶ g) : (η - θ).unop = η.unop - θ.unop :=
  rfl

@[simp]
lemma unop_sum₂ {a b : Co B} {f g : a ⟶ b} {ι : Type*} (s : Finset ι) (η : ι → (f ⟶ g)) :
    (∑ i ∈ s, η i).unop = ∑ i ∈ s, (η i).unop :=
  unop_sum _ _ s η

/-- The 2-cell dual of a locally preadditive bicategory is locally preadditive. -/
instance instLocallyPreadditive [LocallyPreadditive B] : LocallyPreadditive (Co B) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp
  add_whiskerRight := by intros; ext; simp

variable {R : Type w'} [Semiring R] [∀ a b : B, Linear R (a ⟶ b)]

/-- The hom-categories of the 2-cell dual are the opposite `R`-linear categories. -/
instance instLinearHom (a b : Co B) : Linear R (a ⟶ b) :=
  inferInstanceAs (Linear R (a.unco ⟶ b.unco)ᵒᵖ)

@[simp]
lemma unop_smul₂ {a b : Co B} {f g : a ⟶ b} (r : R) (η : f ⟶ g) : (r • η).unop = r • η.unop :=
  rfl

/-- The 2-cell dual of a locally `R`-linear bicategory is locally `R`-linear. -/
instance instLocallyLinear [LocallyPreadditive B] [LocallyLinear R B] :
    LocallyLinear R (Co B) where
  whiskerLeft_smul := by intros; ext; simp
  smul_whiskerRight := by intros; ext; simp

end TauCeti.Bicategory.Co
