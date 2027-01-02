/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Action.Preadditive

/-!
# The additive and linear structure of equivariant objects

Let a monoid `H` act on a preadditive category `C` by additive functors `T_h = h ⊙ₗ -`. A morphism
of equivariant objects is a morphism `f` of `C` with `T_h f ≫ φ_h = φ_h ≫ f` for every `h`. Since
each `T_h` is additive, this condition is stable under sums and negatives, so the category
`TauCeti.EquivariantObject H C` of equivariant objects is preadditive, with the operations computed
on underlying morphisms. If `C` is linear over a semiring `R` and each `T_h` is `R`-linear, the
condition is also stable under scalar multiples, and `TauCeti.EquivariantObject H C` is `R`-linear.
The forgetful functor is then additive and `R`-linear.

For a tensor action on a monoidal preadditive (or monoidal `R`-linear) category, the tensor product
of equivariant objects is computed on underlying objects, so the monoidal category of equivariant
objects is again monoidal preadditive (or monoidal `R`-linear).

This is the linear structure of the equivariantization `C^G` of a tensor category with an action
of a group `G`.

## Main declarations

* `TauCeti.EquivariantObject.instPreadditive` and `TauCeti.EquivariantObject.instLinear`: the
  preadditive and `R`-linear structures, computed by `TauCeti.EquivariantObject.add_hom`,
  `TauCeti.EquivariantObject.hom_smul` and their relatives.
* `TauCeti.EquivariantObject.instAdditiveForget` and `TauCeti.EquivariantObject.instLinearForget`:
  the forgetful functor is additive and linear.
* `TauCeti.EquivariantObject.instMonoidalPreadditive` and
  `TauCeti.EquivariantObject.instMonoidalLinear`: compatibility with the tensor product.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7 and §4.15.
* The construction follows the additive structure on the Drinfeld centre in
  `TauCeti.CategoryTheory.Monoidal.Center.Preadditive`.
-/

public section

namespace TauCeti.EquivariantObject

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalLeftAction (Discrete H) C]

section Preadditive

variable [Preadditive C] [∀ c : Discrete H, (actionLeft C c).Additive]
  {X Y : EquivariantObject H C}

instance instZeroHom : Zero (X ⟶ Y) where
  zero := { hom := 0 }

instance instAddHom : Add (X ⟶ Y) where
  add f g := { hom := f.hom + g.hom }

instance instNegHom : Neg (X ⟶ Y) where
  neg f := { hom := -f.hom }

instance instSubHom : Sub (X ⟶ Y) where
  sub f g := { hom := f.hom - g.hom }

instance instSMulNatHom : SMul ℕ (X ⟶ Y) where
  smul n f := { hom := n • f.hom }

instance instSMulIntHom : SMul ℤ (X ⟶ Y) where
  smul n f := { hom := n • f.hom }

@[simp] lemma zero_hom : (0 : X ⟶ Y).hom = 0 := (rfl)
@[simp] lemma add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := (rfl)
@[simp] lemma neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := (rfl)
@[simp] lemma sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := (rfl)
lemma nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)
lemma zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

/-- If a monoid acts on a preadditive category by additive functors, its equivariant objects form
a preadditive category, with the additive structure computed on underlying morphisms. -/
instance instPreadditive : Preadditive (EquivariantObject H C) where
  homGroup _ _ := (forget H C).map_injective.addCommGroup _ zero_hom add_hom neg_hom sub_hom
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := by ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by ext; exact Preadditive.comp_add _ _ _ _ _ _

/-- The forgetful functor from equivariant objects is additive. -/
instance instAdditiveForget : (forget H C).Additive where

@[simp]
lemma sum_hom {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (forget H C).map_sum f s

end Preadditive

section Linear

variable [Preadditive C] [∀ c : Discrete H, (actionLeft C c).Additive] (R : Type*) [Semiring R]
  [Linear R C] [∀ c : Discrete H, (actionLeft C c).Linear R]

/-- If a monoid acts on an `R`-linear category by `R`-linear functors, its equivariant objects form
an `R`-linear category, with scalar multiplication computed on underlying morphisms. -/
instance instLinear : Linear R (EquivariantObject H C) where
  homModule X Y :=
    { smul r f := { hom := r • f.hom }
      one_smul _ := by ext; exact one_smul _ _
      mul_smul _ _ _ := by ext; exact mul_smul _ _ _
      smul_zero _ := by ext; exact smul_zero _
      smul_add _ _ _ := by ext; exact smul_add _ _ _
      add_smul _ _ _ := by ext; exact add_smul _ _ _
      zero_smul _ := by ext; exact zero_smul _ _ }
  smul_comp _ _ _ _ _ _ := by ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := by ext; exact Linear.comp_smul _ _ _ _ _ _

variable {R}

/-- Scalar multiplication is computed on underlying morphisms. -/
@[simp]
lemma hom_smul {X Y : EquivariantObject H C} (r : R) (f : X ⟶ Y) : (r • f).hom = r • f.hom :=
  (rfl)

variable (H C)

/-- The forgetful functor from equivariant objects is `R`-linear. -/
instance instLinearForget : (forget H C).Linear R where

end Linear

section Monoidal

variable [MonoidalCategory C] [TensorAction (Discrete H) C] [Preadditive C]
  [∀ c : Discrete H, (actionLeft C c).Additive]

/-- For a tensor action on a monoidal preadditive category, the monoidal category of equivariant
objects is monoidal preadditive. -/
instance instMonoidalPreadditive [MonoidalPreadditive C] :
    MonoidalPreadditive (EquivariantObject H C) :=
  monoidalPreadditive_of_faithful (forget H C)

/-- For a tensor action on a monoidal `R`-linear category by `R`-linear functors, the monoidal
category of equivariant objects is monoidal `R`-linear. -/
instance instMonoidalLinear [MonoidalPreadditive C] (R : Type*) [Semiring R] [Linear R C]
    [MonoidalLinear R C] [∀ c : Discrete H, (actionLeft C c).Linear R] :
    MonoidalLinear R (EquivariantObject H C) :=
  MonoidalLinear.ofFaithful R (forget H C)

end Monoidal

end TauCeti.EquivariantObject
