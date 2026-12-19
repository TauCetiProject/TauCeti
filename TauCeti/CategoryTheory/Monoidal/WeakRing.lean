/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SplitMono

/-!
# Weak rings in a monoidal category

A weak ring has a multiplication with a left unit. In the stable homotopy category this
is the weak ring of Carmeli, Schlank and Yanovski, *Ambidexterity in Chromatic Homotopy
Theory*, Definition 5.1.4. The tensor product construction follows Mathlib's
`CategoryTheory.MonObj.Mon_tensor_one_mul` and uses only the left unit laws.

For a weak ring `R`, vanishing of `X ⊗ R` can be tested on the unit after tensoring with
`X`. Thus a nilpotence theorem detecting maps out of the tensor unit can detect zero
weak rings, as in Theorem 5.1.14 of the same paper. The relevant powers are tensor
powers of a morphism, so no associativity of the multiplication is needed.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A multiplication on `R` with a specified left unit. No right unit law or
associativity is imposed. -/
@[ext]
structure WeakRing (R : C) where
  /-- The unit map. -/
  one : 𝟙_ C ⟶ R
  /-- The multiplication. -/
  mul : R ⊗ R ⟶ R
  /-- Multiplying by the unit on the left acts as the identity. -/
  one_mul : one ▷ R ≫ mul = (λ_ R).hom

namespace WeakRing

attribute [reassoc (attr := simp)] one_mul

variable {R S : C}

/-- Forget the associativity and right unit laws of a monoid object. -/
def ofMonObj (R : C) [MonObj R] : WeakRing R where
  one := MonObj.one
  mul := MonObj.mul
  one_mul := MonObj.one_mul R

/-- The underlying weak ring retains the unit of the monoid object. -/
@[simp]
theorem ofMonObj_one (R : C) [MonObj R] : (ofMonObj R).one = MonObj.one :=
  (rfl)

/-- The underlying weak ring retains the multiplication of the monoid object. -/
@[simp]
theorem ofMonObj_mul (R : C) [MonObj R] : (ofMonObj R).mul = MonObj.mul :=
  (rfl)

-- The left unit proof adapts CategoryTheory.MonObj.Mon_tensor_one_mul from
-- Mathlib/CategoryTheory/Monoidal/Mon.lean at b19a33db3379b26e9dd8e640ee93c4f0548fca0a.
/-- The tensor product of two weak rings, using the braiding to interchange
the middle two factors before multiplying. -/
def tensor [BraidedCategory C] (A : WeakRing R) (B : WeakRing S) : WeakRing (R ⊗ S) where
  one := (λ_ (𝟙_ C)).inv ≫ (A.one ⊗ₘ B.one)
  mul := tensorμ R S R S ≫ (A.mul ⊗ₘ B.mul)
  one_mul := by
    rw [comp_whiskerRight_assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
      one_mul, one_mul, ← tensor_left_unitality]

/-- The unit of a tensor product inserts both units. -/
@[simp]
theorem tensor_one [BraidedCategory C] (A : WeakRing R) (B : WeakRing S) :
    (A.tensor B).one = (λ_ (𝟙_ C)).inv ≫ (A.one ⊗ₘ B.one) :=
  (rfl)

/-- Multiplication on the tensor product interchanges the middle factors. -/
@[simp]
theorem tensor_mul [BraidedCategory C] (A : WeakRing R) (B : WeakRing S) :
    (A.tensor B).mul = tensorμ R S R S ≫ (A.mul ⊗ₘ B.mul) :=
  (rfl)

/-- The multiplication splits insertion of the unit on the left. -/
theorem isSplitMono_one_whiskerRight (A : WeakRing R) : IsSplitMono (A.one ▷ R) :=
  .mk' { retraction := A.mul ≫ (λ_ R).inv }

variable [HasZeroMorphisms C] [(tensorRight R).PreservesZeroMorphisms]

/-- A test object annihilates a weak ring exactly when it annihilates its unit map. -/
theorem isZero_tensor_iff_whiskerLeft_one_eq_zero (A : WeakRing R) (X : C) :
    IsZero (X ⊗ R) ↔ X ◁ A.one = 0 := by
  refine ⟨fun h => h.eq_zero_of_tgt _, fun h => ?_⟩
  have := A.isSplitMono_one_whiskerRight
  -- The maps of tensorLeft X and tensorRight R reduce to X ◁ - and - ▷ R respectively.
  have hs : IsSplitMono (X ◁ (A.one ▷ R)) :=
    inferInstanceAs (IsSplitMono ((tensorLeft X).map (A.one ▷ R)))
  apply IsZero.of_iso _ (whiskerLeftIso X (λ_ R).symm)
  apply IsZero.of_mono_eq_zero (X ◁ (A.one ▷ R))
  have hz : (0 : X ⊗ 𝟙_ C ⟶ X ⊗ R) ▷ R = 0 := (tensorRight R).map_zero _ _
  rw [whisker_assoc_symm, h, hz, zero_comp, comp_zero]

/-- A weak ring is zero exactly when its unit is tensor-nilpotent. -/
theorem isZero_iff_exists_tensorPowMap_one_eq_zero (A : WeakRing R) :
    IsZero R ↔ ∃ n : ℕ, tensorPowMap A.one n = 0 := by
  constructor
  · intro h
    exact ⟨1, (h.of_iso (ρ_ R)).eq_zero_of_tgt _⟩
  · rintro ⟨n, hn⟩
    exact isZero_of_tensorPowMap_eq_zero A.isSplitMono_one_whiskerRight hn

end WeakRing

end TauCeti
