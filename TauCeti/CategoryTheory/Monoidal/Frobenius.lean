/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Frobenius objects in monoidal categories

A *Frobenius object* in a monoidal category `C` is an object `A` carrying a monoid structure
`(μ, η)` and a comonoid structure `(Δ, ε)` related by the two Frobenius equations
`μ ≫ Δ = (Δ ▷ A) ≫ α ≫ (A ◁ μ)` and `μ ≫ Δ = (A ◁ Δ) ≫ α⁻¹ ≫ (μ ▷ A)`; it is *special* when
moreover `Δ ≫ μ = 𝟙 A`. The structures are Mathlib's `MonObj` and `ComonObj`, so the classes
here are `Prop`-valued conditions on existing data.

Commutative special Frobenius objects in a symmetric monoidal category are the targets of the
universal property of Deligne's interpolation category `Rep(S_t)`: a symmetric monoidal functor
out of `Rep(S_t)` is determined by the image of its generator, which is such an object of
dimension `t`. This file proves the general facts that make the target side of that statement
well behaved.

* The pairing `b = μ ≫ ε` and copairing `c = η ≫ Δ` satisfy both triangle identities, so they
  exhibit `A` as its own dual (`FrobeniusObj.exactPairing`); the comultiplication is recovered
  from the multiplication and `c` (`FrobeniusObj.comul_eq_copairing_whiskerRight`).
* A morphism of Frobenius objects preserving the multiplication, unit, comultiplication and
  counit is an isomorphism; its inverse is the transpose of `f` with respect to these
  self-dualities (`FrobeniusObj.isIso_of_isMonHom_of_isComonHom`,
  `FrobeniusObj.inv_eq_of_isMonHom_of_isComonHom`).
* In a braided category, the copairing of a commutative Frobenius object is invariant under the
  braiding, and the object is cocommutative (`FrobeniusObj.isCommComonObj`).
* For a commutative special Frobenius object, the categorical dimension of `A` computed from this
  self-duality, `c ≫ β ≫ b`, equals the closed loop `η ≫ ε`
  (`FrobeniusObj.copairing_braiding_pairing`).

## Main declarations

* `TauCeti.FrobeniusObj`, `TauCeti.SpecialFrobeniusObj`: the two conditions.
* `TauCeti.FrobeniusObj.pairing`, `TauCeti.FrobeniusObj.copairing`: the maps `μ ≫ ε` and
  `η ≫ Δ`.
* `TauCeti.FrobeniusObj.triangle_left`, `TauCeti.FrobeniusObj.triangle_right`: the triangle
  identities, and `TauCeti.FrobeniusObj.exactPairing`: the resulting exact pairing of `A` with
  itself.

## References

* J. Kock, *Frobenius algebras and 2D topological quantum field theories*, London Mathematical
  Society Student Texts 59, Cambridge University Press, 2004, Chapter 2.
* P. Deligne, *La catégorie des représentations du groupe symétrique `S_t`, lorsque `t` n'est
  pas un entier naturel*, 2007, §8.
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid object `A` with a comonoid structure is a *Frobenius object* when the
comultiplication is a map of `A`-bimodules: `Δ (x * y) = Δ x * y = x * Δ y`, written as the two
Frobenius equations. -/
class FrobeniusObj (A : C) [MonObj A] [ComonObj A] : Prop where
  frobenius_left (A) : μ[A] ≫ Δ[A] = Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
  frobenius_right (A) : μ[A] ≫ Δ[A] = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A

/-- A Frobenius object is *special* when the comultiplication is a section of the
multiplication, `Δ ≫ μ = 𝟙 A`. -/
class SpecialFrobeniusObj (A : C) [MonObj A] [ComonObj A] : Prop extends FrobeniusObj A where
  comul_mul (A) : Δ[A] ≫ μ[A] = 𝟙 A

attribute [reassoc] FrobeniusObj.frobenius_left FrobeniusObj.frobenius_right
attribute [reassoc (attr := simp)] SpecialFrobeniusObj.comul_mul

namespace FrobeniusObj

section Pairing

variable (A : C) [MonObj A] [ComonObj A]

/-- The pairing `A ⊗ A ⟶ 𝟙_ C` of an object with monoid and comonoid structures: multiplication
followed by the counit. For a Frobenius object it is the evaluation of a self-duality of `A`. -/
def pairing : A ⊗ A ⟶ 𝟙_ C := μ[A] ≫ ε[A]

/-- The copairing `𝟙_ C ⟶ A ⊗ A` of an object with monoid and comonoid structures: the unit
followed by comultiplication. For a Frobenius object it is the coevaluation of a self-duality of
`A`. -/
def copairing : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ Δ[A]

/-- Unfolding `FrobeniusObj.pairing`. -/
theorem pairing_def : pairing A = μ[A] ≫ ε[A] := (rfl)

/-- Unfolding `FrobeniusObj.copairing`. -/
theorem copairing_def : copairing A = η[A] ≫ Δ[A] := (rfl)

variable {A} {B : C} [MonObj B] [ComonObj B]

/-- A morphism preserving multiplication and counit preserves the pairing. -/
@[reassoc (attr := simp)]
theorem tensorHom_comp_pairing (f : A ⟶ B) [IsMonHom f] [IsComonHom f] :
    (f ⊗ₘ f) ≫ pairing B = pairing A := by
  rw [pairing_def, pairing_def, ← IsMonHom.mul_hom_assoc, IsComonHom.hom_counit]

/-- A morphism preserving unit and comultiplication preserves the copairing. -/
@[reassoc (attr := simp)]
theorem copairing_comp_tensorHom (f : A ⟶ B) [IsMonHom f] [IsComonHom f] :
    copairing A ≫ (f ⊗ₘ f) = copairing B := by
  rw [copairing_def, copairing_def, Category.assoc, ← IsComonHom.hom_comul,
    IsMonHom.one_hom_assoc]

variable (A)

/-- For a special Frobenius object, the copairing followed by the pairing is the closed loop
`η ≫ ε`. -/
@[reassoc (attr := simp)]
theorem copairing_comp_pairing [SpecialFrobeniusObj A] :
    copairing A ≫ pairing A = η[A] ≫ ε[A] := by
  rw [copairing_def, pairing_def, Category.assoc, SpecialFrobeniusObj.comul_mul_assoc]

variable [BraidedCategory C]

/-- The pairing of a commutative monoid object is symmetric. -/
@[reassoc (attr := simp)]
theorem braiding_comp_pairing [IsCommMonObj A] : (β_ A A).hom ≫ pairing A = pairing A := by
  rw [pairing_def, IsCommMonObj.mul_comm_assoc]

/-- The pairing of a commutative monoid object is invariant under the inverse braiding. -/
@[reassoc (attr := simp)]
theorem braiding_inv_comp_pairing [IsCommMonObj A] : (β_ A A).inv ≫ pairing A = pairing A := by
  rw [pairing_def, IsCommMonObj.mul_comm'_assoc]

/-- The dimension of a commutative special Frobenius object, computed from its self-duality as
the loop `c ≫ β ≫ b`, is the closed loop `η ≫ ε`. In particular, when `η ≫ ε = t • 𝟙 (𝟙_ C)` in
a linear category, `A` has categorical dimension `t`. -/
@[reassoc]
theorem copairing_braiding_pairing [IsCommMonObj A] [SpecialFrobeniusObj A] :
    copairing A ≫ (β_ A A).hom ≫ pairing A = η[A] ≫ ε[A] := by
  rw [braiding_comp_pairing, copairing_comp_pairing]

end Pairing

variable (A : C) [MonObj A] [ComonObj A] [FrobeniusObj A]

/-- The comultiplication of a Frobenius object is determined by the multiplication and the
copairing: `Δ x = c₁ ⊗ c₂ * x`. -/
@[reassoc]
theorem comul_eq_copairing_whiskerRight :
    Δ[A] = (λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  have h := (λ_ A).inv ≫= η[A] ▷ A ≫= frobenius_left A
  simp only [MonObj.one_mul_assoc, Iso.inv_hom_id_assoc] at h
  rw [h, copairing_def, comp_whiskerRight, Category.assoc]

/-- The comultiplication of a Frobenius object is determined by the multiplication and the
copairing: `Δ x = x * c₁ ⊗ c₂`. -/
@[reassoc]
theorem comul_eq_whiskerLeft_copairing :
    Δ[A] = (ρ_ A).inv ≫ A ◁ copairing A ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  have h := (ρ_ A).inv ≫= A ◁ η[A] ≫= frobenius_right A
  simp only [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc] at h
  rw [h, copairing_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The first triangle identity for the copairing and pairing of a Frobenius object. -/
theorem triangle_left :
    (λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A ≫ (ρ_ A).hom = 𝟙 A := by
  rw [pairing_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← comul_eq_copairing_whiskerRight_assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id]

/-- The second triangle identity for the copairing and pairing of a Frobenius object. -/
theorem triangle_right :
    (ρ_ A).inv ≫ A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  rw [pairing_def, comp_whiskerRight, Category.assoc, ← comul_eq_whiskerLeft_copairing_assoc,
    ComonObj.counit_comul_assoc, Iso.inv_hom_id]

/-- A Frobenius object is its own dual: the copairing `η ≫ Δ` and the pairing `μ ≫ ε` form an
exact pairing of `A` with itself.

This is not an instance, since `A` may carry other exact pairings with itself. -/
@[instance_reducible]
def exactPairing : ExactPairing A A where
  coevaluation' := copairing A
  evaluation' := pairing A
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ A).inv, ← cancel_mono (λ_ A).hom]
    simpa using triangle_right A
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ A).inv, ← cancel_mono (ρ_ A).hom]
    simpa using triangle_left A

/-- The coevaluation of `FrobeniusObj.exactPairing A` is the copairing. -/
@[simp]
theorem exactPairing_coevaluation :
    @ExactPairing.coevaluation C _ _ A A (exactPairing A) = copairing A := (rfl)

/-- The evaluation of `FrobeniusObj.exactPairing A` is the pairing. -/
@[simp]
theorem exactPairing_evaluation :
    @ExactPairing.evaluation C _ _ A A (exactPairing A) = pairing A := (rfl)

section Morphism

variable {A} {B : C} [MonObj B] [ComonObj B] [FrobeniusObj B] (f : A ⟶ B) [IsMonHom f]
  [IsComonHom f]

private theorem hom_comp_leftMate :
    f ≫ ExactPairing.leftMate (exactPairing A) (exactPairing B) f = 𝟙 A := by
  let := exactPairing A
  let := exactPairing B
  apply ExactPairing.leftDualHom_ext (Y := A)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ExactPairing.leftMate_comp_evaluation,
    ← tensorHom_def'_assoc, exactPairing_evaluation, exactPairing_evaluation,
    tensorHom_comp_pairing, MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem leftMate_comp_hom :
    ExactPairing.leftMate (exactPairing A) (exactPairing B) f ≫ f = 𝟙 B := by
  let := exactPairing A
  let := exactPairing B
  apply ExactPairing.leftHom_ext (Y := B)
  rw [comp_whiskerRight, ExactPairing.coevaluation_comp_leftMate_assoc, ← tensorHom_def',
    exactPairing_coevaluation, exactPairing_coevaluation, copairing_comp_tensorHom,
    id_whiskerRight, Category.comp_id]

/-- A morphism of Frobenius objects preserving the multiplication, unit, comultiplication and
counit is an isomorphism. -/
theorem isIso_of_isMonHom_of_isComonHom : IsIso f :=
  ⟨_, hom_comp_leftMate f, leftMate_comp_hom f⟩

/-- The inverse of a morphism of Frobenius objects preserving the multiplication, unit,
comultiplication and counit is its transpose with respect to the self-dualities of source and
target, that is its left mate for `FrobeniusObj.exactPairing`: `f⁻¹ y = c₁ · b (f c₂, y)`. Such
a morphism is invertible by `FrobeniusObj.isIso_of_isMonHom_of_isComonHom`. -/
theorem inv_eq_of_isMonHom_of_isComonHom [IsIso f] :
    inv f = ExactPairing.leftMate (exactPairing A) (exactPairing B) f :=
  IsIso.inv_eq_of_hom_inv_id (hom_comp_leftMate f)

end Morphism

section Braided

variable [BraidedCategory C] [IsCommMonObj A]

/-- The copairing of a commutative Frobenius object is invariant under the inverse braiding. -/
@[reassoc (attr := simp)]
theorem copairing_comp_braiding_inv : copairing A ≫ (β_ A A).inv = copairing A := by
  let := exactPairing A
  -- Swapping the self-duality `exactPairing A` by the braiding does not change its evaluation
  -- `pairing A`, so it does not change its coevaluation `copairing A` either.
  simpa using ExactPairing.coevaluation_eq_of_evaluation_eq (exactPairing_swap A A)
    (exactPairing A) (by simp)

/-- The copairing of a commutative Frobenius object is invariant under the braiding. -/
@[reassoc (attr := simp)]
theorem copairing_comp_braiding : copairing A ≫ (β_ A A).hom = copairing A :=
  ((Iso.comp_inv_eq _).1 (copairing_comp_braiding_inv A)).symm

/-- A commutative Frobenius object in a braided monoidal category is cocommutative. -/
instance isCommComonObj : IsCommComonObj A where
  comul_comm := by
    -- In elements: `Δ x = c₁ ⊗ c₂ x`, so its braiding is `c₂ x ⊗ c₁`. Braiding invariance of the
    -- copairing and commutativity of `μ` turn this into `x c₁ ⊗ c₂ = Δ x`.
    calc Δ[A] ≫ (β_ A A).hom
        = (λ_ A).inv ≫ copairing A ▷ A ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom ≫ μ[A] ▷ A := by
          rw [comul_eq_copairing_whiskerRight_assoc, braiding_naturality_right]
      _ = (λ_ A).inv ≫ (copairing A ≫ (β_ A A).hom) ▷ A ≫ (α_ A A A).hom ≫
            A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ A := by
          rw [braiding_tensor_right_hom, IsCommMonObj.mul_comm]; monoidal
      _ = (λ_ A).inv ≫ copairing A ▷ A ≫ (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
          rw [copairing_comp_braiding, braiding_tensor_left_hom]; monoidal
      _ = Δ[A] := by
          rw [braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc,
            comul_eq_whiskerLeft_copairing]

end Braided

end FrobeniusObj

end TauCeti
