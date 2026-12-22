/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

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

open CategoryTheory MonoidalCategory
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

variable (A) [BraidedCategory C]

/-- The pairing of a commutative monoid object is symmetric. -/
@[reassoc (attr := simp)]
theorem braiding_comp_pairing [IsCommMonObj A] : (β_ A A).hom ≫ pairing A = pairing A := by
  rw [pairing_def, IsCommMonObj.mul_comm_assoc]

/-- The dimension of a commutative special Frobenius object, computed from its self-duality as
the loop `c ≫ β ≫ b`, is the closed loop `η ≫ ε`. In particular, when `η ≫ ε = t • 𝟙 (𝟙_ C)` in
a linear category, `A` has categorical dimension `t`. -/
@[reassoc]
theorem copairing_braiding_pairing [IsCommMonObj A] [SpecialFrobeniusObj A] :
    copairing A ≫ (β_ A A).hom ≫ pairing A = η[A] ≫ ε[A] := by
  rw [braiding_comp_pairing, copairing_def, pairing_def, Category.assoc,
    SpecialFrobeniusObj.comul_mul_assoc]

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

variable {A} {B : C} [MonObj B] [ComonObj B] (f : A ⟶ B) [IsMonHom f] [IsComonHom f]

private theorem comp_transpose_eq_id :
    f ≫ (λ_ B).inv ≫ copairing A ▷ B ≫ (α_ A A B).hom ≫ A ◁ (f ▷ B ≫ pairing B) ≫
      (ρ_ A).hom = 𝟙 A := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (A ◁ f), ← tensorHom_def',
    tensorHom_comp_pairing, triangle_left]

omit [FrobeniusObj A] in
private theorem transpose_comp_eq_id [FrobeniusObj B] :
    ((λ_ B).inv ≫ copairing A ▷ B ≫ (α_ A A B).hom ≫ A ◁ (f ▷ B ≫ pairing B) ≫
      (ρ_ A).hom) ≫ f = 𝟙 B := by
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, ← tensorHom_def,
    copairing_comp_tensorHom, triangle_left]

/-- A morphism of Frobenius objects preserving the multiplication, unit, comultiplication and
counit is an isomorphism. -/
theorem isIso_of_isMonHom_of_isComonHom [FrobeniusObj B] : IsIso f :=
  ⟨_, comp_transpose_eq_id f, transpose_comp_eq_id f⟩

/-- The inverse of an invertible morphism out of a Frobenius object preserving the multiplication,
unit, comultiplication and counit is its transpose with respect to the self-duality of the
source and the pairing of the target: `f⁻¹ y = c₁ · b (f c₂, y)`. When the target is also a
Frobenius object, `f` is automatically invertible by
`FrobeniusObj.isIso_of_isMonHom_of_isComonHom`. -/
theorem inv_eq_of_isMonHom_of_isComonHom [IsIso f] :
    inv f = (λ_ B).inv ≫ copairing A ▷ B ≫ (α_ A A B).hom ≫ A ◁ (f ▷ B ≫ pairing B) ≫
      (ρ_ A).hom :=
  IsIso.inv_eq_of_hom_inv_id (comp_transpose_eq_id f)

end Morphism

section Braided

variable [BraidedCategory C] [IsCommMonObj A]

/-- The copairing of a commutative Frobenius object is invariant under the inverse braiding. -/
@[reassoc (attr := simp)]
theorem copairing_comp_braiding_inv : copairing A ≫ (β_ A A).inv = copairing A := by
  -- The braided swap of the exact pairing `exactPairing A` has coevaluation
  -- `copairing A ≫ (β_ A A).inv` and evaluation `(β_ A A).hom ≫ pairing A`.
  have h : A ◁ (copairing A ≫ (β_ A A).inv) ≫ (α_ A A A).inv ≫
      ((β_ A A).hom ≫ pairing A) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv :=
    @ExactPairing.coevaluation_evaluation C _ _ A A
      (@BraidedCategory.exactPairing_swap C _ _ _ A A (exactPairing A))
  rw [braiding_comp_pairing] at h
  apply (@tensorLeftHomEquiv C _ _ (𝟙_ C) A A A (exactPairing A)).symm.injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, exactPairing_evaluation]
  rw [reassoc_of% h, Iso.inv_hom_id, Category.comp_id]
  exact (((Iso.inv_comp_eq _).1 (triangle_right A)).trans (Category.comp_id _)).symm

/-- The copairing of a commutative Frobenius object is invariant under the braiding. -/
@[reassoc (attr := simp)]
theorem copairing_comp_braiding : copairing A ≫ (β_ A A).hom = copairing A := by
  rw [← copairing_comp_braiding_inv A, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    copairing_comp_braiding_inv]

/-- A commutative Frobenius object in a braided monoidal category is cocommutative. -/
instance isCommComonObj : IsCommComonObj A where
  comul_comm := by
    have h : (ρ_ A).inv ≫ A ◁ copairing A =
        (λ_ A).inv ≫ copairing A ▷ A ≫ (β_ A (A ⊗ A)).inv := by
      rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right,
        Category.assoc, Iso.inv_hom_id_assoc]
    conv_lhs => rw [comul_eq_whiskerLeft_copairing]
    rw [Category.assoc, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      copairing_comp_braiding]
    rw [reassoc_of% h, BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, IsCommMonObj.mul_comm']
    exact (comul_eq_copairing_whiskerRight A).symm

end Braided

end FrobeniusObj

end TauCeti
