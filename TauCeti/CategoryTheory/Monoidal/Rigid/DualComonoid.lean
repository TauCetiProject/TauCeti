/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# The comonoid dual to a monoid

Let `A` be a monoid object of a monoidal category and let `B` be a left dual of `A`, given by an
exact pairing `(B, A)`. The mates of the multiplication and of the unit of `A` make `B` a comonoid
object, `CategoryTheory.ExactPairing.comonObj`. No braiding is needed: the pairing of `B ⊗ B` with
`A ⊗ A` contracts the inner factors first, so comultiplying corresponds to multiplying in the same
order. Taking mates turns morphisms of monoids into morphisms of comonoids in the other direction.

For the dual of a finite-dimensional algebra this is the usual dual coalgebra. A right dual of `A`
in `C` is a left dual of `mop A` in `Cᴹᵒᵖ`, so the statements here cover both sides.

## Main definitions and results

* `CategoryTheory.ExactPairing.comonObj`: the comonoid structure on `B`.
* `CategoryTheory.ExactPairing.whiskerLeft_comul_evaluation`,
  `CategoryTheory.ExactPairing.whiskerLeft_counit_evaluation`: the comultiplication and the counit
  are determined by the evaluation.
* `CategoryTheory.ExactPairing.isComonHom_leftMate`: the mate of a morphism of monoids is a
  morphism of comonoids.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' : C}

/-- The comonoid structure on a left dual `B` of a monoid object `A`: the comultiplication and
the counit are the mates of the multiplication and of the unit of `A`. -/
@[instance_reducible]
def comonObj (p : ExactPairing B A) [MonObj A] : ComonObj B where
  counit := leftMate exactPairingUnit p η[A]
  comul := leftMate (tensor : ExactPairing (B ⊗ B) (A ⊗ A)) p μ[A]
  counit_comul := by
    rw [← leftMate_whiskerLeft exactPairingUnit p p, ← comp_leftMate, MonObj.mul_one,
      leftMate_rightUnitor_hom]
  comul_counit := by
    rw [← leftMate_whiskerRight exactPairingUnit p p, ← comp_leftMate, MonObj.one_mul,
      leftMate_leftUnitor_hom]
  comul_assoc := by
    rw [← leftMate_whiskerRight tensor p p, ← comp_leftMate, MonObj.mul_assoc,
      comp_leftMate (pY := (tensor : ExactPairing ((B ⊗ B) ⊗ B) (A ⊗ A ⊗ A))),
      comp_leftMate (pY := (tensor : ExactPairing (B ⊗ B) (A ⊗ A))),
      leftMate_whiskerLeft tensor p p, leftMate_associator_hom p p p, Category.assoc]

section

variable (p : ExactPairing B A) [MonObj A]

/-- The comultiplication of the dual comonoid is the mate of the multiplication. -/
theorem comonObj_comul :
    letI := p.comonObj
    Δ[B] = leftMate (tensor : ExactPairing (B ⊗ B) (A ⊗ A)) p μ[A] := (rfl)

/-- The counit of the dual comonoid is the mate of the unit. -/
theorem comonObj_counit :
    letI := p.comonObj
    ε[B] = leftMate exactPairingUnit p η[A] := (rfl)

/-- Evaluating a comultiplied element of the dual comonoid at two factors is evaluating it at
their product. -/
@[reassoc]
theorem whiskerLeft_comul_evaluation :
    letI := p.comonObj
    (A ⊗ A) ◁ Δ[B] ≫ ε_ (B ⊗ B) (A ⊗ A) = μ[A] ▷ B ≫ ε_ B A := by
  rw [comonObj_comul, leftMate_comp_evaluation]

/-- The counit of the dual comonoid is evaluation at the unit. -/
@[reassoc]
theorem whiskerLeft_counit_evaluation :
    letI := p.comonObj
    𝟙_ C ◁ ε[B] ≫ ε_ (𝟙_ C) (𝟙_ C) = η[A] ▷ B ≫ ε_ B A := by
  rw [comonObj_counit, leftMate_comp_evaluation]

end

/-- The mate of a morphism of monoids is a morphism between the dual comonoids. -/
theorem isComonHom_leftMate [MonObj A] [MonObj A'] (p : ExactPairing B A)
    (p' : ExactPairing B' A') (f : A ⟶ A') [IsMonHom f] :
    letI := p.comonObj
    letI := p'.comonObj
    IsComonHom (leftMate p p' f) := by
  let := p.comonObj
  let := p'.comonObj
  exact
    { hom_counit := by
        rw [comonObj_counit, comonObj_counit, ← comp_leftMate, IsMonHom.one_hom]
      hom_comul := by
        rw [comonObj_comul, comonObj_comul, ← comp_leftMate, IsMonHom.mul_hom,
          comp_leftMate (pY := (tensor : ExactPairing (B' ⊗ B') (A' ⊗ A'))),
          leftMate_tensorHom p p p' p'] }

end CategoryTheory.ExactPairing
