/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Frobenius objects in dagger monoidal categories

Let `Q` be a monoid object of a dagger monoidal category, with multiplication `m : Q ⊗ Q ⟶ Q` and
unit `i : 𝟙_ C ⟶ Q`. The daggers `m†` and `i†` always make `Q` a comonoid object
(`CategoryTheory.MonObj.daggerComonObj`). The object `Q` is a *dagger Frobenius object* when
`m†m = (m ⊗ 1)(1 ⊗ m†) = (1 ⊗ m)(m† ⊗ 1)`, that is when it is a Frobenius object for this comonoid
structure. It is then self-dual with copairing `m†i` and pairing `i†m`, and here the pairing is the
dagger of the copairing: the copairing alone solves the conjugate equations.

The elements `x : 𝟙_ C ⟶ Q` have the adjoint `x* = (x† ⊗ 1) m†i`. For a dagger Frobenius object,
left multiplication by `x*` is the dagger of left multiplication by `x`, and `x ↦ x*` is an
involution which reverses products and fixes the unit.

## Implementation notes

Composition in Mathlib is written in diagrammatic order, so `m†m` is `μ ≫ dagger μ`. The two
Frobenius equations are the daggers of one another, so the class `TauCeti.DaggerFrobeniusObj` has
only one of them as a field.

## Main declarations

* `CategoryTheory.MonObj.daggerComonObj`: the comonoid structure `(m†, i†)`.
* `CategoryTheory.MonObj.starPoint`: the element `x*`.
* `TauCeti.DaggerFrobeniusObj`: the Frobenius condition on a monoid object, compared with
  `TauCeti.FrobeniusObj` in `TauCeti.DaggerFrobeniusObj.iff_frobeniusObj`.
* `TauCeti.DaggerFrobeniusObj.exactPairing`: the self-duality of a dagger Frobenius object, whose
  pairing is the dagger of its copairing.
* `TauCeti.DaggerFrobeniusObj.whiskerLeft_mul_dagger_mul`,
  `TauCeti.DaggerFrobeniusObj.whiskerRight_mul_dagger_mul`: `m†m` is a map of bimodules.
* `TauCeti.DaggerFrobeniusObj.starPoint_starPoint`, `TauCeti.DaggerFrobeniusObj.starPoint_mul`: the
  involution on elements is involutive and reverses products.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Definition 3.1 and Facts 3.5.
* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

namespace CategoryTheory.MonObj

section

variable [DaggerMonoidalCategory C] (Q : C) [MonObj Q]

/-- The dagger of the left unit law of a monoid object. -/
@[reassoc (attr := simp)]
theorem dagger_mul_comp_dagger_one_whiskerRight :
    dagger μ[Q] ≫ dagger η[Q] ▷ Q = (λ_ Q).inv := by
  simpa only [dagger_comp, dagger_whiskerRight, dagger_leftUnitor_hom] using
    congrArg dagger (MonObj.one_mul Q)

/-- The dagger of the right unit law of a monoid object. -/
@[reassoc (attr := simp)]
theorem dagger_mul_comp_whiskerLeft_dagger_one :
    dagger μ[Q] ≫ Q ◁ dagger η[Q] = (ρ_ Q).inv := by
  simpa only [dagger_comp, dagger_whiskerLeft, dagger_rightUnitor_hom] using
    congrArg dagger (MonObj.mul_one Q)

/-- The dagger of the associativity law of a monoid object. -/
@[reassoc]
theorem dagger_mul_comp_whiskerLeft_dagger_mul :
    dagger μ[Q] ≫ Q ◁ dagger μ[Q] = dagger μ[Q] ≫ dagger μ[Q] ▷ Q ≫ (α_ Q Q Q).hom := by
  have h := congrArg dagger (MonObj.mul_assoc Q)
  simp only [dagger_comp, dagger_whiskerRight, dagger_whiskerLeft, dagger_associator_hom,
    Category.assoc] at h
  rw [reassoc_of% h, Iso.inv_hom_id, Category.comp_id]

/-- The daggers of the multiplication and unit of a monoid object in a dagger monoidal category
make it a comonoid object.

This is not an instance, since `Q` may carry another comonoid structure. -/
@[expose, instance_reducible, simps]
def daggerComonObj : ComonObj Q where
  counit := dagger η[Q]
  comul := dagger μ[Q]
  counit_comul := dagger_mul_comp_dagger_one_whiskerRight Q
  comul_counit := dagger_mul_comp_whiskerLeft_dagger_one Q
  comul_assoc := dagger_mul_comp_whiskerLeft_dagger_mul Q

end

/-! ### The involution on elements -/

variable {P : C} [MonObj P]

/-- The involution `x* = (x† ⊗ 1) m†i` on the elements `x : 𝟙_ C ⟶ P` of a monoid object of a
dagger monoidal category. -/
def starPoint (x : 𝟙_ C ⟶ P) : 𝟙_ C ⟶ P :=
  η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom

/-- Unfolding `CategoryTheory.MonObj.starPoint`. -/
theorem starPoint_def (x : 𝟙_ C ⟶ P) :
    starPoint x = η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom := (rfl)

/-- The involution on elements preserves the unit. -/
@[simp]
theorem starPoint_one [DaggerMonoidalCategory C] : starPoint η[P] = η[P] := by
  simp [starPoint_def]

end CategoryTheory.MonObj

namespace TauCeti

/-- A monoid object `Q` of a dagger monoidal category is a *dagger Frobenius object* when its
multiplication `m` satisfies `m†m = (m ⊗ 1)(1 ⊗ m†)`. The other Frobenius equation
`m†m = (1 ⊗ m)(m† ⊗ 1)` is the dagger of this one
(`TauCeti.DaggerFrobeniusObj.mul_comp_dagger_mul'`). -/
class DaggerFrobeniusObj (Q : C) [MonObj Q] : Prop where
  /-- The Frobenius equation `m†m = (m ⊗ 1)(1 ⊗ m†)`. -/
  mul_comp_dagger_mul (Q) : μ[Q] ≫ dagger μ[Q] = Q ◁ dagger μ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q

attribute [reassoc] DaggerFrobeniusObj.mul_comp_dagger_mul

namespace DaggerFrobeniusObj

variable (Q : C) [MonObj Q]

/-- The projection `m†m` commutes with left multiplication on the first tensor factor. -/
@[reassoc]
theorem whiskerLeft_mul_dagger_mul [DaggerFrobeniusObj Q] :
    Q ◁ (μ[Q] ≫ dagger μ[Q]) ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q =
      (α_ Q Q Q).inv ≫ μ[Q] ▷ Q ≫ μ[Q] ≫ dagger μ[Q] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← mul_comp_dagger_mul,
    MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]

section

variable [DaggerMonoidalCategory C] [DaggerFrobeniusObj Q]

/-- The Frobenius equation `m†m = (1 ⊗ m)(m† ⊗ 1)`. -/
@[reassoc]
theorem mul_comp_dagger_mul' :
    μ[Q] ≫ dagger μ[Q] = dagger μ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] := by
  simpa using congrArg dagger (mul_comp_dagger_mul Q)

/-- For the comonoid structure given by the daggers, a dagger Frobenius object is a Frobenius
object. -/
theorem frobeniusObj : letI := MonObj.daggerComonObj Q; FrobeniusObj Q :=
  letI := MonObj.daggerComonObj Q
  { frobenius_left := mul_comp_dagger_mul' Q
    frobenius_right := mul_comp_dagger_mul Q }

/-- The self-duality of a dagger Frobenius object, with copairing `m†i` and pairing `i†m`. The
pairing is the dagger of the copairing, so the copairing `R = m†i` solves the conjugate equations
`(R† ⊗ 1)(1 ⊗ R) = 1 = (1 ⊗ R†)(R ⊗ 1)`. It is the self-duality `TauCeti.FrobeniusObj.exactPairing`
for the comonoid structure given by the daggers.

This is not an instance, since `Q` may carry other exact pairings with itself. -/
@[instance_reducible]
def exactPairing : ExactPairing Q Q where
  coevaluation' := η[Q] ≫ dagger μ[Q]
  evaluation' := μ[Q] ≫ dagger η[Q]
  coevaluation_evaluation' := by
    let := MonObj.daggerComonObj Q
    have := frobeniusObj Q
    simpa only [FrobeniusObj.exactPairing_coevaluation, FrobeniusObj.exactPairing_evaluation,
      FrobeniusObj.copairing_def, FrobeniusObj.pairing_def, MonObj.daggerComonObj_comul,
      MonObj.daggerComonObj_counit] using
      @ExactPairing.coevaluation_evaluation _ _ _ Q Q (FrobeniusObj.exactPairing Q)
  evaluation_coevaluation' := by
    let := MonObj.daggerComonObj Q
    have := frobeniusObj Q
    simpa only [FrobeniusObj.exactPairing_coevaluation, FrobeniusObj.exactPairing_evaluation,
      FrobeniusObj.copairing_def, FrobeniusObj.pairing_def, MonObj.daggerComonObj_comul,
      MonObj.daggerComonObj_counit] using
      @ExactPairing.evaluation_coevaluation _ _ _ Q Q (FrobeniusObj.exactPairing Q)

/-- The coevaluation of the self-duality of a dagger Frobenius object is `m†i`. -/
@[simp]
theorem exactPairing_coevaluation :
    @ExactPairing.coevaluation C _ _ Q Q (exactPairing Q) = η[Q] ≫ dagger μ[Q] := (rfl)

/-- The evaluation of the self-duality of a dagger Frobenius object is `i†m`. -/
@[simp]
theorem exactPairing_evaluation :
    @ExactPairing.evaluation C _ _ Q Q (exactPairing Q) = μ[Q] ≫ dagger η[Q] := (rfl)

/-- The projection `m†m` commutes with right multiplication on the second tensor factor. -/
@[reassoc]
theorem whiskerRight_mul_dagger_mul :
    (μ[Q] ≫ dagger μ[Q]) ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] =
      (α_ Q Q Q).hom ≫ Q ◁ μ[Q] ≫ μ[Q] ≫ dagger μ[Q] := by
  rw [comp_whiskerRight, Category.assoc, ← mul_comp_dagger_mul', MonObj.mul_assoc_assoc]

end

/-- A monoid object is a dagger Frobenius object exactly when it is a Frobenius object for the
comonoid structure given by the daggers. -/
theorem iff_frobeniusObj [DaggerMonoidalCategory C] :
    DaggerFrobeniusObj Q ↔ letI := MonObj.daggerComonObj Q; FrobeniusObj Q :=
  ⟨fun _ => frobeniusObj Q, fun h =>
    ⟨@FrobeniusObj.frobenius_right _ _ _ Q _ (MonObj.daggerComonObj Q) h⟩⟩

/-- The tensor unit is a dagger Frobenius object. -/
instance [DaggerMonoidalCategory C] : DaggerFrobeniusObj (𝟙_ C) where
  mul_comp_dagger_mul := by
    simp [unitors_equal]

/-! ### The involution on elements -/

section Involution

variable [DaggerMonoidalCategory C] {P : C} [MonObj P] [DaggerFrobeniusObj P]

/-- Left multiplication by `x*` is the dagger of left multiplication by `x`. -/
@[reassoc]
theorem starPoint_whiskerRight_comp_mul (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ▷ P ≫ μ[P] =
      (λ_ P).hom ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom := by
  let := MonObj.daggerComonObj P
  have := frobeniusObj P
  -- The Frobenius equations express `m†` through the copairing `m†i`.
  have hΔ : dagger μ[P] =
      (λ_ P).inv ≫ (η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ P ◁ μ[P] := by
    simpa only [FrobeniusObj.copairing_def, MonObj.daggerComonObj_comul] using
      FrobeniusObj.comul_eq_copairing_whiskerRight P
  calc
    _ = (η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ dagger x ▷ (P ⊗ P) ≫
        𝟙_ C ◁ μ[P] ≫ (λ_ P).hom := by
      rw [leftUnitor_naturality]; simp [MonObj.starPoint_def]
    _ = (λ_ P).hom ≫ ((λ_ P).inv ≫ (η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ P ◁ μ[P]) ≫
        dagger x ▷ P ≫ (λ_ P).hom := by
      rw [← whisker_exchange_assoc]; simp
    _ = _ := by rw [← hΔ]

/-- The pairing `i†m` pairs `x*` with `y` to `x†y`; in Hilbert spaces,
`i†m (x* ⊗ y) = ⟪x, y⟫`. -/
@[reassoc]
theorem starPoint_whiskerRight_comp_pairing (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ▷ P ≫ μ[P] ≫ dagger η[P] = (λ_ P).hom ≫ dagger x := by
  have h : dagger x ▷ P ≫ (λ_ P).hom ≫ dagger η[P] =
      P ◁ dagger η[P] ≫ dagger x ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]
  rw [starPoint_whiskerRight_comp_mul_assoc, h,
    MonObj.dagger_mul_comp_whiskerLeft_dagger_one_assoc, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- The involution on the elements of a dagger Frobenius object is involutive. -/
@[simp]
theorem starPoint_starPoint (x : 𝟙_ C ⟶ P) : MonObj.starPoint (MonObj.starPoint x) = x := by
  rw [← dagger_inj, MonObj.starPoint_def (MonObj.starPoint x)]
  simp only [dagger_comp, dagger_whiskerRight, dagger_dagger, dagger_leftUnitor_hom,
    Category.assoc]
  rw [starPoint_whiskerRight_comp_pairing, Iso.inv_hom_id_assoc]

/-- The involution on the elements of a dagger Frobenius object reverses products:
`(x y)* = y* x*`. -/
@[simp]
theorem starPoint_mul (x y : 𝟙_ C ⟶ P) :
    MonObj.starPoint ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ[P]) =
      (λ_ (𝟙_ C)).inv ≫ (MonObj.starPoint y ⊗ₘ MonObj.starPoint x) ≫ μ[P] := by
  have hr : (λ_ (𝟙_ C)).inv ≫ (MonObj.starPoint y ⊗ₘ MonObj.starPoint x) ≫ μ[P] =
      MonObj.starPoint x ≫ dagger μ[P] ≫ dagger y ▷ P ≫ (λ_ P).hom := by
    rw [tensorHom_def'_assoc, starPoint_whiskerRight_comp_mul, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
  have hl : (dagger x ⊗ₘ dagger y) ▷ P ≫ (λ_ (𝟙_ C)).hom ▷ P ≫ (λ_ P).hom =
      (α_ P P P).hom ≫ dagger x ▷ (P ⊗ P) ≫ (λ_ (P ⊗ P)).hom ≫ dagger y ▷ P ≫ (λ_ P).hom := by
    rw [tensorHom_def]
    monoidal
  rw [hr, MonObj.starPoint_def, MonObj.starPoint_def]
  simp only [dagger_comp, dagger_tensorHom, dagger_leftUnitor_inv, comp_whiskerRight,
    Category.assoc]
  rw [hl, ← MonObj.dagger_mul_comp_whiskerLeft_dagger_mul_assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc]

end Involution

end DaggerFrobeniusObj

end TauCeti
