/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import TauCeti.CategoryTheory.Monoidal.Mon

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
* `TauCeti.DaggerFrobeniusObj.dagger_mul_eq_copairing_whiskerRight`,
  `TauCeti.DaggerFrobeniusObj.dagger_mul_eq_whiskerLeft_copairing`: `m†` in terms of the copairing.
* `TauCeti.DaggerFrobeniusObj.whiskerLeft_mul_comp_dagger_mul`,
  `TauCeti.DaggerFrobeniusObj.whiskerRight_mul_comp_dagger_mul`: `m†m` is a map of bimodules.
* `TauCeti.DaggerFrobeniusObj.dagger_mul_comp_whiskerRight_comp_mul_whiskerRight`,
  `TauCeti.DaggerFrobeniusObj.whiskerLeft_dagger_mul_comp_whiskerLeft_comp_mul`: `m(f ⊗ 1)m†` and
  `m(1 ⊗ f)m†` commute with right and left multiplication.
* `TauCeti.DaggerFrobeniusObj.dagger_mul_comp_mul_eq_smul_id_iff`: `m m†` is a scalar exactly when
  `i` is an eigenvector of it.
* `TauCeti.DaggerFrobeniusObj.starPoint_starPoint`, `TauCeti.DaggerFrobeniusObj.starPoint_mul`:
  `x ↦ x*` is involutive and reverses products.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Definition 3.1 and Facts 3.5.
* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1 and Lemma 3.3.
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

/-- For a monoid object with multiplication `m`, multiplying `m(1 ⊗ f)m†` into the left factor of
`m m†` is the same as multiplying `m(f ⊗ 1)m†` into the right factor. -/
@[reassoc]
theorem dagger_mul_comp_whiskerRight_whiskerLeft_comp_mul (f : Q ⟶ Q) :
    dagger μ[Q] ≫ (dagger μ[Q] ≫ Q ◁ f ≫ μ[Q]) ▷ Q ≫ μ[Q] =
      dagger μ[Q] ≫ Q ◁ (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q]) ≫ μ[Q] := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mul_assoc, dagger_mul_comp_whiskerLeft_dagger_mul_assoc,
    associator_naturality_middle_assoc]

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

/-! ### The elements `x*` -/

variable {P : C} [MonObj P]

/-- The element `x* = (x† ⊗ 1) m†i` associated to an element `x : 𝟙_ C ⟶ P` of a monoid object of a
dagger monoidal category. For a dagger Frobenius object `x ↦ x*` is an involution
(`TauCeti.DaggerFrobeniusObj.starPoint_starPoint`). -/
def starPoint (x : 𝟙_ C ⟶ P) : 𝟙_ C ⟶ P :=
  η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom

/-- Unfolding `CategoryTheory.MonObj.starPoint`. -/
theorem starPoint_def (x : 𝟙_ C ⟶ P) :
    starPoint x = η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom := (rfl)

/-- The unit is fixed by `x ↦ x*`. -/
@[simp]
theorem starPoint_one [DaggerMonoidalCategory C] : starPoint η[P] = η[P] := by
  simp [starPoint_def]

end CategoryTheory.MonObj

namespace TauCeti

/-- A monoid object `Q` of a dagger monoidal category is a *dagger Frobenius object* when its
multiplication `m` satisfies `m†m = (m ⊗ 1)(1 ⊗ m†)`. The other Frobenius equation
`m†m = (1 ⊗ m)(m† ⊗ 1)` is the dagger of this one
(`TauCeti.DaggerFrobeniusObj.frobenius_left`). -/
class DaggerFrobeniusObj (Q : C) [MonObj Q] : Prop where
  /-- The Frobenius equation `m†m = (m ⊗ 1)(1 ⊗ m†)`. -/
  frobenius_right (Q) : μ[Q] ≫ dagger μ[Q] = Q ◁ dagger μ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q

attribute [reassoc] DaggerFrobeniusObj.frobenius_right

namespace DaggerFrobeniusObj

variable (Q : C) [MonObj Q]

/-- The map `m†m` commutes with left multiplication on the first tensor factor. -/
@[reassoc]
theorem whiskerLeft_mul_comp_dagger_mul [DaggerFrobeniusObj Q] :
    Q ◁ (μ[Q] ≫ dagger μ[Q]) ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q =
      (α_ Q Q Q).inv ≫ μ[Q] ▷ Q ≫ μ[Q] ≫ dagger μ[Q] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← frobenius_right,
    MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc]

/-- The endomorphism `m(1 ⊗ f)m†` of a dagger Frobenius object commutes with left
multiplication. -/
@[reassoc]
theorem whiskerLeft_dagger_mul_comp_whiskerLeft_comp_mul [DaggerFrobeniusObj Q] (f : Q ⟶ Q) :
    Q ◁ (dagger μ[Q] ≫ Q ◁ f ≫ μ[Q]) ≫ μ[Q] = μ[Q] ≫ dagger μ[Q] ≫ Q ◁ f ≫ μ[Q] := by
  rw [frobenius_right_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    MonObj.mul_assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc]

/-- The Frobenius equations express `m†` through the copairing `m†i`:
`m† = (m ⊗ 1)(1 ⊗ m†i)`. -/
theorem dagger_mul_eq_whiskerLeft_copairing [DaggerFrobeniusObj Q] :
    dagger μ[Q] = (ρ_ Q).inv ≫ Q ◁ (η[Q] ≫ dagger μ[Q]) ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q := by
  have h := (ρ_ Q).inv ≫= Q ◁ η[Q] ≫= frobenius_right Q
  simp only [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc] at h
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h

section

variable [DaggerMonoidalCategory C] [DaggerFrobeniusObj Q]

/-- The Frobenius equation `m†m = (1 ⊗ m)(m† ⊗ 1)`. -/
@[reassoc]
theorem frobenius_left :
    μ[Q] ≫ dagger μ[Q] = dagger μ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] := by
  simpa using congrArg dagger (frobenius_right Q)

/-- For the comonoid structure given by the daggers, a dagger Frobenius object is a Frobenius
object. -/
theorem frobeniusObj : letI := MonObj.daggerComonObj Q; FrobeniusObj Q :=
  letI := MonObj.daggerComonObj Q
  { frobenius_left := frobenius_left Q
    frobenius_right := frobenius_right Q }

/-- The self-duality of a dagger Frobenius object, with copairing `m†i` and pairing `i†m`. The
pairing is the dagger of the copairing, so the copairing `R = m†i` solves the conjugate equations
`(R† ⊗ 1)(1 ⊗ R) = 1 = (1 ⊗ R†)(R ⊗ 1)`. It is the self-duality `TauCeti.FrobeniusObj.exactPairing`
for the comonoid structure given by the daggers.

This is not an instance, since `Q` may carry other exact pairings with itself. -/
@[instance_reducible]
def exactPairing : ExactPairing Q Q :=
  letI := MonObj.daggerComonObj Q
  haveI := frobeniusObj Q
  FrobeniusObj.exactPairing Q

/-- The coevaluation of the self-duality of a dagger Frobenius object is `m†i`.

The high priority keeps `simp` from unfolding `exactPairing` to `FrobeniusObj.exactPairing`. -/
@[simp high]
theorem exactPairing_coevaluation :
    @ExactPairing.coevaluation C _ _ Q Q (exactPairing Q) = η[Q] ≫ dagger μ[Q] := by
  let := MonObj.daggerComonObj Q
  have := frobeniusObj Q
  exact (FrobeniusObj.exactPairing_coevaluation Q).trans (FrobeniusObj.copairing_def Q)

/-- The evaluation of the self-duality of a dagger Frobenius object is `i†m`.

The high priority keeps `simp` from unfolding `exactPairing` to `FrobeniusObj.exactPairing`. -/
@[simp high]
theorem exactPairing_evaluation :
    @ExactPairing.evaluation C _ _ Q Q (exactPairing Q) = μ[Q] ≫ dagger η[Q] := by
  let := MonObj.daggerComonObj Q
  have := frobeniusObj Q
  exact (FrobeniusObj.exactPairing_evaluation Q).trans (FrobeniusObj.pairing_def Q)

/-- The Frobenius equations express `m†` through the copairing `m†i`:
`m† = (1 ⊗ m)(m†i ⊗ 1)`. -/
theorem dagger_mul_eq_copairing_whiskerRight :
    dagger μ[Q] = (λ_ Q).inv ≫ (η[Q] ≫ dagger μ[Q]) ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] := by
  have h := (λ_ Q).inv ≫= η[Q] ▷ Q ≫= frobenius_left Q
  simp only [MonObj.one_mul_assoc, Iso.inv_hom_id_assoc] at h
  rw [comp_whiskerRight, Category.assoc]
  exact h

/-- The map `m†m` commutes with right multiplication on the second tensor factor. -/
@[reassoc]
theorem whiskerRight_mul_comp_dagger_mul :
    (μ[Q] ≫ dagger μ[Q]) ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] =
      (α_ Q Q Q).hom ≫ Q ◁ μ[Q] ≫ μ[Q] ≫ dagger μ[Q] := by
  rw [comp_whiskerRight, Category.assoc, ← frobenius_left, MonObj.mul_assoc_assoc]

/-- The endomorphism `m(f ⊗ 1)m†` of a dagger Frobenius object commutes with right
multiplication. -/
@[reassoc]
theorem dagger_mul_comp_whiskerRight_comp_mul_whiskerRight (f : Q ⟶ Q) :
    (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q]) ▷ Q ≫ μ[Q] = μ[Q] ≫ dagger μ[Q] ≫ f ▷ Q ≫ μ[Q] := by
  rw [frobenius_left_assoc]
  simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- For a dagger Frobenius object with multiplication `m` and unit `i`, the composite `m m†` is the
scalar `r` as soon as it multiplies `i` by `r`. -/
theorem dagger_mul_comp_mul_eq_smul_id_iff [Preadditive C] [MonoidalPreadditive C]
    {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C] {r : R} :
    dagger μ[Q] ≫ μ[Q] = r • 𝟙 Q ↔ η[Q] ≫ dagger μ[Q] ≫ μ[Q] = r • η[Q] := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have hg := dagger_mul_comp_whiskerRight_comp_mul_whiskerRight Q (𝟙 Q)
  simp only [id_whiskerRight, Category.id_comp] at hg
  rw [MonObj.eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul hg, h]
  simp

end

/-- A monoid object is a dagger Frobenius object exactly when it is a Frobenius object for the
comonoid structure given by the daggers. -/
theorem iff_frobeniusObj [DaggerMonoidalCategory C] :
    DaggerFrobeniusObj Q ↔ letI := MonObj.daggerComonObj Q; FrobeniusObj Q :=
  ⟨fun _ => frobeniusObj Q, fun h =>
    ⟨@FrobeniusObj.frobenius_right _ _ _ Q _ (MonObj.daggerComonObj Q) h⟩⟩

/-- The tensor unit is a dagger Frobenius object. -/
instance [DaggerMonoidalCategory C] : DaggerFrobeniusObj (𝟙_ C) where
  frobenius_right := by
    simp [unitors_equal]

/-! ### The involution on elements -/

section Involution

variable [DaggerMonoidalCategory C] {P : C} [MonObj P] [DaggerFrobeniusObj P]

/-- Left multiplication by `x*` is the dagger of left multiplication by `x`. -/
@[reassoc]
theorem starPoint_whiskerRight_comp_mul (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ▷ P ≫ μ[P] =
      (λ_ P).hom ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom := by
  calc
    _ = (η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ dagger x ▷ (P ⊗ P) ≫
        𝟙_ C ◁ μ[P] ≫ (λ_ P).hom := by
      rw [leftUnitor_naturality]; simp [MonObj.starPoint_def]
    _ = (λ_ P).hom ≫ ((λ_ P).inv ≫ (η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ P ◁ μ[P]) ≫
        dagger x ▷ P ≫ (λ_ P).hom := by
      rw [← whisker_exchange_assoc]; simp
    _ = _ := by rw [← dagger_mul_eq_copairing_whiskerRight]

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

/-- For a dagger Frobenius object `x ↦ x*` is an involution. -/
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
