/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Q-systems in dagger monoidal categories

Let `Q` be a monoid object of a dagger monoidal category, with multiplication `m : Q ⊗ Q ⟶ Q` and
unit `i : 𝟙_ C ⟶ Q`. It is a *dagger Frobenius object* when
`m†m = (m ⊗ 1)(1 ⊗ m†) = (1 ⊗ m)(m† ⊗ 1)`, and a *Q-system* when moreover `m m† = 1`. These are
the separable conventions: the unit is not required to be an isometry.

The daggers `m†` and `i†` always make `Q` a comonoid object
(`CategoryTheory.MonObj.daggerComonObj`), and a dagger Frobenius object, respectively a Q-system, is
exactly a Frobenius object, respectively a special Frobenius object, for this comonoid structure. So
it is self-dual with cup `m†i` and cap
`i†m`, and here the cap is the dagger of the cup: the cup alone solves the conjugate equations.

## Implementation notes

A Q-system on an object `b` of a C*-bicategory is a Q-system in the monoidal category
`EndMonoidal b` of endomorphisms of `b`, and one in a C*-tensor category is the case of a bicategory
with one object. Both ambient categories are dagger monoidal categories, and the axioms use nothing
else, so the definition is made for a monoid object of an arbitrary dagger monoidal category.

Composition in Mathlib is written in diagrammatic order, so `m†m` is `μ ≫ dagger μ` and `m m†` is
`dagger μ ≫ μ`. The two Frobenius equations are the daggers of one another, so the class
`TauCeti.DaggerFrobeniusObj` has only one of them as a field.

## Main declarations

* `CategoryTheory.MonObj.daggerComonObj`: the comonoid structure `(m†, i†)`.
* `TauCeti.DaggerFrobeniusObj`, `TauCeti.IsQSystem`: the two conditions on a monoid object, with
  their comparison with `TauCeti.FrobeniusObj` and `TauCeti.SpecialFrobeniusObj`.
* `TauCeti.IsQSystem.of_dagger_mul_comp_mul`: the Frobenius equations follow from the monoid axioms
  and `m m† = 1`, if `f f† = 0` implies `f = 0` in the ambient category.
* `TauCeti.DaggerFrobeniusObj.exactPairing`: the self-duality of a dagger Frobenius object, whose
  cap is the dagger of its cup.
* `TauCeti.IsQSystem.dagger_mul_comp_dagger_mul`, `TauCeti.IsQSystem.mul_dagger_comp_self`: the
  separability projection `m†m` is a self-adjoint idempotent; it is a bimodule map by
  `TauCeti.DaggerFrobeniusObj.whiskerLeft_mul_dagger_mul` and
  `TauCeti.DaggerFrobeniusObj.whiskerRight_mul_dagger_mul`.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Definition 3.1 and Facts 3.4 and 3.5.
* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1; the proof of
  `TauCeti.IsQSystem.of_dagger_mul_comp_mul` is that of Lemma 3.7.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

namespace CategoryTheory.MonObj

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
@[instance_reducible, simps]
def daggerComonObj : ComonObj Q where
  counit := dagger η[Q]
  comul := dagger μ[Q]
  counit_comul := dagger_mul_comp_dagger_one_whiskerRight Q
  comul_counit := dagger_mul_comp_whiskerLeft_dagger_one Q
  comul_assoc := dagger_mul_comp_whiskerLeft_dagger_mul Q

end CategoryTheory.MonObj

namespace TauCeti

/-- A monoid object `Q` of a dagger monoidal category is a *dagger Frobenius object* when its
multiplication `m` satisfies `m†m = (m ⊗ 1)(1 ⊗ m†)`. The other Frobenius equation
`m†m = (1 ⊗ m)(m† ⊗ 1)` is the dagger of this one
(`TauCeti.DaggerFrobeniusObj.mul_comp_dagger_mul'`). -/
class DaggerFrobeniusObj (Q : C) [MonObj Q] : Prop where
  /-- The Frobenius equation `m†m = (m ⊗ 1)(1 ⊗ m†)`. -/
  mul_comp_dagger_mul (Q) : μ[Q] ≫ dagger μ[Q] = Q ◁ dagger μ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q

/-- A monoid object `Q` of a dagger monoidal category is a *Q-system* when its multiplication `m`
satisfies the Frobenius equations `m†m = (m ⊗ 1)(1 ⊗ m†) = (1 ⊗ m)(m† ⊗ 1)` and is separable,
`m m† = 1`. No condition is put on the norm of the unit.

For an object `b` of a C*-bicategory, take the ambient category to be `EndMonoidal b`; a C*-tensor
category is the case of a bicategory with one object. -/
class IsQSystem (Q : C) [MonObj Q] : Prop extends DaggerFrobeniusObj Q where
  /-- The multiplication of a Q-system is a coisometry, `m m† = 1`. -/
  dagger_mul_comp_mul (Q) : dagger μ[Q] ≫ μ[Q] = 𝟙 Q

attribute [reassoc] DaggerFrobeniusObj.mul_comp_dagger_mul
attribute [reassoc (attr := simp)] IsQSystem.dagger_mul_comp_mul

/-! ### Dagger Frobenius objects -/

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

/-- The self-duality of a dagger Frobenius object, with cup `m†i` and cap `i†m`. The cap is the
dagger of the cup, so the cup `R = m†i` solves the conjugate equations
`(R† ⊗ 1)(1 ⊗ R) = 1 = (1 ⊗ R†)(R ⊗ 1)`.

This is not an instance, since `Q` may carry other exact pairings with itself. -/
@[instance_reducible]
def exactPairing : ExactPairing Q Q :=
  letI := MonObj.daggerComonObj Q
  haveI := frobeniusObj Q
  FrobeniusObj.exactPairing Q

/-- The coevaluation of the self-duality of a dagger Frobenius object is `m†i`. -/
@[simp]
theorem exactPairing_coevaluation :
    @ExactPairing.coevaluation C _ _ Q Q (exactPairing Q) = η[Q] ≫ dagger μ[Q] := by
  let := MonObj.daggerComonObj Q
  have := frobeniusObj Q
  exact (FrobeniusObj.exactPairing_coevaluation Q).trans (FrobeniusObj.copairing_def Q)

/-- The evaluation of the self-duality of a dagger Frobenius object is `i†m`. -/
@[simp]
theorem exactPairing_evaluation :
    @ExactPairing.evaluation C _ _ Q Q (exactPairing Q) = μ[Q] ≫ dagger η[Q] := by
  let := MonObj.daggerComonObj Q
  have := frobeniusObj Q
  exact (FrobeniusObj.exactPairing_evaluation Q).trans (FrobeniusObj.pairing_def Q)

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

end DaggerFrobeniusObj

/-! ### Q-systems -/

namespace IsQSystem

variable (Q : C) [MonObj Q]

/-- The tensor unit is a Q-system. -/
instance [DaggerMonoidalCategory C] : IsQSystem (𝟙_ C) where
  dagger_mul_comp_mul := by simp

/-- A monoid object is a Q-system exactly when it is a special Frobenius object for the comonoid
structure given by the daggers. -/
theorem iff_specialFrobeniusObj [DaggerMonoidalCategory C] :
    IsQSystem Q ↔ letI := MonObj.daggerComonObj Q; SpecialFrobeniusObj Q := by
  let := MonObj.daggerComonObj Q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := DaggerFrobeniusObj.frobeniusObj Q
    exact { comul_mul := dagger_mul_comp_mul Q }
  · have := (DaggerFrobeniusObj.iff_frobeniusObj Q).2 h.toFrobeniusObj
    exact { dagger_mul_comp_mul := SpecialFrobeniusObj.comul_mul Q }

/-- The separability projection `m†m` of a monoid object is self-adjoint. -/
theorem dagger_mul_comp_dagger_mul : dagger (μ[Q] ≫ dagger μ[Q]) = μ[Q] ≫ dagger μ[Q] := by
  simp

/-- The separability projection `m†m` of a Q-system is idempotent. -/
@[reassoc]
theorem mul_dagger_comp_self [IsQSystem Q] :
    (μ[Q] ≫ dagger μ[Q]) ≫ μ[Q] ≫ dagger μ[Q] = μ[Q] ≫ dagger μ[Q] := by
  simp

/-- The closed loop of the self-duality of a Q-system is `i†i`. -/
@[reassoc]
theorem cup_comp_cap [IsQSystem Q] :
    (η[Q] ≫ dagger μ[Q]) ≫ μ[Q] ≫ dagger η[Q] = η[Q] ≫ dagger η[Q] := by
  simp

/-! ### The Frobenius equations from separability -/

section OfSeparable

/-- Left multiplication on the first factor of `Q ⊗ Q`. -/
private def act : Q ⊗ (Q ⊗ Q) ⟶ Q ⊗ Q := (α_ Q Q Q).inv ≫ μ[Q] ▷ Q

omit [DaggerCategory C] in
private theorem act_assoc :
    Q ◁ act Q ≫ act Q = (α_ Q Q (Q ⊗ Q)).inv ≫ μ[Q] ▷ (Q ⊗ Q) ≫ act Q := by
  have h : Q ◁ act Q ≫ act Q = 𝟙 _ ⊗≫ (Q ◁ μ[Q] ≫ μ[Q]) ▷ Q := by
    simp only [act]; monoidal
  rw [h, MonObj.mul_assoc_flip]
  simp only [act]
  monoidal

variable [DaggerMonoidalCategory C]

private theorem dagger_act_assoc :
    dagger (act Q) ≫ Q ◁ dagger (act Q) =
      dagger (act Q) ≫ dagger μ[Q] ▷ (Q ⊗ Q) ≫ (α_ Q Q (Q ⊗ Q)).hom := by
  simpa using congrArg dagger (act_assoc Q)

/-- The compression `y ↦ (m ⊗ 1)(1 ⊗ y)(m† ⊗ 1)` of endomorphisms of `Q ⊗ Q` is idempotent when
`m m† = 1`. -/
private theorem compress_compress (h : dagger μ[Q] ≫ μ[Q] = 𝟙 Q) (y : Q ⊗ Q ⟶ Q ⊗ Q) :
    dagger (act Q) ≫ Q ◁ (dagger (act Q) ≫ Q ◁ y ≫ act Q) ≫ act Q =
      dagger (act Q) ≫ Q ◁ y ≫ act Q := by
  calc
    _ = (dagger (act Q) ≫ Q ◁ dagger (act Q)) ≫ Q ◁ Q ◁ y ≫ Q ◁ act Q ≫ act Q := by simp
    _ = dagger (act Q) ≫ dagger μ[Q] ▷ (Q ⊗ Q) ≫ (Q ⊗ Q) ◁ y ≫ μ[Q] ▷ (Q ⊗ Q) ≫ act Q := by
      rw [dagger_act_assoc, act_assoc]; simp
    _ = dagger (act Q) ≫ (dagger μ[Q] ≫ μ[Q]) ▷ (Q ⊗ Q) ≫ Q ◁ y ≫ act Q := by
      rw [whisker_exchange_assoc]; simp
    _ = _ := by rw [h]; simp

variable [Preadditive C] [MonoidalPreadditive C] [DaggerPreadditive C]

/-- **The Frobenius equations follow from separability.** If `f f† = 0` implies `f = 0` in the
ambient category, as in every C*-tensor category, then a monoid object with `m m† = 1` is a
Q-system. -/
theorem of_dagger_mul_comp_mul
    (hC : ∀ {X Y : C} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    (h : dagger μ[Q] ≫ μ[Q] = 𝟙 Q) : IsQSystem Q := by
  -- `t = (m ⊗ 1)(1 ⊗ m†)` and `p = m†m`; we show that `x = t - p` vanishes.
  let t : Q ⊗ Q ⟶ Q ⊗ Q := Q ◁ dagger μ[Q] ≫ act Q
  let p : Q ⊗ Q ⟶ Q ⊗ Q := μ[Q] ≫ dagger μ[Q]
  let x : Q ⊗ Q ⟶ Q ⊗ Q := t - p
  have hmt : dagger μ[Q] ≫ t = dagger μ[Q] := by
    simp only [t, act]
    rw [MonObj.dagger_mul_comp_whiskerLeft_dagger_mul_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]
  have hpt : p ≫ t = p := by simp only [p, Category.assoc, hmt]
  have hp : dagger p = p := by simp [p]
  have hpp : p ≫ p = p := by simp [p, reassoc_of% h]
  have htp : dagger t ≫ p = p := by simpa [hp] using congrArg dagger hpt
  have htt : dagger t ≫ t = dagger (act Q) ≫ Q ◁ p ≫ act Q := by simp [t, p]
  have hxx : dagger x ≫ x = dagger (act Q) ≫ Q ◁ p ≫ act Q - p := by
    simp only [x, dagger_sub, hp, Preadditive.sub_comp, Preadditive.comp_sub, htt, htp, hpt, hpp]
    abel
  have hv : Q ◁ x ≫ act Q = 0 := by
    refine hC _ ?_
    have hsub (a b : Q ⊗ Q ⟶ Q ⊗ Q) : Q ◁ (a - b) = Q ◁ a - Q ◁ b := (tensorLeft Q).map_sub
    calc
      _ = dagger (act Q) ≫ Q ◁ (dagger x ≫ x) ≫ act Q := by simp
      _ = 0 := by
        rw [hxx, hsub, Preadditive.sub_comp, Preadditive.comp_sub, compress_compress Q h, sub_self]
  have hx : x = 0 := by
    calc
      x = (λ_ _).inv ≫ η[Q] ▷ (Q ⊗ Q) ≫ Q ◁ x ≫ act Q := by
        rw [← whisker_exchange_assoc]; simp [act, ← comp_whiskerRight]
      _ = 0 := by simp [hv]
  exact { mul_comp_dagger_mul := (sub_eq_zero.1 hx).symm, dagger_mul_comp_mul := h }

end OfSeparable

end IsQSystem

end TauCeti
