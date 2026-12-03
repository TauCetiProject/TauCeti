/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Laurent evaluation into group algebras

For a commutative semiring `R` and an additive commutative group `Y`, every `y ∈ Y` gives a unit
`e_y` of the group algebra `R[Y]`, and so an evaluation `R[T;T⁻¹] → R[Y]` at `T = e_y`. A `ℤ`-basis
`b` of `Y` and units `t_j` of `R` give the character `R[Y] → R`, `e_(b_j) ↦ t_j`.

## Main definitions

* `TauCeti.groupAlgebraUnit R y`: the unit `e_y` of `R[Y]`.
* `TauCeti.groupAlgebraEval R y`: evaluation `R[T;T⁻¹] → R[Y]` at `T = e_y`.
* `Module.Basis.addMonoidAlgebraLift b t`: the algebra map `R[Y] → R` sending `e_(b_j)` to `t_j`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable (R : Type*) [CommSemiring R] {Y : Type*} [AddCommGroup Y]

/-- The unit `e_y` of the group algebra `R[Y]`. -/
noncomputable def groupAlgebraUnit (y : Y) : (AddMonoidAlgebra R Y)ˣ :=
  (AddMonoidAlgebra.of R Y).toHomUnits (Multiplicative.ofAdd y)

@[simp] theorem val_groupAlgebraUnit (y : Y) :
    (groupAlgebraUnit R y : AddMonoidAlgebra R Y) = AddMonoidAlgebra.single y 1 := by
  simp [groupAlgebraUnit]

theorem groupAlgebraUnit_add (y z : Y) :
    groupAlgebraUnit R (y + z) = groupAlgebraUnit R y * groupAlgebraUnit R z :=
  Units.ext (by simp [AddMonoidAlgebra.single_mul_single])

theorem groupAlgebraUnit_zero : groupAlgebraUnit R (0 : Y) = 1 :=
  Units.ext (by simp [AddMonoidAlgebra.one_def])

theorem groupAlgebraUnit_neg (y : Y) : groupAlgebraUnit R (-y) = (groupAlgebraUnit R y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← groupAlgebraUnit_add, neg_add_cancel, groupAlgebraUnit_zero])

@[simp] theorem val_inv_groupAlgebraUnit (y : Y) :
    (((groupAlgebraUnit R y)⁻¹ : (AddMonoidAlgebra R Y)ˣ) : AddMonoidAlgebra R Y) =
      AddMonoidAlgebra.single (-y) 1 := by
  rw [← groupAlgebraUnit_neg, val_groupAlgebraUnit]

/-- Evaluation `R[T;T⁻¹] → R[Y]` at `T = e_y`. -/
noncomputable abbrev groupAlgebraEval (y : Y) : R[T;T⁻¹] →ₐ[R] AddMonoidAlgebra R Y :=
  laurentEval (groupAlgebraUnit R y)

/-- Evaluation at `e_0 = 1` is evaluation at `1 ∈ R`, followed by `R → R[Y]`. -/
theorem groupAlgebraEval_zero (x : R[T;T⁻¹]) :
    groupAlgebraEval R (0 : Y) x = algebraMap R (AddMonoidAlgebra R Y) (laurentEval 1 x) := by
  have h : Units.map ((Algebra.ofId R (AddMonoidAlgebra R Y) : R →ₐ[R] AddMonoidAlgebra R Y) :
      R →* AddMonoidAlgebra R Y) 1 = groupAlgebraUnit R (0 : Y) := by
    rw [groupAlgebraUnit_zero, map_one]
  rw [← Algebra.ofId_apply, ← AlgHom.comp_apply, comp_laurentEval, h]

theorem groupAlgebraEval_add_T (y z : Y) (k : ℤ) :
    groupAlgebraEval R (y + z) (T k) = groupAlgebraEval R y (T k) * groupAlgebraEval R z (T k) := by
  simp only [laurentEval_T, groupAlgebraUnit_add, mul_zpow, Units.val_mul]

theorem groupAlgebraEval_neg (y : Y) (x : R[T;T⁻¹]) :
    groupAlgebraEval R (-y) x = groupAlgebraEval R y (invert x) := by
  rw [groupAlgebraEval, groupAlgebraUnit_neg, laurentEval_invert]

end TauCeti

namespace Module.Basis

variable {R : Type*} [CommSemiring R] {Y : Type*} [AddCommGroup Y] {κ : Type*}

/-- The algebra map `R[Y] → R` sending `e_(b_j)` to the unit `t_j`, for a `ℤ`-basis `b` of `Y`:
it sends `e_y` to `∏_j t_j ^ (b.repr y j)`. -/
noncomputable def addMonoidAlgebraLift (b : Module.Basis κ ℤ Y) (t : κ → Rˣ) :
    AddMonoidAlgebra R Y →ₐ[R] R :=
  AddMonoidAlgebra.lift R R Y <| (Units.coeHom R).comp
    { toFun := fun y => (b.repr (Multiplicative.toAdd y)).prod fun j c => t j ^ c
      map_one' := by simp
      map_mul' := fun y z => by
        simp only [toAdd_mul, map_add]
        exact Finsupp.prod_add_index' (by simp) fun _ _ _ => zpow_add _ _ _ }

@[simp] theorem addMonoidAlgebraLift_single (b : Module.Basis κ ℤ Y) (t : κ → Rˣ) (y : Y) :
    b.addMonoidAlgebraLift t (AddMonoidAlgebra.single y 1) =
      (((b.repr y).prod fun j c => t j ^ c : Rˣ) : R) := by
  simp [addMonoidAlgebraLift]

@[simp] theorem addMonoidAlgebraLift_single_basis (b : Module.Basis κ ℤ Y) (t : κ → Rˣ) (j : κ) :
    b.addMonoidAlgebraLift t (AddMonoidAlgebra.single (b j) 1) = t j := by
  simp

@[simp] theorem addMonoidAlgebraLift_groupAlgebraEval (b : Module.Basis κ ℤ Y) (t : κ → Rˣ)
    (j : κ) (p : R[T;T⁻¹]) :
    b.addMonoidAlgebraLift t (TauCeti.groupAlgebraEval R (b j) p) =
      TauCeti.laurentEval (t j) p := by
  rw [← AlgHom.comp_apply, TauCeti.comp_laurentEval]
  congr 2
  exact Units.ext (by simp)

end Module.Basis
