/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic

/-!
# Laurent evaluation into group algebras

For a commutative semiring `R` and an additive commutative group `Y`, every `y ∈ Y` gives a unit
`e_y` of the group algebra `R[Y]`, and so an evaluation `R[T;T⁻¹] → R[Y]` at `T = e_y`. Composed
with the basis character `Module.Basis.addMonoidAlgebraLift b t`, evaluation at `e_(b_j)` becomes
evaluation at the unit `t_j` (`Module.Basis.addMonoidAlgebraLift_groupAlgebraEval`).

## Main definitions

* `TauCeti.groupAlgebraEval R y`: evaluation `R[T;T⁻¹] → R[Y]` at `T = e_y`; along an additive
  map `s : Y → ℤ` it becomes evaluation at `T^(s y)` (`mapDomainAlgHom_groupAlgebraEval`).

## Main results

* `TauCeti.algebraMap_eq_laurentEval`: the algebra map of a `ℤ[T;T⁻¹]`-algebra is evaluation at the
  image of `T`.
* `TauCeti.groupAlgebraEval_map`: along an additive map `f : Y → Z`, evaluation at `e_y` becomes
  evaluation at `e_(f y)`.
-/

public section

open LaurentPolynomial

namespace TauCeti

/-- If `T` maps to the unit `u` of a `ℤ[T;T⁻¹]`-algebra `A`, then the algebra map `ℤ[T;T⁻¹] → A` is
evaluation at `u`. -/
theorem algebraMap_eq_laurentEval {A : Type*} [Ring A] [Algebra ℤ[T;T⁻¹] A] (u : Aˣ)
    (h : algebraMap ℤ[T;T⁻¹] A (T 1) = u) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] A p = laurentEval u p :=
  DFunLike.congr_fun (laurentEval_unique u (algebraMap ℤ[T;T⁻¹] A).toIntAlgHom h) p

variable (R : Type*) [CommSemiring R] {Y : Type*} [AddCommGroup Y]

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

/-- Evaluation at `T = e_(f y)`, for an additive map `f`, is evaluation at `T = e_y` followed by the
map `e_y ↦ e_(f y)` of group algebras. -/
theorem groupAlgebraEval_map {Z : Type*} [AddCommGroup Z] (f : Y →+ Z) (y : Y) (p : R[T;T⁻¹]) :
    groupAlgebraEval R (f y) p =
      AddMonoidAlgebra.mapDomainAlgHom R R f (groupAlgebraEval R y p) := by
  have h : Units.map (AddMonoidAlgebra.mapDomainAlgHom R R f :
      AddMonoidAlgebra R Y →* AddMonoidAlgebra R Z) (groupAlgebraUnit R y) =
        groupAlgebraUnit R (f y) :=
    Units.ext (by simp)
  rw [groupAlgebraEval, ← h, ← comp_laurentEval, AlgHom.comp_apply]

theorem mapDomainAlgHom_single_one (s : Y →+ ℤ) (y : Y) :
    AddMonoidAlgebra.mapDomainAlgHom R R s (AddMonoidAlgebra.single y 1) = T (s y) := by
  simp [single_eq_C_mul_T]

/-- Sending `e_y` to `T^(s y)` along an additive map `s : Y → ℤ` turns evaluation at `T = e_y` into
evaluation at `T = T^(s y)`. -/
theorem mapDomainAlgHom_groupAlgebraEval (s : Y →+ ℤ) (y : Y) (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapDomainAlgHom R R s (groupAlgebraEval R y p) =
      laurentEval (genericUnit R ^ s y) p := by
  rw [← AlgHom.comp_apply, comp_laurentEval]
  congr 2
  refine Units.ext ?_
  rw [genericUnit_zpow_val, Units.coe_map, MonoidHom.coe_ofClass, val_groupAlgebraUnit,
    mapDomainAlgHom_single_one]

end TauCeti

namespace Module.Basis

variable {R : Type*} [CommSemiring R] {Y : Type*} [AddCommGroup Y] {κ : Type*}

@[simp] theorem addMonoidAlgebraLift_groupAlgebraEval (b : Module.Basis κ ℤ Y) (t : κ → Rˣ)
    (j : κ) (p : R[T;T⁻¹]) :
    b.addMonoidAlgebraLift t (TauCeti.groupAlgebraEval R (b j) p) =
      TauCeti.laurentEval (t j) p := by
  rw [← AlgHom.comp_apply, TauCeti.comp_laurentEval]
  congr 2
  exact Units.ext (by simp)

end Module.Basis
