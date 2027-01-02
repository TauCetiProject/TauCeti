/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Group.Submonoid.Units

/-!
# Basic API for the general linear group

Supplements to `Mathlib.LinearAlgebra.GeneralLinearGroup.Basic`.

## Main statements

* `IsNilpotent.oneAddLinearEquiv`: the automorphism `1 + n` attached to a nilpotent endomorphism.
* `LinearMap.GeneralLinearGroup.val_ofLinearEquiv`: the endomorphism underlying
  `ofLinearEquiv f` is `f`.
* `LinearMap.GeneralLinearGroup.ofLinearEquiv_one`: `ofLinearEquiv` sends the identity equivalence
  to the identity.
* `LinearMap.GeneralLinearGroup.ofLinearEquiv_pow`: `ofLinearEquiv` sends powers to powers.
* `LinearMap.GeneralLinearGroup.congrLinearEquiv_smul_apply`: transport along a linear equivalence
  `e` is compatible with the actions, `congrLinearEquiv e g • e x = e (g • x)`.
* `LinearMap.GeneralLinearGroup.congrLinearEquiv_toLinearEquiv`: transporting along the linear
  equivalence underlying `h` is conjugation by `h`.
* `Module.End.units_inv_apply_apply`, `Module.End.units_apply_inv_apply`: a unit of `Module.End R M`
  and its inverse undo each other on vectors.
* `Subalgebra.map_units_congrLinearEquiv`: conjugating by a linear equivalence `e` carries the
  units of a subalgebra of `Module.End R M` to the units of its image, a case of
  `Submonoid.units_map_mulEquiv`.
-/

public section

namespace LinearMap.GeneralLinearGroup

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Applying the general linear group equivalence gives the underlying linear equivalence. -/
theorem generalLinearEquiv_apply (g : GeneralLinearGroup R M) :
    generalLinearEquiv R M g = g.toLinearEquiv := rfl

/-- The endomorphism underlying the general-linear-group element of a linear equivalence is that
equivalence. Mathlib's `coe_ofLinearEquiv` records this only for the underlying function. -/
@[simp]
theorem val_ofLinearEquiv (f : M ≃ₗ[R] M) :
    ((ofLinearEquiv f : GeneralLinearGroup R M) : Module.End R M) = f.toLinearMap :=
  LinearMap.ext fun x ↦ congrFun (coe_ofLinearEquiv f) x

/-- The general-linear-group element of the identity equivalence is the identity. -/
@[simp]
theorem ofLinearEquiv_one : ofLinearEquiv (1 : M ≃ₗ[R] M) = (1 : GeneralLinearGroup R M) :=
  Units.ext (LinearMap.ext fun _ ↦ rfl)

/-- `ofLinearEquiv` sends powers to powers. -/
theorem ofLinearEquiv_pow (f : M ≃ₗ[R] M) (n : ℕ) :
    ofLinearEquiv (f ^ n) = (ofLinearEquiv f : GeneralLinearGroup R M) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ofLinearEquiv_one]
  | succ n ih => rw [pow_succ, pow_succ, ofLinearEquiv_mul, ih]

/-- Transport along a linear equivalence `e` is compatible with the actions of the general linear
groups: the transport of `g` sends `e x` to `e (g • x)`. -/
theorem congrLinearEquiv_smul_apply {N : Type*} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N)
    (g : GeneralLinearGroup R M) (x : M) : congrLinearEquiv e g • e x = e (g • x) := by
  simp [Units.smul_def]

/-- Transporting an automorphism along the linear equivalence underlying `h` is conjugation by
`h`. -/
theorem congrLinearEquiv_toLinearEquiv (h g : GeneralLinearGroup R M) :
    congrLinearEquiv h.toLinearEquiv g = h * g * h⁻¹ := by
  refine Units.ext <| LinearMap.ext fun v ↦ ?_
  have hinv : h.toLinearEquiv.symm v = ((h⁻¹ : GeneralLinearGroup R M) : Module.End R M) v := by
    simp [← coe_toLinearEquiv, toLinearEquiv_inv]
  simp [hinv]

end LinearMap.GeneralLinearGroup

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The inverse of a unit `a` of `Module.End R M` undoes `a`. -/
@[simp]
theorem units_inv_apply_apply (a : (Module.End R M)ˣ) (m : M) :
    (↑a⁻¹ : Module.End R M) ((a : Module.End R M) m) = m := by
  rw [← _root_.mul_apply_eq_comp, Units.inv_mul, _root_.one_apply_eq_self]

/-- A unit `a` of `Module.End R M` undoes its inverse. -/
@[simp]
theorem units_apply_inv_apply (a : (Module.End R M)ˣ) (m : M) :
    (a : Module.End R M) ((↑a⁻¹ : Module.End R M) m) = m := by
  rw [← _root_.mul_apply_eq_comp, Units.mul_inv, _root_.one_apply_eq_self]

end Module.End

namespace Subalgebra

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Conjugating by a linear equivalence carries the units of a subalgebra to the units of its
image. -/
theorem map_units_congrLinearEquiv (C : Subalgebra R (Module.End R M)) (e : M ≃ₗ[R] N) :
    (C.toSubmonoid.units).map
        (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom =
      (C.map (e.conjAlgEquiv R : Module.End R M →ₐ[R] Module.End R N)).toSubmonoid.units := by
  -- transport along `e` is the map of unit groups induced by conjugation by `e`
  have h : Units.mapEquiv (e.conjAlgEquiv R : Module.End R M ≃* Module.End R N) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv e := by
    -- both send `g` to the endomorphism `e ∘ g ∘ e⁻¹`
    ext; rfl
  rw [← h, ← Submonoid.units_map_mulEquiv]
  -- the underlying submonoid of `C.map f` is `C.toSubmonoid.map f` by definition
  rfl

end Subalgebra

namespace IsNilpotent

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {n : Module.End R M}

/-- A nilpotent endomorphism `n` gives the automorphism `1 + n`. -/
noncomputable def oneAddLinearEquiv (hn : IsNilpotent n) : M ≃ₗ[R] M :=
  LinearMap.GeneralLinearGroup.toLinearEquiv hn.isUnit_one_add.unit

@[simp] theorem oneAddLinearEquiv_apply (hn : IsNilpotent n) (x : M) :
    hn.oneAddLinearEquiv x = x + n x := by
  rw [oneAddLinearEquiv, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    IsUnit.unit_spec, LinearMap.add_apply, one_apply_eq_self]

@[simp] theorem oneAddLinearEquiv_toLinearMap (hn : IsNilpotent n) :
    hn.oneAddLinearEquiv.toLinearMap = 1 + n :=
  LinearMap.ext fun x => hn.oneAddLinearEquiv_apply x

end IsNilpotent
