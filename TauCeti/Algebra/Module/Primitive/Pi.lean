/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.Unimodular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.LinearAlgebra.Unimodular.Gcd

/-!
# Primitive vectors in `ℤⁿ` and columns of unimodular matrices

A vector of an integer module is primitive (`TauCeti.IsPrimitive`) exactly when it is unimodular
over `ℤ` (`Module.IsUnimodular`). For a finite coordinate vector this means that its entries have
greatest common divisor one. Invertible integer matrices preserve primitivity, so their columns are
primitive; conversely, as soon as there are two coordinates, every primitive vector is a prescribed
column of an integer matrix of determinant one.

## Main results

* `TauCeti.isPrimitive_iff_isUnimodular`: primitivity is unimodularity over `ℤ`.
* `TauCeti.isPrimitive_pi_iff_gcd_eq_one`: a finite integer vector is primitive exactly when the
  gcd of its entries is one.
* `Matrix.GeneralLinearGroup.isPrimitive_mulVec_iff`: invertible integer matrices preserve and
  reflect primitivity.
* `TauCeti.IsPrimitive.exists_specialLinearGroup_mulVec_single_eq`: a primitive vector with at
  least two coordinates is any prescribed column of a matrix in `SL(n, ℤ)`.
-/

public section

open Matrix

namespace TauCeti

/-- A vector of an integer module is primitive exactly when it is unimodular over `ℤ`. -/
theorem isPrimitive_iff_isUnimodular {M : Type*} [AddCommGroup M] [Module ℤ M] {v : M} :
    IsPrimitive v ↔ Module.IsUnimodular ℤ v := by
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact isPrimitive_def.trans Module.isUnimodular_iff.symm

variable {n : Type*} [Fintype n]

/-- A finite integer vector is primitive exactly when its entries have greatest common divisor
one. -/
theorem isPrimitive_pi_iff_gcd_eq_one {v : n → ℤ} : IsPrimitive v ↔ Finset.univ.gcd v = 1 :=
  isPrimitive_iff_isUnimodular.trans Module.isUnimodular_pi_iff_gcd_eq_one

variable [DecidableEq n]

/-- An invertible integer matrix preserves and reflects primitivity of coordinate vectors. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.isPrimitive_mulVec_iff (A : GL n ℤ) {v : n → ℤ} :
    IsPrimitive ((A : Matrix n n ℤ) *ᵥ v) ↔ IsPrimitive v := by
  simp_rw [isPrimitive_iff_isUnimodular, GeneralLinearGroup.isUnimodular_mulVec_iff]

/-- **Completion of primitive vectors.** As soon as there are two coordinates, a primitive integer
vector is the `p`-th column of an integer matrix of determinant one, for each index `p`. -/
theorem IsPrimitive.exists_specialLinearGroup_mulVec_single_eq [Nontrivial n] {v : n → ℤ}
    (hv : IsPrimitive v) (p : n) :
    ∃ A : SpecialLinearGroup n ℤ, (A : Matrix n n ℤ) *ᵥ Pi.single p 1 = v := by
  obtain ⟨e, he, h⟩ :=
    exists_mem_elementarySubgroup_mulVec_single_eq (isPrimitive_iff_isUnimodular.mp hv) p
  have hdet : (e : Matrix n n ℤ).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, MonoidHom.mem_ker.mp (elementarySubgroup_le_ker_det he),
      Units.val_one]
  exact ⟨.mk e hdet, by rwa [SpecialLinearGroup.coe_mk]⟩

end TauCeti
