/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The group of units of a subalgebra

The units of an algebra `A` that lie in a subalgebra `E` together with their inverse form the
subgroup `E.toSubmonoid.units` of `Aˣ`. If `A` is integral over the base ring, for instance a
finite-dimensional algebra over a field, the condition on the inverse is automatic. If `E` is
commutative, so is its group of units.

## Main results

* `Subalgebra.mem_units_iff_val_mem`: in an integral algebra, a unit belongs to the group of units
  of `E` exactly when it lies in `E`.
* `Subalgebra.isMulCommutative_units`: the units of a commutative subalgebra commute.
-/

public section

namespace Subalgebra

/-- A unit of an integral algebra, for instance of a finite-dimensional algebra over a field,
belongs to the group of units of a subalgebra `E` exactly when it lies in `E`. Its inverse then lies
in `E` as well. -/
@[simp]
theorem mem_units_iff_val_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsIntegral R A] (E : Subalgebra R A) {x : Aˣ} :
    x ∈ E.toSubmonoid.units ↔ (x : A) ∈ E := by
  refine ⟨E.val_mem_of_mem_units, fun h ↦ E.mem_units_of_val_mem_inv_val_mem h ?_⟩
  -- Multiply a monic equation of degree `n` for `x⁻¹` by `x ^ (n - 1)`.
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := R) (x⁻¹ : Aˣ).val
  have hpow (i : ℕ) (hi : i < p.natDegree) :
      (x⁻¹ : Aˣ).val ^ i * (x ^ p.natDegree * x⁻¹ : Aˣ) = (x : A) ^ (p.natDegree - 1 - i) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
    rw [show p.natDegree - 1 - i = k by omega, hk]
    norm_cast
    group
  have hsum : ∑ i ∈ Finset.range p.natDegree, p.coeff i • (x : A) ^ (p.natDegree - 1 - i) +
      (x⁻¹ : Aˣ).val = 0 := by
    have h1 := congrArg (· * (x ^ p.natDegree * x⁻¹ : Aˣ).val) hp0
    rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      hp.coeff_natDegree, one_smul] at h1
    simp only [add_mul, Finset.sum_mul, smul_mul_assoc, zero_mul] at h1
    rw [← h1]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [hpow i (Finset.mem_range.1 hi)]
    · norm_cast
      group
  rw [eq_neg_of_add_eq_zero_right hsum]
  exact E.neg_mem (E.sum_mem fun i _ ↦ E.smul_mem (E.pow_mem h _) _)

/-- The units of a commutative subalgebra form a commutative group. -/
instance isMulCommutative_units {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (E : Subalgebra R A) [IsMulCommutative E] : IsMulCommutative E.toSubmonoid.units :=
  .of_setLike_mul_comm fun _ ha _ hb ↦ Units.ext <|
    setLike_mul_comm (s := E) (E.val_mem_of_mem_units ha) (E.val_mem_of_mem_units hb)

end Subalgebra
