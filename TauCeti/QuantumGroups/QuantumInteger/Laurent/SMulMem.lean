/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
import TauCeti.Algebra.Group.Units.Hom

/-!
# Multiples by units of `ℤ[v, v⁻¹]`

Let `K` be a field over `A = ℤ[v, v⁻¹]`. The elements `(-v^d)^n` of `K` are images of units of `A`,
so an `A`-submodule of a `K`-vector space contains `(-v^d)^n x` exactly when it contains `x`. The
analogous stability under `(v^d)^n` is `TauCeti.laurentParameter_pow_zpow_smul_mem`.

## Main results

* `TauCeti.algebraMap_units_zpow_smul_mem_iff`: the statement for the image of any unit.
* `TauCeti.neg_laurentParameter_pow_zpow_smul_mem_iff`: the statement for `(-v^d)^n`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {M σ : Type*} [SetLike σ M] {S : σ} {x : M}

/-- If `u` is a unit of `A` with image `c` in a field `K`, then an `A`-submodule of a `K`-vector
space contains `c^n x` exactly when it contains `x`. -/
theorem algebraMap_units_zpow_smul_mem_iff {A K : Type*} [CommSemiring A] [DivisionRing K]
    [Algebra A K] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower A K M]
    [SMulMemClass σ A M] (u : Aˣ) (n : ℤ) : algebraMap A K u ^ n • x ∈ S ↔ x ∈ S := by
  have h (m : ℤ) {y : M} (hy : y ∈ S) : algebraMap A K u ^ m • y ∈ S := by
    rw [← map_units_zpow, algebraMap_smul]
    exact SMulMemClass.smul_mem _ hy
  refine ⟨fun hx => ?_, h n⟩
  have hu : algebraMap A K u ≠ 0 := (u.isUnit.map (algebraMap A K)).ne_zero
  simpa only [smul_smul, ← zpow_add₀ hu, neg_add_cancel, zpow_zero, one_smul] using h (-n) hx

/-- A `ℤ[v, v⁻¹]`-submodule of a `K`-vector space contains `(-v^d)^n x` exactly when it contains
`x`. -/
theorem neg_laurentParameter_pow_zpow_smul_mem_iff {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
    [AddCommMonoid M] [Module K M] [Module ℤ[T;T⁻¹] M] [IsScalarTower ℤ[T;T⁻¹] K M]
    [SMulMemClass σ ℤ[T;T⁻¹] M] (d : ℕ) (n : ℤ) :
    (-laurentParameter K ^ d) ^ n • x ∈ S ↔ x ∈ S := by
  have h := algebraMap_units_zpow_smul_mem_iff (K := K) (S := S) (x := x)
    (-(isUnit_T (R := ℤ) d).unit) n
  rwa [Units.val_neg, IsUnit.unit_spec, map_neg, algebraMap_T_eq_laurentParameter_zpow,
    zpow_natCast] at h

end TauCeti
