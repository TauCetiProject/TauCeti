/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
import TauCeti.Algebra.Algebra.SMulMem

/-!
# Multiples by powers of `-v^d` in submodules over `ℤ[v, v⁻¹]`

Let `K` be a field over `A = ℤ[v, v⁻¹]`. The elements `(-v^d)^n` of `K` are images of units of `A`,
so an `A`-submodule of a `K`-vector space contains `(-v^d)^n x` exactly when it contains `x`. The
analogous stability under `(v^d)^n` is `TauCeti.laurentParameter_pow_zpow_smul_mem`.

## Main results

* `TauCeti.neg_laurentParameter_pow_zpow_smul_mem_iff`: the statement for `(-v^d)^n`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {M σ : Type*} [SetLike σ M] {S : σ} {x : M}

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
