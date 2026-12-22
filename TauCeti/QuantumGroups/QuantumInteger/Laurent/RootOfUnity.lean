/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# Values of Laurent quantum integers and roots of unity

Let `[n]_u` be the value at a unit `u` of a commutative ring of the Laurent polynomial `[n]_v`
(`TauCeti.laurentQuantumInteger`), for an integer `n`. This file proves the product formula
`[m n]_u = [m]_u [n]_{u^m}`, and, when the ring is a domain and `u² ≠ 1`, that `[n]_u` vanishes
exactly when `(u²)ⁿ = 1` and that `[n + m]_u = u^m [n]_u` when `(u²)^m = 1`.

For natural numbers `n`, the vanishing criterion at the loop parameter `δ = u + u⁻¹` is
`TauCeti.qInt_add_inv_eq_zero_iff`.

## Main results

* `TauCeti.laurentEval_laurentQuantumInteger_natCast_mul`: `[m n]_u = [m]_u [n]_{u^m}`.
* `TauCeti.laurentEval_laurentQuantumInteger_eq_zero_iff`: `[n]_u = 0 ↔ (u²)ⁿ = 1`.
* `TauCeti.laurentEval_laurentQuantumInteger_add`: `[n + m]_u = u^m [n]_u` when `(u²)^m = 1`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {A : Type*} [CommRing A]

/-- `u - u⁻¹` is nonzero when `u² ≠ 1`. -/
theorem sub_inv_ne_zero_of_sq_ne_one {u : Aˣ} (hu : u ^ 2 ≠ 1) :
    (u : A) - (u⁻¹ : Aˣ) ≠ 0 := fun h ↦ hu <| by
  rw [pow_two, mul_eq_one_iff_eq_inv]
  exact Units.ext (sub_eq_zero.mp h)

/-- **The product formula for quantum integers**: `[m n]_u = [m]_u [n]_{u^m}`. -/
theorem laurentEval_laurentQuantumInteger_natCast_mul (u : Aˣ) (m : ℕ) (n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (m * n)) =
      laurentEval (R := ℤ) u (laurentQuantumInteger m) *
        laurentEval (R := ℤ) (u ^ m) (laurentQuantumInteger n) := by
  -- It is enough to prove this for `u = T` in `ℤ[T;T⁻¹]`, where `T - T⁻¹` can be cancelled.
  have h : laurentQuantumInteger (m * n) =
      laurentQuantumInteger m * laurentEval (genericUnit ℤ ^ m) (laurentQuantumInteger n) := by
    refine mul_left_cancel₀ (T_sub_T_ne_zero (R := ℤ) (show (1 : ℤ) ≠ -1 by decide)) ?_
    have h1 := sub_inv_mul_laurentEval_laurentQuantumInteger (genericUnit ℤ ^ m) n
    rw [← mul_assoc, T_sub_T_neg_mul_laurentQuantumInteger, T_sub_T_neg_mul_laurentQuantumInteger]
    simpa [← zpow_natCast, ← zpow_mul, ← zpow_neg] using h1.symm
  have hu : Units.map (laurentEval (R := ℤ) u : ℤ[T;T⁻¹] →* A) (genericUnit ℤ ^ m) = u ^ m :=
    Units.ext (by simp)
  rw [h, map_mul, ← AlgHom.comp_apply (laurentEval (R := ℤ) u), comp_laurentEval, hu]

private theorem zpow_neg_eq_zpow_iff {G : Type*} [CommGroup G] (u : G) (m : ℤ) :
    u ^ (-m) = u ^ m ↔ (u ^ 2) ^ m = 1 := by
  rw [zpow_neg, eq_comm, ← mul_eq_one_iff_eq_inv, ← zpow_add, ← two_mul, zpow_mul, zpow_ofNat]

variable [IsDomain A]

/-- **The zeros of the quantum integers**: in a domain, if `u² ≠ 1`, then `[n]_u = 0` exactly when
`(u²)ⁿ = 1`. If `u² = 1`, then `[n]_u = ±n`. -/
theorem laurentEval_laurentQuantumInteger_eq_zero_iff {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger n) = 0 ↔ (u ^ 2) ^ n = 1 := by
  rw [← mul_eq_zero_iff_left (sub_inv_ne_zero_of_sq_ne_one hu),
    sub_inv_mul_laurentEval_laurentQuantumInteger, sub_eq_zero, Units.val_inj, eq_comm,
    zpow_neg_eq_zpow_iff]

/-- **The quantum integers are periodic up to sign**: in a domain, if `u² ≠ 1` and `(u²)^m = 1`,
then `[n + m]_u = u^m [n]_u`, where `u^m = ±1`. -/
theorem laurentEval_laurentQuantumInteger_add {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ) {m : ℤ}
    (hm : (u ^ 2) ^ m = 1) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (n + m)) =
      ((u ^ m : Aˣ) : A) * laurentEval (R := ℤ) u (laurentQuantumInteger n) := by
  rw [laurentQuantumInteger_add, map_add, map_mul, map_mul, laurentEval_T, laurentEval_T,
    (laurentEval_laurentQuantumInteger_eq_zero_iff hu m).mpr hm, mul_zero, zero_add,
    (zpow_neg_eq_zpow_iff u m).mpr hm]

end TauCeti
