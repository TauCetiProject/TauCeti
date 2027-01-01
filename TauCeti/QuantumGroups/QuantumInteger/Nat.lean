/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import TauCeti.Algebra.Field.Basic

/-!
# Quantum dimensions as finite weight sums

The quotient defining `quantumInteger` loses the dimension at the parameters ±1.
`quantumNat` evaluates the Laurent sum instead. For a nonzero parameter it agrees
with the Chebyshev polynomial `qInt`, including at both exceptional points.
-/

public section

namespace TauCeti

section
variable {R : Type*} [DivisionSemiring R]

/-- The symmetric quantum natural number, without division by the Weyl denominator.
At zero we use the ambient convention for integer powers of zero. -/
def quantumNat (n : ℕ) (v : R) : R :=
  ∑ j ∈ Finset.range n, v ^ (2 * (j : ℤ) + 1 - n)

theorem quantumNat_def (n : ℕ) (v : R) :
    quantumNat n v = ∑ j ∈ Finset.range n, v ^ (2 * (j : ℤ) + 1 - n) := by
  rfl

/-- Ring homomorphisms preserve the quantum dimension, including at the zero parameter. -/
@[simp]
theorem map_quantumNat {S F : Type*} [DivisionSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) (v : R) : f (quantumNat n v) = quantumNat n (f v) := by
  simp only [quantumNat_def, map_sum, map_zpow₀]

@[simp] theorem quantumNat_zero (v : R) : quantumNat 0 v = 0 := by
  simp [quantumNat]

@[simp] theorem quantumNat_one (v : R) : quantumNat 1 v = 1 := by
  simp [quantumNat]

@[simp] theorem quantumNat_two (v : R) : quantumNat 2 v = v + v⁻¹ := by
  norm_num [quantumNat, Finset.sum_range_succ, add_comm]

@[simp] theorem quantumNat_one_right (n : ℕ) :
    quantumNat n (1 : R) = n := by
  simp [quantumNat]

/-- The quantum natural number is invariant under inversion of the parameter. -/
@[simp] theorem quantumNat_inv (n : ℕ) (v : R) : quantumNat n v⁻¹ = quantumNat n v := by
  rw [quantumNat, quantumNat, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inv_zpow, ← zpow_neg]
  congr 1
  simp only [Finset.mem_range] at hj
  omega

/-- A positive color has positive quantum dimension at every positive parameter. -/
theorem quantumNat_pos [LinearOrder R] [IsStrictOrderedRing R] {v : R} (hv : 0 < v)
    {n : ℕ} (hn : 0 < n) : 0 < quantumNat n v := by
  rw [quantumNat_def]
  exact Finset.sum_pos (fun _ _ => zpow_pos hv _) (Finset.nonempty_range_iff.mpr hn.ne')

end

variable {K : Type*} [Field K]

/-- At every nonzero parameter the weight sum is the Chebyshev quantum integer. -/
theorem quantumNat_eq_qInt (n : ℕ) {v : K} (hv : v ≠ 0) :
    quantumNat n v = qInt K (v + v⁻¹) n := by
  simpa only [quantumNat, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_mk0] using (qInt_add_inv_eq_sum (Units.mk0 v hv) n).symm

@[simp] theorem quantumNat_neg_one_right (n : ℕ) :
    quantumNat n (-1 : K) = (-1 : K) ^ (n + 1) * n := by
  rw [quantumNat_eq_qInt n (by simp), inv_neg, inv_one, ← neg_add, one_add_one_eq_two,
    qInt_neg_two_left]

/-- Away from the zeros of the Weyl denominator we recover the quotient formula. -/
theorem quantumNat_eq_quantumInteger (n : ℕ) {v : K} (hv : v ≠ 0) (hs : v ^ 2 ≠ 1) :
    quantumNat n v = quantumInteger v n := by
  have hd : v - v⁻¹ ≠ 0 := (sub_inv_eq_zero_iff hv).not.mpr hs
  rw [quantumNat_def, quantumInteger_natCast_eq_sum hd]

/-- Clearing the Weyl denominator works even at exceptional parameters. -/
theorem sub_inv_mul_quantumNat (n : ℕ) (v : K) :
    (v - v⁻¹) * quantumNat n v = v ^ n - v⁻¹ ^ n := by
  by_cases hv : v = 0
  · simp [hv]
  rw [quantumNat_eq_qInt n hv]
  simpa only [Units.val_inv_eq_inv_val, Units.val_mk0] using
    sub_inv_mul_qInt_add_inv (Units.mk0 v hv) n

/-- The vanishing criterion in terms of the square of the parameter. -/
theorem quantumNat_eq_zero_iff (n : ℕ) {v : K} (hv : v ≠ 0) (hs : v ^ 2 ≠ 1) :
    quantumNat n v = 0 ↔ (v ^ 2) ^ n = 1 := by
  rw [quantumNat_eq_quantumInteger n hv hs, quantumInteger_eq_zero_iff hv, zpow_mul,
    zpow_natCast, zpow_ofNat]

/-- If the square of the parameter has order ℓ other than one, precisely the
multiples of ℓ have zero quantum dimension. -/
theorem quantumNat_eq_zero_iff_dvd (n : ℕ) {v : K} (hv : v ≠ 0) {ℓ : ℕ}
    (h : IsPrimitiveRoot (v ^ 2) ℓ) (hℓ : ℓ ≠ 1) : quantumNat n v = 0 ↔ ℓ ∣ n := by
  have hs : v ^ 2 ≠ 1 := fun e => hℓ (IsPrimitiveRoot.one_left_iff.mp (e ▸ h))
  rw [quantumNat_eq_zero_iff n hv hs, h.pow_eq_one_iff_dvd]

end TauCeti
