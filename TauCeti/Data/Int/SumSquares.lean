/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Ring.Int.Parity
import TauCeti.Data.Int.DivMod

/-!
# Sums of squares of integers

An integer vector has coordinate squares summing to one exactly when it is a signed coordinate
unit `±eᵢ`. The classification `finsuppSum_sq_eq_one_iff` is proved for finitely supported
integer vectors over any index type, and `sum_sq_eq_one_iff` is its corollary for a finite index
type. This separates the arithmetic fact from its applications: the roots of integer lattices,
and the norm-one vectors of the form of a basis over `ℤ` (`Module.Basis.toDual_self_eq_one_iff`).
Likewise the squares sum to two exactly for the vectors `±eᵢ ± eⱼ` with `i ≠ j`
(`finsuppSum_sq_eq_two_iff`), which gives the norm-two vectors of the form of a basis
(`Module.Basis.toDual_self_eq_two_iff`).

Four integers whose squares sum to a multiple of `4` all have the same parity, because
`X ^ 2 % 4 = X % 2`. Two integers whose squares sum to `4 n` are both even, so halving them
writes `n` as a sum of two squares.

By reduction modulo `8` and `4` and descent, `Int.eq_zero_of_mul_sq_eq_sum_three_sq` shows that
`n d² = a² + b² + c²` forces `d = 0` whenever `n ≡ 7` modulo `8`. Taking `n = 7` gives the
lower bound for the Pythagoras number of `ℚ`.
-/

public section

namespace TauCeti

open Finset

/-- A finitely supported integer vector has squares summing to one if and only if it has exactly
one nonzero coordinate, equal to one or minus one. -/
theorem finsuppSum_sq_eq_one_iff {ι : Type*} {z : ι →₀ ℤ} :
    (z.sum fun _ c ↦ c ^ 2) = 1 ↔ ∃ i, z = Finsupp.single i 1 ∨ z = -Finsupp.single i 1 := by
  classical
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rw [Finsupp.sum] at hz
    obtain ⟨i, hmem, hi⟩ := exists_ne_zero_of_sum_ne_zero (hz ▸ one_ne_zero)
    have hsplit := add_sum_erase _ (fun j ↦ z j ^ 2) hmem
    have hnn : 0 ≤ ∑ j ∈ z.support.erase i, z j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg (z j)
    have := sq_nonneg (z i)
    have hsq : z i ^ 2 = 1 := by omega
    have hother {j} (hj : j ≠ i) : z j = 0 := by
      by_contra hzj
      exact hzj <| sq_eq_zero_iff.mp <| (sum_eq_zero_iff_of_nonneg (s := z.support.erase i)
        fun j _ ↦ sq_nonneg (z j)).mp (by omega) j (by simp [hj, hzj])
    refine ⟨i, (sq_eq_one_iff.mp hsq).imp (fun h ↦ ?_) fun h ↦ ?_⟩ <;> ext j <;>
      by_cases hj : j = i <;> simp [h, hj, hother]
  · rintro ⟨i, rfl | rfl⟩ <;> simp [← Finsupp.single_neg]

/-- A finitely supported integer vector has squares summing to two if and only if it has exactly
two nonzero coordinates, each equal to one or minus one. -/
theorem finsuppSum_sq_eq_two_iff {ι : Type*} {z : ι →₀ ℤ} :
    (z.sum fun _ c ↦ c ^ 2) = 2 ↔
      ∃ i j, i ≠ j ∧ ∃ a b : ℤˣ, z = Finsupp.single i (a : ℤ) + Finsupp.single j (b : ℤ) := by
  classical
  have hsum (i : ι) (z : ι →₀ ℤ) :
      (z.sum fun _ c ↦ c ^ 2) = z i ^ 2 + (z.erase i).sum fun _ c ↦ c ^ 2 :=
    (z.add_sum_erase' i (fun _ c ↦ c ^ 2) fun _ ↦ zero_pow two_ne_zero).symm
  constructor
  · intro hz
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      simp [show z = 0 from Finsupp.ext h] at hz
    have hnn : 0 ≤ (z.erase i).sum fun _ c ↦ c ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
    rw [hsum i z] at hz
    -- The square of `z i` is a nonzero square at most two, so it is one.
    have hsq : z i ^ 2 = 1 := Int.sq_eq_one_of_sq_le_three (by omega) hi
    obtain ⟨a, ha⟩ : IsUnit (z i) := Int.isUnit_iff.2 (sq_eq_one_iff.1 hsq)
    have herase : ((z.erase i).sum fun _ c ↦ c ^ 2) = 1 := by omega
    obtain ⟨j, hj⟩ := finsuppSum_sq_eq_one_iff.1 herase
    obtain ⟨b, hb⟩ : ∃ b : ℤˣ, z.erase i = Finsupp.single j (b : ℤ) :=
      hj.elim (fun h ↦ ⟨1, by simpa using h⟩) fun h ↦ ⟨-1, by simpa [Finsupp.single_neg] using h⟩
    refine ⟨i, j, ?_, a, b, by rw [ha, ← hb, Finsupp.single_add_erase]⟩
    rintro rfl
    exact b.ne_zero (by simpa using (DFunLike.congr_fun hb i).symm)
  · rintro ⟨i, j, hij, a, b, rfl⟩
    rw [hsum i, Finsupp.erase_add, Finsupp.erase_single, zero_add,
      Finsupp.erase_single_ne hij]
    simp [hij, ← Units.val_pow_eq_pow_val]

/-- An integer vector has squares summing to one if and only if it has exactly one nonzero
coordinate, equal to one or minus one. -/
theorem sum_sq_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ι → ℤ} :
    ∑ i, z i ^ 2 = 1 ↔ ∃ i, z = Pi.single i 1 ∨ z = -Pi.single i 1 := by
  have h := finsuppSum_sq_eq_one_iff (z := Finsupp.equivFunOnFinite.symm z)
  rw [Finsupp.sum_fintype _ _ fun _ ↦ zero_pow two_ne_zero] at h
  simpa only [← DFunLike.coe_fn_eq, Finsupp.coe_equivFunOnFinite_symm, FunLike.coe_neg,
    Finsupp.coe_single] using h

/-- If the squares of four integers `A, B, C, D` sum to a multiple of `4`, then `B`, `C` and `D`
have the same parity as `A`. -/
theorem exists_eq_add_two_mul_of_four_dvd_sq_add_sq_add_sq_add_sq {A B C D : ℤ}
    (h : 4 ∣ A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) :
    ∃ b c d : ℤ, B = A + 2 * b ∧ C = A + 2 * c ∧ D = A + 2 * d := by
  have := Int.sq_emod_four A
  have := Int.sq_emod_four B
  have := Int.sq_emod_four C
  have := Int.sq_emod_four D
  exact ⟨(B - A) / 2, (C - A) / 2, (D - A) / 2, by omega, by omega, by omega⟩

/-- If the squares of two integers `a` and `b` sum to `4 n`, then `a` and `b` are even and
`(a / 2)² + (b / 2)² = n`. -/
theorem div_two_sq_add_div_two_sq_of_sq_add_sq_eq_four_mul {a b n : ℤ}
    (h : a ^ 2 + b ^ 2 = 4 * n) : (a / 2) ^ 2 + (b / 2) ^ 2 = n := by
  have := Int.sq_emod_four a
  have := Int.sq_emod_four b
  obtain ⟨k, rfl⟩ : 2 ∣ a := by omega
  obtain ⟨m, rfl⟩ : 2 ∣ b := by omega
  rw [Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [mul_pow, mul_pow, show (2 : ℤ) ^ 2 = 4 from rfl] at h
  omega

end TauCeti

/-- If `n ≡ 7` modulo `8` and `n d²` is a sum of three integer squares, then `d = 0`. -/
theorem Int.eq_zero_of_mul_sq_eq_sum_three_sq {n a b c d : ℤ} (hn : n % 8 = 7)
    (h : n * d ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) : d = 0 := by
  induction hdabs : d.natAbs using Nat.strong_induction_on generalizing a b c d with
  | _ m ih =>
  by_contra hd
  have hd₂ : 2 ∣ d := by
    have hmod := Int.mul_emod n (d ^ 2) 8
    rw [hn] at hmod
    have := Int.sq_emod_four d
    have := Int.sq_emod_eight a
    have := Int.sq_emod_eight b
    have := Int.sq_emod_eight c
    have := Int.sq_emod_eight d
    omega
  obtain ⟨d', rfl⟩ := hd₂
  rw [mul_pow, show (2 : ℤ) ^ 2 = 4 from rfl, mul_left_comm n 4] at h
  obtain ⟨a', b', c', ha, hb, hc⟩ :=
    TauCeti.exists_eq_add_two_mul_of_four_dvd_sq_add_sq_add_sq_add_sq
      (A := 0) (B := a) (C := b) (D := c) (by omega)
  simp only [zero_add] at ha hb hc
  subst a b c
  simp only [mul_pow, show (2 : ℤ) ^ 2 = 4 from rfl] at h
  exact hd (by rw [ih d'.natAbs (by omega) (a := a') (b := b') (c := c') (by omega) rfl, mul_zero])
