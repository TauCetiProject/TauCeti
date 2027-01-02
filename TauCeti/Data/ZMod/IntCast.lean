/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Integer casts and Euclidean division of translated indices in `ZMod p`

Facts about the cast of integers into `ZMod p`. The least nonnegative residue of an integer
modulo `p` reduces to that integer in `ZMod p` (`ZMod.natCast_toNat_emod`). Bézout's identity
`c q + d p = 1`, read in `ZMod p`, says that `c` is an inverse of `q`
(`ZMod.intCast_mul_intCast_eq_one`). Weighting each
point `j ∈ ZMod p` by `j`, the weighted sum of the differences `f (j - d) - f j` of an
integer-valued `f` is `d` times the total of `f` (`ZMod.sum_intCast_sub_mul`). Since a nonzero
integer of absolute value less than `p` stays nonzero in `ZMod p`
(`TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt` with `w = 0`), finitely many nonzero integers
all stay nonzero in `ZMod p` for every large enough `p` (`ZMod.exists_forall_intCast_ne_zero`).
A prime `p` at which a nonzero integer vanishes in `ZMod p` is one of its prime factors
(`ZMod.mem_primeFactors_natAbs_of_intCast_eq_zero`).
`ZMod.val_add_intCast_add_mul_ediv` recovers the translated index from the integer
quotient and the least nonnegative residue. A rational number whose denominator is prime to `m` has
a residue modulo `m`, which can be computed from any multiple of the denominator that is prime to
`m` (`ZMod.inv_mul_num_natCast_mul`).
-/

public section

namespace ZMod

/-- Euclidean division of a translated cyclic index gives its canonical residue. -/
theorem val_add_intCast_add_mul_ediv {m : ℕ} [NeZero m] (a : ℤ) (i : ZMod m) :
    ((i + a).val : ℤ) + m * ((a + i.val) / (m : ℤ)) = a + i.val := by
  have h := ZMod.val_intCast (n := m) (a + i.val)
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_comm (a : ZMod m)] at h
  rw [h, Int.emod_add_mul_ediv]

variable {p : ℕ}

/-- The least nonnegative residue of an integer `x` modulo `p` reduces to `x` in `ZMod p`. -/
theorem natCast_toNat_emod [NeZero p] (x : ℤ) : (((x % p).toNat : ℕ) : ZMod p) = x := by
  rw [natCast_toNat _ (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne p))), intCast_mod]

/-- Bézout's identity `c q + d p = 1`, read in `ZMod p`: `c q = 1`. -/
theorem intCast_mul_intCast_eq_one {c d q : ℤ} (h : c * q + d * p = 1) :
    (c : ZMod p) * q = 1 := by
  simpa using congrArg ((↑) : ℤ → ZMod p) h

/-- Weighting each point `j` by `j ∈ ZMod p`, the weighted sum of `f (j - d) - f j` is `d` times
the total of `f`. -/
theorem sum_intCast_sub_mul [NeZero p] (d : ZMod p) (f : ZMod p → ℤ) :
    ∑ j, ((f (j - d) : ZMod p) - f j) * j = d * ∑ j, (f j : ZMod p) := by
  have h : ∑ j, (f (j - d) : ZMod p) * j = ∑ j, (f j : ZMod p) * (j + d) :=
    Fintype.sum_equiv (Equiv.subRight d) _ _ fun j ↦ by simp
  simp only [sub_mul, Finset.sum_sub_distrib, h, mul_add, Finset.sum_add_distrib,
    add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Finitely many nonzero integers all stay nonzero in `ZMod p` for every large enough `p`. -/
theorem exists_forall_intCast_ne_zero {ι : Type*} [Finite ι] {c : ι → ℤ} (hc : ∀ j, c j ≠ 0) :
    ∃ M₀ : ℕ, ∀ q : ℕ, M₀ < q → ∀ j, (c j : ZMod q) ≠ 0 := by
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le fun j ↦ (c j).natAbs
  exact ⟨M₀, fun q hq j h ↦ hc j <| TauCeti.ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (w := 0)
    (by simpa using (hM₀ j).trans_lt hq) (by simpa using h)⟩

/-- A prime `p` at which a nonzero integer `n` vanishes in `ZMod p` is a prime factor of `n`. -/
theorem mem_primeFactors_natAbs_of_intCast_eq_zero (hp : p.Prime) {n : ℤ} (hn : n ≠ 0)
    (h : (n : ZMod p) = 0) : p ∈ n.natAbs.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp ((intCast_zmod_eq_zero_iff_dvd n p).mp h),
    Int.natAbs_ne_zero.mpr hn⟩

/-- **Rational numbers modulo `m`.** Let `d` be prime to `m` and a multiple of the denominator of
`x`. Then the residue `d⁻¹ (d x)` modulo `m` does not depend on `d`: it is the numerator of `x`
times the inverse of its denominator. -/
theorem inv_mul_num_natCast_mul {d m : ℕ} (hm : m.Coprime d) {x : ℚ} (hx : x.den ∣ d) :
    (d : ZMod m)⁻¹ * ((d * x).num : ZMod m) = x.num * (x.den : ZMod m)⁻¹ := by
  have hden : (x.den : ZMod m) * (x.den : ZMod m)⁻¹ = 1 :=
    coe_mul_inv_eq_one _ (hm.coprime_dvd_right hx).symm
  have hd : (d : ZMod m) * (d : ZMod m)⁻¹ = 1 := coe_mul_inv_eq_one _ hm.symm
  obtain ⟨t, rfl⟩ := hx
  have hnum : (((x.den * t : ℕ) : ℚ) * x).num = t * x.num := by
    have h : ((x.den * t : ℕ) : ℚ) * x = ((t * x.num : ℤ) : ℚ) := by
      push_cast
      linear_combination (t : ℚ) * Rat.den_mul_eq_num x
    rw [h, Rat.num_intCast]
  rw [hnum]
  push_cast at hd ⊢
  linear_combination (x.num : ZMod m) * (x.den : ZMod m)⁻¹ * hd -
    (t : ZMod m) * x.num * ((x.den : ZMod m) * t)⁻¹ * hden

end ZMod
