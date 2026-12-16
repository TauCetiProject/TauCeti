/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.RingTheory.LaurentSeries.RamificationIndex
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion

/-!
# The divisor poset and its Möbius function

The positive integers ordered by divisibility are the type `TauCeti.RamificationIndex`. This file
makes the order decidable and locally finite, the interval `[a, b]` being the set of the divisors
of `b` that are multiples of `a`, and computes its Möbius function: `μ(m, n) = μ(n / m)` if
`m ∣ n`, where the right side is the number-theoretic Möbius function, and `μ(m, n) = 0` otherwise.

The proof applies Möbius inversion on the poset (`IncidenceAlgebra.sum_Iic_eq_iff`) to the identity
`∑_{m ∣ d ∣ n} μ(d / m) = [m = n]`.

## Main definitions

* `TauCeti.RamificationIndex.divisors`: the divisors of `n`, as a finite set in the divisor poset.
* Instances `DecidableEq`, `DecidableLE` and `LocallyFiniteOrder` on `TauCeti.RamificationIndex`.

## Main results

* `TauCeti.RamificationIndex.mem_divisors`, `TauCeti.RamificationIndex.Iic_eq_divisors`: the
  divisors of `n` are the elements below `n`.
* `TauCeti.RamificationIndex.mu_apply`: the Möbius function of the divisor poset.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.8.4, pp. 267–268.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Mobius.lean`,
  <https://github.com/bjbraams/lean-COMB>, which treats its own type of positive integers ordered
  by divisibility.
-/

public section

open Finset

namespace TauCeti.RamificationIndex

instance : DecidableEq RamificationIndex := fun a b ↦
  decidable_of_iff (a.toPNat = b.toPNat) RamificationIndex.ext_iff.symm

instance : DecidableLE RamificationIndex := fun a b ↦
  decidable_of_iff ((a.toPNat : ℕ) ∣ b.toPNat) (by rw [le_iff_dvd, PNat.dvd_iff])

/-- The divisors of `n`, as a finite set of elements of the divisor poset. -/
def divisors (n : RamificationIndex) : Finset RamificationIndex :=
  (n.toPNat : ℕ).divisors.attach.map
    ⟨fun d ↦ ⟨⟨d.val, Nat.pos_of_mem_divisors d.property⟩⟩, fun d d' h ↦
      Subtype.ext (by injection h with h; exact congrArg PNat.val h)⟩

/-- The divisors of `n` are the elements below `n`. -/
@[simp]
theorem mem_divisors {a n : RamificationIndex} : a ∈ divisors n ↔ a ≤ n := by
  rw [le_iff_dvd, PNat.dvd_iff, divisors, mem_map]
  constructor
  · rintro ⟨d, -, rfl⟩
    exact Nat.dvd_of_mem_divisors d.property
  · intro h
    exact ⟨⟨a.toPNat, Nat.mem_divisors.2 ⟨h, n.toPNat.ne_zero⟩⟩, mem_attach _ _, rfl⟩

/-- A sum over `divisors n` is a sum over the natural number divisors of `n`. -/
theorem sum_divisors {M : Type*} [AddCommMonoid M] (n : RamificationIndex) (f : ℕ → M) :
    ∑ a ∈ divisors n, f a.toPNat = ∑ d ∈ (n.toPNat : ℕ).divisors, f d := by
  rw [divisors, sum_map]
  exact sum_attach _ f

/-- The intervals of the divisor poset: `[a, b]` is the set of the divisors of `b` that are
multiples of `a`. -/
instance : LocallyFiniteOrder RamificationIndex :=
  LocallyFiniteOrder.ofIcc RamificationIndex (fun a b ↦ (divisors b).filter (a ≤ ·)) fun a b x ↦ by
    rw [mem_filter, mem_divisors, and_comm]

/-- The principal order ideal of `n` in the divisor poset is the set of the divisors of `n`. -/
theorem Iic_eq_divisors (n : RamificationIndex) : Iic n = divisors n := by
  ext
  rw [mem_Iic, mem_divisors]

/-- For `n` positive, the sum of `μ(d / m)` over the multiples `d` of `m` that divide `n` is
`1` if `m = n` and `0` otherwise. -/
private theorem sum_divisors_ite_moebius {𝕜 : Type*} [Ring 𝕜] (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (if m ∣ d then (ArithmeticFunction.moebius (d / m) : 𝕜) else 0) =
      if m = n then 1 else 0 := by
  by_cases hmn : m ∣ n
  · obtain ⟨k, rfl⟩ := hmn
    have hm : 0 < m := Nat.pos_of_mul_pos_right hn
    have hk : ∑ e ∈ k.divisors, (ArithmeticFunction.moebius e : 𝕜) = if k = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.one_apply, ← ArithmeticFunction.coe_moebius_mul_coe_zeta,
        ArithmeticFunction.coe_mul_zeta_apply]
      simp
    have hk1 : m = m * k ↔ k = 1 := by simp [hm.ne']
    rw [← sum_filter, if_congr hk1 rfl rfl, ← hk]
    refine (sum_nbij' (m * ·) (· / m) (fun e he ↦ ?_) (fun d hd ↦ ?_) (fun e _ ↦ ?_)
      (fun d hd ↦ ?_) fun e _ ↦ ?_).symm
    · simp_all [Nat.mul_dvd_mul_iff_left, hm.ne']
    · obtain ⟨hd, e, rfl⟩ := mem_filter.1 hd
      simp_all [Nat.mul_dvd_mul_iff_left]
    · exact Nat.mul_div_cancel_left e hm
    · exact Nat.mul_div_cancel' (mem_filter.1 hd).2
    · rw [Nat.mul_div_cancel_left e hm]
  · rw [ite_eq_right fun h ↦ hmn h.dvd, sum_eq_zero fun d hd ↦ ite_eq_right fun h ↦ hmn ?_]
    exact h.trans (Nat.dvd_of_mem_divisors hd)

/-- The Möbius function of the divisor poset is the number-theoretic Möbius function of the
quotient: `μ(m, n) = μ(n / m)` if `m ∣ n`, and `μ(m, n) = 0` otherwise. -/
theorem mu_apply {𝕜 : Type*} [Ring 𝕜] (m n : ℕ+) :
    IncidenceAlgebra.mu 𝕜 (⟨m⟩ : RamificationIndex) ⟨n⟩ =
      if (m : ℕ) ∣ n then (ArithmeticFunction.moebius ((n : ℕ) / m) : 𝕜) else 0 := by
  -- Invert `∑_{d ∣ x} [m ∣ d] μ(d / m) = [m = x]` over the divisor poset.
  have h := (IncidenceAlgebra.sum_Iic_eq_iff
    (fun x : RamificationIndex ↦ if (m : ℕ) ∣ x.toPNat then
      (ArithmeticFunction.moebius ((x.toPNat : ℕ) / m) : 𝕜) else 0)
    fun x ↦ if ⟨m⟩ = x then 1 else 0).1 (fun x ↦ ?_) ⟨n⟩
  · rw [h]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_Iic]
    split_ifs with hmn
    · rfl
    · exact IncidenceAlgebra.apply_eq_zero_of_not_le hmn _
  · rw [Iic_eq_divisors, sum_divisors x fun d ↦ if (m : ℕ) ∣ d then
      (ArithmeticFunction.moebius (d / m) : 𝕜) else 0,
      sum_divisors_ite_moebius m x.toPNat.pos]
    simp [RamificationIndex.ext_iff]

end TauCeti.RamificationIndex
