/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RingTheory.LocalRing.LeadingZPow
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Leading terms of quantum integers over a local ring

Let `O` be a local ring with maximal ideal `𝔪`, let `K` be a field that is an `O`-algebra, and let
`t ∈ 𝔪` have nonzero image in `K`. This file computes the leading terms
(`TauCeti.HasLeadingZPow`) of the symmetric quantum integers at `t`:

* `[n + 1]_t ~ t ^ (-n)`,
* `[n]_t! ~ t ^ (-n(n-1)/2)`,
* `[n choose k]_t ~ t ^ (-k(n-k))` for `k ≤ n`.

Quantum integers, factorials and binomials do not change under `q ↦ q⁻¹`. So these statements
apply to `K = ℚ(v)` both for the functions regular at `v = 0`, with `t = v`, and for the functions
regular at `v = ∞`, with `t = v⁻¹`. They are the estimates with which one computes modulo `𝔪` in
crystal lattices, for example in the tensor product rule for crystal bases.

## Main results

* `TauCeti.isGenericQuantumParameter_iff_not_isOfFinOrder`: generic means nonzero and not a root of
  unity.
* `TauCeti.isGenericQuantumParameter_map_of_mem_maximalIdeal`: under any homomorphism from `O` to a
  semiring, the image of an element of `𝔪` is a generic quantum parameter if it is nonzero.
* `TauCeti.not_isOfFinOrder_map_of_mem_maximalIdeal`: under any homomorphism from `O` to a
  nontrivial semiring, the image of an element of `𝔪` is not a root of unity; it may be zero.
* `TauCeti.hasLeadingZPow_quantumInteger`, `TauCeti.hasLeadingZPow_quantumFactorial`,
  `TauCeti.hasLeadingZPow_quantumBinomial`: the leading terms above.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 1.
-/

public section

open IsLocalRing

namespace TauCeti

/-- An element is a generic quantum parameter exactly when it is nonzero and not a root of unity. -/
theorem isGenericQuantumParameter_iff_not_isOfFinOrder {M₀ : Type*} [MonoidWithZero M₀] {q : M₀} :
    IsGenericQuantumParameter q ↔ q ≠ 0 ∧ ¬IsOfFinOrder q := by
  simp [isGenericQuantumParameter_iff, isOfFinOrder_iff_pow_eq_one]

variable {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {t : O}

/-- The image of an element of `𝔪` under a homomorphism from `O` to a nontrivial semiring is not a
root of unity. -/
theorem not_isOfFinOrder_map_of_mem_maximalIdeal {S : Type*} [Semiring S] [Nontrivial S]
    {f : O →+* S} (htm : t ∈ maximalIdeal O) : ¬IsOfFinOrder (f t) := fun h => by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact f.map_ne_one_of_mem_maximalIdeal (Ideal.pow_mem_of_mem _ htm n hn) (by rw [map_pow, h])

/-- The image of an element of `𝔪` under a homomorphism from `O` to a semiring is a generic quantum
parameter if it is nonzero. -/
theorem isGenericQuantumParameter_map_of_mem_maximalIdeal {S : Type*} [Semiring S] {f : O →+* S}
    (ht : f t ≠ 0) (htm : t ∈ maximalIdeal O) : IsGenericQuantumParameter (f t) :=
  have : Nontrivial S := nontrivial_of_ne _ _ ht
  isGenericQuantumParameter_iff_not_isOfFinOrder.2
    ⟨ht, not_isOfFinOrder_map_of_mem_maximalIdeal htm⟩

section Quantum

variable (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
include ht htm

/-- For `t ∈ 𝔪` with nonzero image in `K`, `[n choose k]_t` has leading term `t ^ (-k(n-k))` for
`k ≤ n`. -/
theorem hasLeadingZPow_quantumBinomial {n k : ℕ} (hk : k ≤ n) :
    HasLeadingZPow t (-(k * (n - k) : ℤ)) (quantumBinomial (algebraMap O K t) n k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [ht]
  | succ n ih =>
    rcases k with _ | k
    · simp [ht]
    rcases hk.eq_or_lt with h | h
    · obtain rfl : k = n := by omega
      simp [ht]
    have hc : ((n - k : ℕ) : ℤ) = n - k := Nat.cast_sub (by omega)
    have h1 := (HasLeadingZPow.self ht (n - k : ℕ)).inv.mul (ih (k := k) (by omega))
    have h2 := (HasLeadingZPow.self ht (k + 1 : ℕ)).mul (ih (k := k + 1) (by omega))
    have h3 := h1.add_of_lt htm (by push_cast [hc]; nlinarith) h2
    rw [quantumBinomial_succ_succ']
    convert h3 using 1
    · push_cast [hc]; ring
    · simp only [zpow_natCast, inv_pow]

/-- For `t ∈ 𝔪` with nonzero image in `K`, `[n + 1]_t` has leading term `t ^ (-n)`. -/
theorem hasLeadingZPow_quantumInteger (n : ℕ) :
    HasLeadingZPow t (-n : ℤ) (quantumInteger (algebraMap O K t) (n + 1)) := by
  have h := hasLeadingZPow_quantumBinomial ht htm (n := n + 1) (k := 1) (by omega)
  rw [quantumBinomial_one_right
    (isGenericQuantumParameter_map_of_mem_maximalIdeal ht htm).sub_inv_ne_zero] at h
  simpa using h

/-- For `t ∈ 𝔪` with nonzero image in `K`, `[n]_t!` has leading term `t ^ (-n(n-1)/2)`. -/
theorem hasLeadingZPow_quantumFactorial (n : ℕ) :
    HasLeadingZPow t (-(n.choose 2 : ℤ)) (quantumFactorial (algebraMap O K t) n) := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [quantumFactorial_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    convert ih.mul (hasLeadingZPow_quantumInteger ht htm n) using 1
    push_cast
    ring

end Quantum

end TauCeti
