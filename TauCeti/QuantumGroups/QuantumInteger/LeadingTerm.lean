/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.RingTheory.LocalRing.LeadingZPow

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

* `TauCeti.isGenericQuantumParameter_algebraMap_of_mem_maximalIdeal`: the image of `t` is a generic
  quantum parameter.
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

variable {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {t : O}

/-- An element of `𝔪` with nonzero image in `K` gives a generic quantum parameter of `K`. -/
theorem isGenericQuantumParameter_algebraMap_of_mem_maximalIdeal (ht : algebraMap O K t ≠ 0)
    (htm : t ∈ maximalIdeal O) : IsGenericQuantumParameter (algebraMap O K t) := by
  refine isGenericQuantumParameter_iff.mpr ⟨ht, fun n hn h => ?_⟩
  have h1 : IsUnit (1 - t ^ n) := isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ htm n hn))
  exact (h1.map (algebraMap O K)).ne_zero (by rw [map_sub, map_one, map_pow, h, sub_self])

/-- `[n choose k]_t` has leading term `t ^ (-k(n-k))` for `k ≤ n`. -/
theorem hasLeadingZPow_quantumBinomial (htm : t ∈ maximalIdeal O) {n k : ℕ} (hk : k ≤ n) :
    HasLeadingZPow t (-(k * (n - k) : ℤ)) (quantumBinomial (algebraMap O K t) n k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa using HasLeadingZPow.one t
  | succ n ih =>
    rcases k with _ | k
    · simpa using HasLeadingZPow.one t
    rcases hk.eq_or_lt with h | h
    · obtain rfl : k = n := by omega
      simpa using HasLeadingZPow.one t
    have hkn : k + 1 ≤ n := by omega
    rw [quantumBinomial_succ_succ']
    rcases eq_or_ne (algebraMap O K t) 0 with ht | ht
    · -- If `t` is zero in `K`, then so are both sides, because `0 < k + 1 < n + 1`.
      have hd : -(((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - (k + 1 : ℕ))) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have h0 := HasLeadingZPow.self (K := K) t (-(((k + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - (k + 1 : ℕ))))
      rw [ht, zero_zpow _ hd] at h0
      simpa [ht, show n - k ≠ 0 by omega] using h0
    · have hc : ((n - k : ℕ) : ℤ) = n - k := Nat.cast_sub (by omega)
      have h1 := (HasLeadingZPow.self (K := K) t (n - k : ℕ)).inv.mul ht (ih (k := k) (by omega))
      have h2 := (HasLeadingZPow.self (K := K) t (k + 1 : ℕ)).mul ht (ih hkn)
      have h3 := h1.add_of_lt ht htm (by push_cast [hc]; nlinarith) h2
      convert h3 using 1
      · push_cast [hc]; ring
      · simp only [zpow_natCast, inv_pow]

section Quantum

variable (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
include ht htm

/-- `[n + 1]_t` has leading term `t ^ (-n)`. -/
theorem hasLeadingZPow_quantumInteger (n : ℕ) :
    HasLeadingZPow t (-n : ℤ) (quantumInteger (algebraMap O K t) (n + 1)) := by
  have h := hasLeadingZPow_quantumBinomial (K := K) htm (n := n + 1) (k := 1) (by omega)
  rw [quantumBinomial_one_right
    (isGenericQuantumParameter_algebraMap_of_mem_maximalIdeal ht htm).sub_inv_ne_zero] at h
  simpa using h

/-- `[n]_t!` has leading term `t ^ (-n(n-1)/2)`. -/
theorem hasLeadingZPow_quantumFactorial (n : ℕ) :
    HasLeadingZPow t (-(n.choose 2 : ℤ)) (quantumFactorial (algebraMap O K t) n) := by
  induction n with
  | zero => simpa using HasLeadingZPow.one t
  | succ n ih =>
    rw [quantumFactorial_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    convert ih.mul ht (hasLeadingZPow_quantumInteger ht htm n) using 1
    push_cast
    ring

end Quantum

end TauCeti
