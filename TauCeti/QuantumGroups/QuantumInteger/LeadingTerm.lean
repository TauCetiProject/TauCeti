/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

* `TauCeti.isGenericQuantumParameter_map_of_mem_maximalIdeal`: under any homomorphism from `O` to a
  semiring, the image of an element of `𝔪` is a generic quantum parameter if it is nonzero.
* `TauCeti.hasLeadingZPow_quantumInteger`, `TauCeti.hasLeadingZPow_quantumFactorial`,
  `TauCeti.hasLeadingZPow_quantumBinomial`: the leading terms above.
* `TauCeti.sum_range_pow_two_mul_sub_one_mem`: the sums `1 + p² + ⋯ + p^(2s)` are congruent to `1`
  modulo the image of an ideal that contains a preimage of `p`, for any algebra that is a
  commutative ring over a commutative semiring.
* `TauCeti.prod_inv_sum_range_pow_two_mul_sub_one_mem`: for `p` in the image of `𝔪` in `K`, the
  products of the inverses of these sums are congruent to `1` modulo this image.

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

/-- The image of an element of `𝔪` under a homomorphism from `O` to a semiring is a generic quantum
parameter if it is nonzero. -/
theorem isGenericQuantumParameter_map_of_mem_maximalIdeal {S : Type*} [Semiring S] {f : O →+* S}
    (ht : f t ≠ 0) (htm : t ∈ maximalIdeal O) : IsGenericQuantumParameter (f t) :=
  have : Nontrivial S := nontrivial_of_ne _ _ ht
  isGenericQuantumParameter_iff.mpr ⟨ht, fun n hn h =>
    f.map_ne_one_of_mem_maximalIdeal (Ideal.pow_mem_of_mem _ htm n hn) (by rw [map_pow, h])⟩

/-- Let `S` be a commutative ring that is an algebra over a commutative semiring `R`, and let `p` be
the image of an element of an ideal `J` of `R`. Then `1 + p² + ⋯ + p^(2n)` is congruent to `1`
modulo the image of `J`. If `S` is a field and `p ≠ p⁻¹`, this sum is `p ^ n` times the quantum
integer `[n + 1]_p`. -/
theorem sum_range_pow_two_mul_sub_one_mem {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] {J : Ideal R} {p : S} (hp : p ∈ IsLocalization.coeSubmodule S J) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), p ^ (2 * k) - 1 ∈ IsLocalization.coeSubmodule S J := by
  obtain ⟨t, ht, rfl⟩ := (IsLocalization.mem_coeSubmodule S J).1 hp
  rw [IsLocalization.mem_coeSubmodule]
  refine ⟨∑ k ∈ Finset.range n, t ^ (2 * (k + 1)), sum_mem fun k _ =>
    Ideal.pow_mem_of_mem _ ht _ (by omega), ?_⟩
  simp [Finset.sum_range_succ']

/-- If `p` is the image of an element of `𝔪`, then the product of the inverses of
`1 + p² + ⋯ + p^(2s)`, over `s < n`, is congruent to `1` modulo the image of `𝔪`. -/
theorem prod_inv_sum_range_pow_two_mul_sub_one_mem {p : K}
    (hp : p ∈ IsLocalization.coeSubmodule K (maximalIdeal O)) (n : ℕ) :
    ∏ s ∈ Finset.range n, (∑ k ∈ Finset.range (s + 1), p ^ (2 * k))⁻¹ - 1 ∈
      IsLocalization.coeSubmodule K (maximalIdeal O) := by
  have h1 : algebraMap O K 1 ≠ 0 := by simp
  have h (s : ℕ) : HasLeadingZPow (1 : O) 0 (∑ k ∈ Finset.range (s + 1), p ^ (2 * k))⁻¹ := by
    simpa using ((hasLeadingZPow_zero_iff_sub_one_mem h1).2
      (sum_range_pow_two_mul_sub_one_mem hp s)).inv
  rw [← hasLeadingZPow_zero_iff_sub_one_mem h1]
  simpa using HasLeadingZPow.prod h1 (Finset.range n) (d := fun _ => 0) fun s _ => h s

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
