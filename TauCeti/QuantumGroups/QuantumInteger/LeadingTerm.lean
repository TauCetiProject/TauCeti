/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Leading terms of quantum integers over a local ring

Let `O` be a local ring with maximal ideal `𝔪`, let `K` be a field that is an `O`-algebra, and let
`t ∈ O`. An element `x` of `K` has *leading term* `t ^ d`, for an integer `d`, if `x = t ^ d * u`
with `u` the image of an element of `1 + 𝔪`. Leading terms multiply, and `x⁻¹` has leading term
`t ^ (-d)`. If `t ∈ 𝔪`, an element with leading term `t ^ d` comes from `𝔪` when `d > 0`, and from
`1 + 𝔪` when `d = 0`.

If `t ∈ 𝔪` has nonzero image in `K`, then the symmetric quantum integers at `t` have the leading
terms

* `[n + 1]_t ~ t ^ (-n)`,
* `[n]_t! ~ t ^ (-n(n-1)/2)`,
* `[n choose k]_t ~ t ^ (-k(n-k))` for `k ≤ n`.

Quantum integers, factorials and binomials do not change under `q ↦ q⁻¹`. So these statements
apply to `K = ℚ(v)` both for the functions regular at `v = 0`, with `t = v`, and for the functions
regular at `v = ∞`, with `t = v⁻¹`. They are the estimates with which one computes modulo `𝔪` in
crystal lattices, for example in the tensor product rule for crystal bases.

## Main definitions

* `TauCeti.HasLeadingZPow`: `x` has leading term `t ^ d`.

## Main results

* `TauCeti.HasLeadingZPow.mul`, `TauCeti.HasLeadingZPow.inv`, `TauCeti.HasLeadingZPow.prod`:
  products and inverses.
* `TauCeti.HasLeadingZPow.unique`: the exponent is unique.
* `TauCeti.HasLeadingZPow.exists_mem_maximalIdeal`,
  `TauCeti.HasLeadingZPow.exists_sub_one_mem_maximalIdeal`: reduction modulo `𝔪`.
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

/-- `x ∈ K` **has leading term** `t ^ d` if `x = t ^ d * u` with `u` the image of an element of
`1 + 𝔪`, where `𝔪` is the maximal ideal of the local ring `O`. -/
def HasLeadingZPow (t : O) (d : ℤ) (x : K) : Prop :=
  ∃ u : O, u - 1 ∈ maximalIdeal O ∧ x = algebraMap O K t ^ d * algebraMap O K u

/-- The defining property of `HasLeadingZPow`. -/
theorem hasLeadingZPow_iff {d : ℤ} {x : K} : HasLeadingZPow t d x ↔
    ∃ u : O, u - 1 ∈ maximalIdeal O ∧ x = algebraMap O K t ^ d * algebraMap O K u :=
  Iff.rfl

namespace HasLeadingZPow

variable {d e : ℤ} {x y : K}

/-- `t ^ d` has leading term `t ^ d`. -/
theorem zpow (t : O) (d : ℤ) : HasLeadingZPow t d (algebraMap O K t ^ d) :=
  ⟨1, by simp, by simp⟩

/-- `1` has leading term `t ^ 0`. -/
theorem one (t : O) : HasLeadingZPow t 0 (1 : K) :=
  ⟨1, by simp, by simp⟩

/-- Leading terms multiply. -/
theorem mul (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) :
    HasLeadingZPow t (d + e) (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  refine ⟨u * w, ?_, by rw [zpow_add₀ ht, map_mul]; ring⟩
  rw [show u * w - 1 = u * (w - 1) + (u - 1) by ring]
  exact add_mem (Ideal.mul_mem_left _ _ hw) hu

/-- If `x` has leading term `t ^ d`, then `x⁻¹` has leading term `t ^ (-d)`. -/
theorem inv (hx : HasLeadingZPow t d x) : HasLeadingZPow t (-d) x⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := isUnit_of_mem_nonunits_one_sub_self u
    ((mem_maximalIdeal _).mp (by simpa using neg_mem hu))
  refine ⟨(w⁻¹ : Oˣ), ?_, ?_⟩
  · rw [show ((w⁻¹ : Oˣ) : O) - 1 = -((w⁻¹ : Oˣ) : O) * (w - 1) by
      rw [mul_sub, neg_mul, Units.inv_mul]; ring]
    exact Ideal.mul_mem_left _ _ hu
  · rw [mul_inv, zpow_neg, ← map_units_inv]

/-- The quotient of elements with leading terms `t ^ d` and `t ^ e` has leading term
`t ^ (d - e)`. -/
theorem div (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) :
    HasLeadingZPow t (d - e) (x / y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul ht hy.inv

/-- If `x` has leading term `t ^ d`, then `x ^ n` has leading term `t ^ (n * d)`. -/
theorem pow (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) (n : ℕ) :
    HasLeadingZPow t (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using one t
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul ht hx

/-- Leading terms multiply in finite products. -/
theorem prod (ht : algebraMap O K t ≠ 0) {κ : Type*} (s : Finset κ) {d : κ → ℤ} {x : κ → K}
    (h : ∀ j ∈ s, HasLeadingZPow t (d j) (x j)) :
    HasLeadingZPow t (∑ j ∈ s, d j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one t
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul ht
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- An element with a leading term is nonzero. -/
theorem ne_zero (ht : algebraMap O K t ≠ 0) (hx : HasLeadingZPow t d x) : x ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hx
  have h := isUnit_of_mem_nonunits_one_sub_self u
    ((mem_maximalIdeal _).mp (by simpa using neg_mem hu))
  exact mul_ne_zero (zpow_ne_zero d ht) (h.map (algebraMap O K)).ne_zero

/-- If `t ∈ 𝔪` and `d > 0`, an element with leading term `t ^ d` is the image of an element of
`𝔪`. -/
theorem exists_mem_maximalIdeal (htm : t ∈ maximalIdeal O) (hd : 0 < d)
    (hx : HasLeadingZPow t d x) : ∃ a ∈ maximalIdeal O, algebraMap O K a = x := by
  obtain ⟨u, -, rfl⟩ := hx
  lift d to ℕ using hd.le
  exact ⟨t ^ d * u, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ htm d (by exact_mod_cast hd)),
    by simp⟩

/-- An element with leading term `t ^ 0` is the image of an element of `1 + 𝔪`. -/
theorem exists_sub_one_mem_maximalIdeal (hx : HasLeadingZPow t 0 x) :
    ∃ a : O, a - 1 ∈ maximalIdeal O ∧ algebraMap O K a = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u, hu, by simp⟩

/-- For `t ∈ 𝔪` with nonzero image in `K`, the exponent of a leading term is unique. -/
theorem unique (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
    (hd : HasLeadingZPow t d x) (he : HasLeadingZPow t e x) : d = e := by
  wlog hde : e < d generalizing d e
  · rcases (not_lt.mp hde).eq_or_lt with h | h
    · exact h
    · exact (this he hd h).symm
  obtain ⟨a, ha, hax⟩ := (hd.div ht he).exists_mem_maximalIdeal htm (sub_pos.mpr hde)
  rw [div_self (hd.ne_zero ht)] at hax
  have h := isUnit_one_sub_self_of_mem_nonunits a ((mem_maximalIdeal a).mp ha)
  exact absurd (by rw [map_sub, map_one, hax, sub_self]) (h.map (algebraMap O K)).ne_zero

/-- Adding an element with a leading term of larger exponent does not change the leading term. -/
theorem add_of_lt (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O) (hde : d < e)
    (hx : HasLeadingZPow t d x) (hy : HasLeadingZPow t e y) : HasLeadingZPow t d (x + y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, -, rfl⟩ := hy
  obtain ⟨n, rfl⟩ := Int.le.dest hde.le
  refine ⟨u + t ^ n * w, ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact add_mem hu (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ htm n (by omega)))
  · rw [zpow_add₀ ht, zpow_natCast, map_add, map_mul, map_pow]
    ring

end HasLeadingZPow

/-! ### Quantum integers -/

section Quantum

variable (ht : algebraMap O K t ≠ 0) (htm : t ∈ maximalIdeal O)
include ht htm

/-- If `t ∈ 𝔪` has nonzero image in `K`, this image is not its own inverse. -/
theorem algebraMap_sub_inv_ne_zero_of_mem_maximalIdeal :
    algebraMap O K t - (algebraMap O K t)⁻¹ ≠ 0 := by
  intro h
  have h1 : IsUnit (1 - t ^ 2) := isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ htm 2 two_pos))
  refine (h1.map (algebraMap O K)).ne_zero ?_
  rw [map_sub, map_one, map_pow, sq]
  nth_rw 2 [sub_eq_zero.mp h]
  rw [mul_inv_cancel₀ ht, sub_self]

/-- `[n choose k]_t` has leading term `t ^ (-k(n-k))` for `k ≤ n`. -/
theorem hasLeadingZPow_quantumBinomial {n k : ℕ} (hk : k ≤ n) :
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
    · have hkn : k + 1 ≤ n := by omega
      have h1 := (HasLeadingZPow.zpow (K := K) t (-((n : ℤ) - k))).mul ht (ih (k := k) (by omega))
      have h2 := (HasLeadingZPow.zpow (K := K) t ((k : ℤ) + 1)).mul ht (ih hkn)
      have h3 := h1.add_of_lt ht htm (by push_cast; nlinarith) h2
      rw [quantumBinomial_succ_succ']
      convert h3 using 1
      · push_cast; ring
      · rw [zpow_neg, inv_pow, ← zpow_natCast, ← zpow_natCast, Nat.cast_sub (by omega),
          Nat.cast_succ]

/-- `[n + 1]_t` has leading term `t ^ (-n)`. -/
theorem hasLeadingZPow_quantumInteger (n : ℕ) :
    HasLeadingZPow t (-n : ℤ) (quantumInteger (algebraMap O K t) (n + 1)) := by
  have h := hasLeadingZPow_quantumBinomial ht htm (n := n + 1) (k := 1) (by omega)
  rw [quantumBinomial_one_right (algebraMap_sub_inv_ne_zero_of_mem_maximalIdeal ht htm)] at h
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
