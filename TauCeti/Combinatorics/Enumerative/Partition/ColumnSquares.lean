/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Sums of powers of partition parts and column squares

For any partition `μ` of `n`, the sum of the squares of its parts equals `n` plus twice the sum of
`x.choose 2` over its parts `x` (`Nat.Partition.sum_sq_parts_eq_add_two_mul_sum_choose_two`).
Applied to the conjugate partition `μ'`, this expresses `∑ⱼ (μ'ⱼ)²` as `n` plus twice the number of
pairs of cells in a common column. The first `m` columns suffice exactly when at most one part
exceeds `m` (`Nat.Partition.sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two_iff`).

More generally, for every exponent `k`:
* when `k ≠ 1`, `∑ᵢ μᵢᵏ = n` holds exactly for the finest partition `(1ⁿ)`
  (`Nat.Partition.sum_pow_parts_eq_self_iff`), and `∑ⱼ (μ'ⱼ)ᵏ = n` holds exactly for the one-row
  partition `(n)` (`Nat.Partition.sum_pow_conjugate_parts_eq_self_iff`);
* when `k ≠ 0`, away from `(1ⁿ)` the sum `∑ᵢ μᵢᵏ` satisfies `n + 2ᵏ ≤ ∑ᵢ μᵢᵏ + 2`
  (`Nat.Partition.add_two_pow_le_sum_pow_parts_add_two`), and away from `(n)` the conjugate sum
  satisfies `n + 2ᵏ ≤ ∑ⱼ (μ'ⱼ)ᵏ + 2`
  (`Nat.Partition.add_two_pow_le_sum_pow_conjugate_parts_add_two`);
* when `k ≠ 1`, equality `∑ᵢ μᵢᵏ + 2 = n + 2ᵏ` holds exactly for `(2, 1ⁿ⁻²)`
  (`Nat.Partition.sum_pow_parts_add_two_eq_iff`), and `∑ⱼ (μ'ⱼ)ᵏ + 2 = n + 2ᵏ` holds exactly for
  `(n - 1, 1)` (`Nat.Partition.sum_pow_conjugate_parts_add_two_eq_iff`).

At `k = 2`, the column sum `∑ⱼ (μ'ⱼ)²` is the dimension of the centralizer of a nilpotent
endomorphism of Jordan type `μ`. The regular type `(n)` gives the minimum dimension `n`.
For `n ≥ 2`, the next dimension is `n + 2`, attained exactly at the subregular type `(n - 1, 1)`.
For `n = 0` or `n = 1` there is only one partition and no subregular type.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  §6.1: centralizer dimensions in terms of the conjugate partition.
-/

public section

namespace Nat.Partition

open Finset

variable {n : ℕ} (μ : n.Partition)

/-! ### Sums of powers of parts -/

/-- The sum of the squares of the parts of a partition of `n` equals `n` plus twice the sum of
`x.choose 2` over its parts `x`. -/
theorem sum_sq_parts_eq_add_two_mul_sum_choose_two :
    (μ.parts.map (· ^ 2)).sum = n + 2 * (μ.parts.map (·.choose 2)).sum := by
  have hsq (x : ℕ) : x ^ 2 = x + 2 * x.choose 2 := by
    rw [Nat.two_mul_choose_two, Nat.mul_sub, mul_one, ← sq, Nat.add_sub_of_le
      (Nat.le_self_pow two_ne_zero x)]
  calc
    (μ.parts.map (· ^ 2)).sum = (μ.parts.map fun x => x + 2 * x.choose 2).sum := by
      rw [Multiset.map_congr rfl fun x _ => hsq x]
    _ = n + 2 * (μ.parts.map (·.choose 2)).sum := by
      rw [Multiset.sum_map_add, Multiset.map_id', parts_sum, Multiset.sum_map_mul_left]

/-- For every exponent `k ≠ 1`, the sum of the `k`-th powers of the parts of a partition of `n`
equals `n` if and only if it is the finest partition `(1ⁿ)`. -/
theorem sum_pow_parts_eq_self_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.parts.map (· ^ k)).sum = n ↔ μ = TauCeti.Nat.Partition.ones n := by
  refine ⟨fun h => (eq_ones_iff μ).mpr fun x hx => ?_, fun h => by
    simp [h, TauCeti.Nat.Partition.ones_parts]⟩
  by_contra hx1
  have hx2 : 1 < x := by have := μ.parts_pos hx; omega
  rcases eq_or_ne k 0 with rfl | hk0
  · have hlt := Multiset.sum_lt_sum (s := μ.parts) (f := (· ^ 0)) (g := id)
      (fun y hy => μ.parts_pos hy) ⟨x, hx, by simpa using hx2⟩
    simp [parts_sum] at h hlt
    omega
  · have hlt := Multiset.sum_lt_sum (s := μ.parts) (f := id) (g := (· ^ k))
      (fun y _ => Nat.le_self_pow hk0 y) ⟨x, hx, lt_self_pow₀ hx2 (by omega)⟩
    simp [parts_sum] at h hlt
    omega

private theorem exists_cons_of_ne_ones (h : μ ≠ TauCeti.Nat.Partition.ones n) :
    ∃ (x : ℕ) (s : Multiset ℕ), 2 ≤ x ∧ μ.parts = x ::ₘ s := by
  rw [Ne, eq_ones_iff] at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  exact ⟨x, s, by have := μ.parts_pos hx; omega, hs⟩

-- A part larger than two contributes strictly more than the minimum gap.
private theorem two_pow_add_lt_pow_add_two {x k : ℕ} (hx : 2 < x) (hk : 1 < k) :
    2 ^ k + x < x ^ k + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : m ≠ 0 := by omega
  have := Nat.pow_lt_pow_left hx hm
  have := Nat.le_self_pow hm x
  have := Nat.mul_le_mul_right (x ^ m) (show 3 ≤ x from hx)
  rw [pow_succ', pow_succ']
  omega

/-- Away from the finest partition `(1ⁿ)`, for every positive exponent `k`, the sum of the `k`-th
powers of the parts of a partition of `n` satisfies `n + 2 ^ k ≤ ∑ᵢ μᵢᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ TauCeti.Nat.Partition.ones n) :
    n + 2 ^ k ≤ (μ.parts.map (· ^ k)).sum + 2 := by
  obtain ⟨x, s, hx, hs⟩ := exists_cons_of_ne_ones μ h
  have hsum : x + s.sum = n := by simpa [hs] using μ.parts_sum
  have hle : s.sum ≤ (s.map (· ^ k)).sum :=
    Multiset.sum_le_sum_map _ fun y _ => Nat.le_self_pow hk y
  have hxpow : 2 ^ k + x ≤ x ^ k + 2 := by
    rcases hx.eq_or_lt with rfl | hx
    · exact le_rfl
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [add_comm]
    exact (two_pow_add_lt_pow_add_two hx (by omega : 1 < k)).le
  simp only [hs, Multiset.map_cons, Multiset.sum_cons]
  omega

/-- For every exponent `k ≠ 1`, the sum of the `k`-th powers of the parts of a partition of `n`
satisfies `∑ᵢ μᵢᵏ + 2 = n + 2 ^ k` if and only if its parts are `(2, 1ⁿ⁻²)`. Both sides are false
for `n < 2`. -/
theorem sum_pow_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔
      μ.parts = 2 ::ₘ Multiset.replicate (n - 2) 1 := by
  constructor
  · intro h
    have hne : μ ≠ TauCeti.Nat.Partition.ones n := by
      intro hones
      rw [(sum_pow_parts_eq_self_iff μ hk).mpr hones, Nat.add_left_cancel_iff] at h
      exact hk (Nat.pow_right_injective (le_refl 2) (by simpa using h.symm))
    obtain ⟨x, s, hx2, hs⟩ := exists_cons_of_ne_ones μ hne
    let ν : s.sum.Partition := ⟨s, fun hy => μ.parts_pos (by simp [hs, hy]), rfl⟩
    have hsum : x + s.sum = n := by simpa [hs] using μ.parts_sum
    have hmap : x ^ k + (s.map (· ^ k)).sum + 2 = n + 2 ^ k := by simpa [hs] using h
    have hx_eq : x = 2 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have hcard : s.card ≤ s.sum := ν.card_parts_le
        simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
          mul_one] at hmap
        omega
      · by_contra hxne
        have hle : s.sum ≤ (s.map (· ^ k)).sum := ν.le_sum_pow_parts hk0
        have := two_pow_add_lt_pow_add_two (by omega : 2 < x) (by omega : 1 < k)
        omega
    have hspow : (s.map (· ^ k)).sum = s.sum := by subst hx_eq; omega
    have hν : ν = TauCeti.Nat.Partition.ones s.sum := (sum_pow_parts_eq_self_iff ν hk).mp hspow
    have hsparts : s = Multiset.replicate s.sum 1 := by
      simpa [ν, TauCeti.Nat.Partition.ones_parts] using congrArg Partition.parts hν
    have hssum : s.sum = n - 2 := by omega
    rw [hs, hx_eq, hsparts, hssum]
  · intro h
    have hn : 2 ≤ n := by
      have := congrArg Multiset.sum h
      simp [parts_sum] at this
      omega
    simp [h]
    omega

/-! ### Sums of powers of conjugate parts -/

/-- **Column squares and pairs of cells.** The excess of the sum of squared column lengths over
`n` is twice the number of pairs of cells in a common column. Counting only the first `m` columns
gives the full count exactly when at most one row extends beyond them. -/
theorem sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two_iff (m : ℕ) :
    (μ.conjugate.parts.map (· ^ 2)).sum =
        n + 2 * ∑ k ∈ range m, (μ.parts.filter (k < ·)).card.choose 2 ↔
      (μ.parts.filter (m < ·)).card ≤ 1 := by
  -- Count through a bound on all parts, then isolate the omitted columns.
  have hbound : ∀ i ∈ μ.parts, i ≤ m + (n + 1) :=
    fun _ hi => (le_of_mem_parts hi).trans (by omega)
  rw [sum_sq_parts_eq_add_two_mul_sum_choose_two,
    μ.sum_map_conjugate_parts (·.choose 2) rfl hbound, sum_range_add,
    Nat.add_left_cancel_iff, Nat.mul_right_inj two_ne_zero, add_eq_left,
    sum_eq_zero_iff]
  constructor
  · intro h
    have hzero := h 0 (mem_range.mpr (Nat.succ_pos n))
    rw [Nat.add_zero, Nat.choose_eq_zero_iff] at hzero
    exact Nat.le_of_lt_succ hzero
  · intro h k _
    apply Nat.choose_eq_zero_of_lt
    exact Nat.lt_succ_of_le ((Multiset.card_le_card
      (μ.parts.monotone_filter_right fun _ hi => lt_of_le_of_lt (Nat.le_add_right m k) hi)).trans h)

/-- **The regular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of the
parts of the conjugate partition equals `n` exactly for the one-row partition `(n)`. -/
theorem sum_pow_conjugate_parts_eq_self_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum = n ↔ μ = indiscrete n := by
  rw [sum_pow_parts_eq_self_iff _ hk, Function.Involutive.eq_iff conjugate_conjugate,
    TauCeti.Nat.Partition.conjugate_ones]

/-- **The gap above the regular Jordan type.** Away from the one-row partition, for every positive
exponent `k`, the sum of the `k`-th powers of the parts of the conjugate partition satisfies
`n + 2 ^ k ≤ ∑ⱼ (μ'ⱼ)ᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_conjugate_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ indiscrete n) :
    n + 2 ^ k ≤ (μ.conjugate.parts.map (· ^ k)).sum + 2 :=
  add_two_pow_le_sum_pow_parts_add_two μ.conjugate hk fun hc =>
    h (by rw [← conjugate_conjugate μ, hc, TauCeti.Nat.Partition.conjugate_ones])

/-- **The subregular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of
the parts of the conjugate partition satisfies `∑ⱼ (μ'ⱼ)ᵏ + 2 = n + 2 ^ k` exactly for the
partition `(n - 1, 1)`. Both sides are false for `n < 2`. -/
theorem sum_pow_conjugate_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔ μ.parts = {n - 1, 1} := by
  rw [sum_pow_parts_add_two_eq_iff _ hk, conjugate_parts_eq_cons_two_replicate_one_iff]

end Nat.Partition
