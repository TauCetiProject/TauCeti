/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Sums of powers of partition parts and column squares

For any partition `μ` of `n`, the sum of the squares of its parts exceeds `n` by twice the sum of
`x.choose 2` over its parts `x` (`Nat.Partition.sum_sq_parts_eq_add_two_mul_sum_choose_two`);
applied to the conjugate partition `μ'`, this expresses `∑ⱼ (μ'ⱼ)²` as `n` plus twice the number of
pairs of cells in a common column
(`Nat.Partition.sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two`).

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

At `k = 2`, since `∑ⱼ (μ'ⱼ)²` is the centralizer dimension of a nilpotent endomorphism of Jordan
type `μ`, these identify the two smallest centralizer dimensions (`n` and `n + 2`), attained by
the regular and subregular Jordan types `(n)` and `(n - 1, 1)`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  §6.1: centralizer dimensions in terms of the conjugate partition.
-/

public section

namespace Nat.Partition

open Finset

variable {n : ℕ} (μ : n.Partition)

/-! ### Sums of powers of parts -/

/-- The sum of the squares of the parts of a partition of `n` exceeds `n` by twice the sum of
`x.choose 2` over its parts `x`. -/
theorem sum_sq_parts_eq_add_two_mul_sum_choose_two :
    (μ.parts.map (· ^ 2)).sum = n + 2 * (μ.parts.map (·.choose 2)).sum := by
  have hsq (x : ℕ) : x ^ 2 = x + 2 * x.choose 2 := by
    induction x with
    | zero => rfl
    | succ x ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; grind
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

/-- Away from the finest partition `(1ⁿ)`, for every positive exponent `k`, the sum of the `k`-th
powers of the parts of a partition of `n` exceeds `n` by at least `2 ^ k - 2`, written additively
as `n + 2 ^ k ≤ ∑ᵢ μᵢᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ TauCeti.Nat.Partition.ones n) :
    n + 2 ^ k ≤ (μ.parts.map (· ^ k)).sum + 2 := by
  have hex : ∃ x ∈ μ.parts, 2 ≤ x := by
    by_contra! hall
    exact h ((eq_ones_iff μ).mpr fun x hx => by have := μ.parts_pos hx; have := hall x hx; omega)
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  have hsum : x + s.sum = n := by simpa [hs] using μ.parts_sum
  have hle : s.sum ≤ (s.map (· ^ k)).sum :=
    Multiset.sum_le_sum_map _ fun y _ => Nat.le_self_pow hk y
  have hxpow : 2 ^ k + x ≤ x ^ k + 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rcases eq_or_ne x 2 with rfl | hx2'
    · exact le_rfl
    rcases eq_or_ne m 0 with rfl | hm
    · simp [add_comm]
    have := Nat.pow_le_pow_left hx2 m
    have := Nat.le_self_pow hm x
    have := Nat.mul_le_mul_right (x ^ m) (by omega : 3 ≤ x)
    rw [pow_succ', pow_succ']
    omega
  simp only [hs, Multiset.map_cons, Multiset.sum_cons]
  omega

/-- For every exponent `k ≠ 1`, the sum of the `k`-th powers of the parts of a partition of `n`
satisfies `∑ᵢ μᵢᵏ + 2 = n + 2 ^ k` if and only if its parts are `(2, 1ⁿ⁻²)`. -/
theorem sum_pow_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔
      μ.parts = 2 ::ₘ Multiset.replicate (n - 2) 1 := by
  constructor
  · intro h
    have hne : μ ≠ TauCeti.Nat.Partition.ones n := by
      rintro rfl
      have h1 := (sum_pow_parts_eq_self_iff (TauCeti.Nat.Partition.ones n) hk).mpr rfl
      rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · have := lt_self_pow₀ Nat.one_lt_two (by omega : 1 < k)
        omega
    have hex : ∃ x ∈ μ.parts, 2 ≤ x := by
      by_contra! hall
      exact hne ((eq_ones_iff μ).mpr fun x hx => by
        have := μ.parts_pos hx; have := hall x hx; omega)
    obtain ⟨x, hx, hx2⟩ := hex
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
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
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hm : m ≠ 0 := by omega
        have hle : s.sum ≤ (s.map (· ^ m.succ)).sum := ν.le_sum_pow_parts hk0
        have := Nat.pow_lt_pow_left (by omega : 2 < x) hm
        have := Nat.le_self_pow hm x
        have := Nat.mul_le_mul_right (x ^ m) (by omega : 3 ≤ x)
        rw [pow_succ', pow_succ'] at hmap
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

/-- **Column squares and pairs of cells.** The sum of the squares of the column lengths of a
partition of `n` exceeds `n` by twice the number of pairs of cells in a common column, where
column `k` has one cell for each part larger than `k`. The bound `m` may exceed every part. -/
theorem sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two {m : ℕ}
    (hm : ∀ i ∈ μ.parts, i ≤ m) :
    (μ.conjugate.parts.map (· ^ 2)).sum =
      n + 2 * ∑ k ∈ range m, (μ.parts.filter (k < ·)).card.choose 2 := by
  rw [sum_sq_parts_eq_add_two_mul_sum_choose_two,
    μ.sum_map_conjugate_parts (·.choose 2) rfl hm]

/-- **The regular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of the
parts of the conjugate partition equals `n` exactly for the one-row partition `(n)`. -/
theorem sum_pow_conjugate_parts_eq_self_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum = n ↔ μ = indiscrete n := by
  rw [sum_pow_parts_eq_self_iff _ hk, ← TauCeti.Nat.Partition.conjugate_indiscrete,
    conjugate_injective.eq_iff]

/-- **The gap above the regular Jordan type.** Away from the one-row partition, for every positive
exponent `k`, the sum of the `k`-th powers of the parts of the conjugate partition satisfies
`n + 2 ^ k ≤ ∑ⱼ (μ'ⱼ)ᵏ + 2`. -/
theorem add_two_pow_le_sum_pow_conjugate_parts_add_two {k : ℕ} (hk : k ≠ 0)
    (h : μ ≠ indiscrete n) :
    n + 2 ^ k ≤ (μ.conjugate.parts.map (· ^ k)).sum + 2 :=
  add_two_pow_le_sum_pow_parts_add_two μ.conjugate hk fun hc =>
    h (conjugate_injective (hc.trans (TauCeti.Nat.Partition.conjugate_indiscrete n).symm))

/-- **The subregular Jordan type.** For every exponent `k ≠ 1`, the sum of the `k`-th powers of
the parts of the conjugate partition satisfies `∑ⱼ (μ'ⱼ)ᵏ + 2 = n + 2 ^ k` exactly for the
partition `(n - 1, 1)`. -/
theorem sum_pow_conjugate_parts_add_two_eq_iff {k : ℕ} (hk : k ≠ 1) :
    (μ.conjugate.parts.map (· ^ k)).sum + 2 = n + 2 ^ k ↔ μ.parts = {n - 1, 1} := by
  rw [sum_pow_parts_add_two_eq_iff _ hk, conjugate_parts_eq_cons_two_replicate_one_iff]

end Nat.Partition
