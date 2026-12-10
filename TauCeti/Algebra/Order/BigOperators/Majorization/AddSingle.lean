/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization

/-!
# Adding one coordinate step to majorized vectors

For a vector `u : ι → M` and an index `a`, the vector `u + Pi.single a c` is `u` with `c` added
at the coordinate `a`. This file compares such vectors under majorization `TauCeti.Majorizes` and
weak majorization `TauCeti.WeaklyMajorizes`.

A step `c ≥ 0` added at a coordinate of smaller value gives a vector that is majorized by the
vector with the same step at a coordinate of larger value. For antitone vectors
`u v : Fin n → ℕ` with `u ≺_w v`, one unit added at the same coordinate `i` keeps the weak
majorization. The order of the coordinates is necessary: the vectors `(0, 1)` and `(1, 0)` weakly
majorize each other, but one unit at the coordinate `0` gives `(1, 1)` and `(2, 0)`. The integer
values are necessary too: over `ℝ`, the antitone vectors `(1, 1/2, 1/2) ≺_w (1, 9/10, 1/10)` give
`(1, 1/2, 3/2)` and `(1, 9/10, 11/10)`, whose largest coordinates are `3/2 > 11/10`.

## Main statements

* `TauCeti.prefixSum_le_maxSubsetSum`, `TauCeti.prefixSum_add_le_maxSubsetSum`: the sum of the
  first `j` coordinates, and the sum of the first `j - 1` coordinates and one later coordinate,
  are at most the largest sum of `j` coordinates.
* `Antitone.sum_le_add_prefixSum`: for an antitone tuple, the sum over a set that contains `i` is
  at most the coordinate `i` plus the prefix sum of length one less than the size of the set.
* `TauCeti.majorizes_add_single_of_le`: if `u b ≤ u a` and `0 ≤ c`, then
  `u + Pi.single b c ≺ u + Pi.single a c`.
* `TauCeti.weaklyMajorizes_add_single`: if `u v : Fin n → ℕ` are antitone and `u ≺_w v`, then
  `u + Pi.single i 1 ≺_w v + Pi.single i 1` for every index `i`.

## References

* Y. Azar, A. Z. Broder, A. R. Karlin, E. Upfal, *Balanced allocations*, SIAM J. Comput. 29
  (1999), 180-200, Lemma 3.4 (p. 187).
-/

public section

open Finset

namespace TauCeti

section PrefixSum

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] {n : ℕ}

/-- The sum of the first `j` coordinates is at most the largest sum of `j` coordinates. -/
theorem prefixSum_le_maxSubsetSum (j : Fin (Fintype.card (Fin n))) (x : Fin n → M) :
    prefixSum j x ≤ maxSubsetSum j x := by
  rw [prefixSum_def]
  exact sum_le_maxSubsetSum (by
    rw [Fin.card_filter_val_lt, min_eq_right (by simpa using j.isLt.le)])

/-- The sum of the first `k` coordinates and a coordinate `i ≥ k` is at most the largest sum of
`k + 1` coordinates. -/
theorem prefixSum_add_le_maxSubsetSum {k : ℕ} {i : Fin n} (hki : k ≤ i)
    {j : Fin (Fintype.card (Fin n))} (hj : (j : ℕ) = k + 1) (x : Fin n → M) :
    prefixSum k x + x i ≤ maxSubsetSum j x := by
  have hi : i ∉ univ.filter fun l : Fin n ↦ (l : ℕ) < k := by
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact hki
  have hkn : k ≤ n := hki.trans i.isLt.le
  rw [prefixSum_def, add_comm, ← sum_insert hi]
  exact sum_le_maxSubsetSum (by rw [card_insert_of_notMem hi, Fin.card_filter_val_lt,
    min_eq_right hkn, hj])

end PrefixSum

/-- For an antitone tuple, the sum over a set `s` that contains `i` is at most the coordinate `i`
plus the prefix sum of length `#s - 1`. -/
theorem _root_.Antitone.sum_le_add_prefixSum {M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {n : ℕ} {u : Fin n → M} (hu : Antitone u) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ s) : ∑ l ∈ s, u l ≤ u i + prefixSum (#s - 1) u := by
  rw [← add_sum_erase s u hi, ← card_erase_of_mem hi]
  exact add_le_add le_rfl (hu.sum_le_prefixSum _)

/-- A step `c ≥ 0` at a coordinate `b` gives a vector that is majorized by the vector with the
same step at a coordinate `a` with `u b ≤ u a`. -/
theorem majorizes_add_single_of_le {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    [LinearOrder M] [IsOrderedAddMonoid M] {u : ι → M} {a b : ι} (hab : u b ≤ u a) {c : M}
    (hc : 0 ≤ c) : Majorizes (u + Pi.single b c) (u + Pi.single a c) := by
  refine ⟨by simp [sum_add_distrib], fun j ↦ maxSubsetSum_le_iff.mpr fun s hs ↦ ?_⟩
  by_cases hba : b ∈ s ∧ a ∉ s
  · -- Exchange `b` for `a` in `s`.
    obtain ⟨hb, ha⟩ := hba
    have ha' : a ∉ s.erase b := fun h ↦ ha (mem_of_mem_erase h)
    have hrest (x : ι) (hx : x ∈ s.erase b) :
        (u + Pi.single b c : ι → M) x = (u + Pi.single a c : ι → M) x := by
      have hxa : x ≠ a := by
        rintro rfl
        exact ha' hx
      simp [ne_of_mem_erase hx, hxa]
    refine le_trans ?_ (sum_le_maxSubsetSum (s := insert a (s.erase b)) ?_)
    · rw [← add_sum_erase s _ hb, sum_insert ha', sum_congr rfl hrest]
      refine add_le_add ?_ le_rfl
      simp only [Pi.add_apply, Pi.single_eq_same]
      gcongr
    · rw [card_insert_of_notMem ha', card_erase_add_one hb, hs]
  · refine le_trans ?_ (sum_le_maxSubsetSum hs)
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single']
    refine add_le_add le_rfl ?_
    split_ifs with hb ha ha
    exacts [le_rfl, absurd ⟨hb, ha⟩ hba, hc, le_rfl]

/-- Let `u` and `v` be antitone, with every prefix sum of `u` at most that of `v` and with equal
prefix sums of length `k + 1`. If `u k ≤ u i`, then `v k ≤ v i`. -/
private theorem le_apply_of_prefixSum_succ_eq {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {n : ℕ} {u v : Fin n → M} (hu : Antitone u) (hv : Antitone v)
    (h : ∀ m, prefixSum m u ≤ prefixSum m v) {k i : Fin n}
    (hk : prefixSum ((k : ℕ) + 1) u = prefixSum ((k : ℕ) + 1) v) (huk : u k ≤ u i) :
    v k ≤ v i := by
  by_contra! hvi
  have hki : (k : ℕ) < i := by
    by_contra! hik
    exact absurd hvi (not_lt.mpr (hv (Fin.le_iff_val_le_val.mpr hik)))
  have hvk : v k ≤ u k := by
    have hk' := hk
    rw [prefixSum_succ k.isLt, prefixSum_succ k.isLt, Fin.eta] at hk'
    exact le_of_add_le_add_left (hk'.symm.le.trans (add_le_add (h k) le_rfl))
  -- Between `k` and `i`, every coordinate of `v` is at most the one of `u`.
  have hle (l : Fin n) (hkl : k ≤ l) (hli : l ≤ i) : v l ≤ u l :=
    (hv hkl).trans (hvk.trans (huk.trans (hu hli)))
  have hstep (m : ℕ) (hm : (k : ℕ) + 1 ≤ m) : m ≤ i → prefixSum m v ≤ prefixSum m u := by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ ↦ hk.ge
    | succ m hkm ih =>
      intro hmi
      have hmn : m < n := by omega
      rw [prefixSum_succ hmn, prefixSum_succ hmn]
      refine add_le_add (ih (by omega)) (hle _ ?_ ?_)
      · simp only [Fin.le_iff_val_le_val]
        omega
      · simp only [Fin.le_iff_val_le_val]
        omega
  have hfin := h ((i : ℕ) + 1)
  rw [prefixSum_succ i.isLt, prefixSum_succ i.isLt, Fin.eta] at hfin
  exact absurd hfin (not_le.mpr (add_lt_add_of_le_of_lt (hstep i (by omega) le_rfl)
    (hvi.trans_le (hvk.trans huk))))

/-- **Majorization step** (Azar, Broder, Karlin, Upfal): if `u v : Fin n → ℕ` are antitone and
`u ≺_w v`, then one unit added at the same coordinate `i` of both keeps `u + eᵢ ≺_w v + eᵢ`. -/
theorem weaklyMajorizes_add_single {n : ℕ} {u v : Fin n → ℕ} (hu : Antitone u) (hv : Antitone v)
    (h : WeaklyMajorizes u v) (i : Fin n) :
    WeaklyMajorizes (u + Pi.single i 1) (v + Pi.single i 1) := by
  refine ⟨by simpa [sum_add_distrib] using h.sum_le, fun j ↦ maxSubsetSum_le_iff.mpr fun s hs ↦ ?_⟩
  rw [weaklyMajorizes_iff_prefixSum_of_antitone hu hv] at h
  have hj := h j
  -- The first `j` coordinates of `v + eᵢ`.
  have hfirst := prefixSum_le_maxSubsetSum j (v + Pi.single i 1)
  rw [prefixSum_add, prefixSum_single] at hfirst
  have hPv := le_self_add.trans hfirst
  have hsu := hu.sum_le_prefixSum s
  rw [hs] at hsu
  simp only [Pi.add_apply, sum_add_distrib, sum_pi_single']
  by_cases his : i ∈ s; swap
  · simp only [his, ↓reduceIte]
    omega
  simp only [his, ↓reduceIte]
  by_cases hij : (i : ℕ) < j
  · simp only [hij, ↓reduceIte] at hfirst
    omega
  simp only [hij, ↓reduceIte] at hfirst
  -- Now `j = k + 1 ≤ i`, and `s` contains `i`.
  have hrest := hu.sum_le_add_prefixSum his
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (n := #s) (card_ne_zero_of_mem his)
  rw [hk, Nat.add_sub_cancel] at hrest
  rw [hk] at hs
  have hkn : k < n := by
    have := i.isLt
    omega
  -- The first `k` coordinates and the coordinate `i` of `v + eᵢ`.
  have hlast := prefixSum_add_le_maxSubsetSum (i := i) (by omega) hs.symm (v + Pi.single i 1)
  have hik : ¬(i : ℕ) < k := by omega
  simp only [prefixSum_add, prefixSum_single, hik, ↓reduceIte, Pi.add_apply, Pi.single_eq_same,
    add_zero] at hlast
  have hsu' : prefixSum j u = prefixSum k u + u ⟨k, hkn⟩ := by
    rw [← hs]
    exact prefixSum_succ hkn u
  have hsv : prefixSum j v = prefixSum k v + v ⟨k, hkn⟩ := by
    rw [← hs]
    exact prefixSum_succ hkn v
  by_cases hlt : prefixSum j u < prefixSum j v
  · omega
  by_cases hui : u i < u ⟨k, hkn⟩
  · omega
  have hvk := le_apply_of_prefixSum_succ_eq hu hv h (by rw [Fin.val_mk, hs]; omega)
    (not_lt.mp hui)
  omega

end TauCeti
