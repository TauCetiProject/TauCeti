/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExteriorWeights.Extremal
public import TauCeti.NumberTheory.LawrenceSawin.Exceptional.Degree
import TauCeti.Data.Finset.Card
import TauCeti.Data.Nat.Choose.Basic

/-!
# Eulerian exterior weights for rows of length two and three

Let `w` be a list of `m` integer weights and `1 < k`. Suppose that the multiplicities of the
`k`th exterior power of the corresponding diagonal representation form the Eulerian row
`d A(n, ·)` of length `n`, shifted to start at some integer `s`
(`TauCeti.hasEulerianExteriorWeights`). For a smooth ample hypersurface in an abelian variety
of dimension `n`, this is the constraint that the Hodge–Tate weights impose on a convolution
group acting through an exterior power. This file derives the shape that every solution must
have for `n = 2` when `k + 1 < m` and, after the normalization `2 k ≤ m`, for `n = 3`.

* For `n = 2` and `k + 1 < m` the row is `d, d`. Then `m = 2 k`, `d = (2 k - 1).choose k`, and
  all weights but one are equal, the remaining one being adjacent to them.
* For `n = 3` the row is `d, 4 d, d`. Either `m = 4`, `k = 2` and `d = 1`, as for the exterior
  square of the weights `0, 0, 1, 1` (`TauCeti.hasEulerianExteriorWeights_threefold`), or
  `(k, m - k)` is one of the Pell pairs
  `TauCeti.exceptionalPair j` with `j ≥ 1`, `d` is the exceptional degree
  `TauCeti.exceptionalDegree j`, and all weights but two are equal, the remaining two lying one
  on either side of them.

Both proofs start from the width equation `TauCeti.hasEulerianExteriorWeights.width_eq`, which
bounds how far the weights spread, and compare the two endpoint multiplicities computed by
`TauCeti.hasEulerianExteriorWeights.eq_choose` and its dual with the total dimension
`m.choose k = n! d`.

## Main results

* `TauCeti.surface_exterior_classification`: the case `n = 2`, assuming `k + 1 < m`.
* `TauCeti.threefold_exterior_classification`: the case `n = 3`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemmas B.4–B.8.
-/

public section

open scoped Finset

namespace TauCeti

variable {m k d : ℕ} {w : Fin m → ℤ} {s : ℤ}

/-- The number of indices lighter than `v` is at most their total deficit from `v`. -/
private theorem card_filter_lt_le_sum (w : Fin m → ℤ) (v : ℤ) :
    (#{a | w a < v} : ℤ) ≤ ∑ a with w a < v, (v - w a) := by
  simpa using Finset.card_nsmul_le_sum _ (fun a => v - w a) 1 fun a ha => by
    simp only [Finset.mem_filter] at ha
    omega

/-- The number of indices heavier than `v` is at most their total excess over `v`. -/
private theorem card_filter_gt_le_sum (w : Fin m → ℤ) (v : ℤ) :
    (#{a | v < w a} : ℤ) ≤ ∑ a with v < w a, (w a - v) := by
  simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub] using
    card_filter_lt_le_sum (fun a => -w a) (-v)

/-- If the total deficit from `v` of the indices lighter than `v` is at most their number, each
of them has weight `v - 1`. -/
private theorem eq_sub_one_of_sum_le_card {v : ℤ}
    (hL : ∑ a with w a < v, (v - w a) ≤ #{a | w a < v}) {a : Fin m} (ha : w a < v) :
    w a = v - 1 := by
  -- Every index lighter than `v` contributes at least one to the deficit, so each contributes
  -- exactly one.
  have hle : ∀ b ∈ ({b | w b < v} : Finset (Fin m)), (1 : ℤ) ≤ v - w b := fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    omega
  have hsum : ∑ b with w b < v, (1 : ℤ) = ∑ b with w b < v, (v - w b) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_antisymm (card_filter_lt_le_sum w v) hL
  have := (Finset.sum_eq_sum_iff_of_le hle).1 hsum a (by simpa using ha)
  omega

/-- If the total excess over `v` of the indices heavier than `v` is at most their number, each
of them has weight `v + 1`. -/
private theorem eq_add_one_of_sum_le_card {v : ℤ}
    (hU : ∑ a with v < w a, (w a - v) ≤ #{a | v < w a}) {a : Fin m} (ha : v < w a) :
    w a = v + 1 := by
  have := eq_sub_one_of_sum_le_card (w := fun a => -w a) (v := -v)
    (by simpa only [neg_lt_neg_iff, sub_neg_eq_add, neg_add_eq_sub] using hU) (a := a)
    (by simpa using ha)
  omega

/-- If the deficit below `v` and the excess above `v` are at most the numbers of indices below
and above `v`, every weight lies in `{v - 1, v, v + 1}`. -/
private theorem shape_of_sum_le_card {v : ℤ}
    (hL : ∑ a with w a < v, (v - w a) ≤ #{a | w a < v})
    (hU : ∑ a with v < w a, (w a - v) ≤ #{a | v < w a}) :
    (∀ i, w i = v - 1 ∨ w i = v ∨ w i = v + 1) ∧
      #{a | w a = v - 1} = #{a | w a < v} ∧ #{a | w a = v + 1} = #{a | v < w a} := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rcases lt_trichotomy (w i) v with hi | hi | hi
    · exact Or.inl (eq_sub_one_of_sum_le_card hL hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (eq_add_one_of_sum_le_card hU hi))
  · congr 1
    exact Finset.filter_congr fun a _ => ⟨by omega, eq_sub_one_of_sum_le_card hL⟩
  · congr 1
    exact Finset.filter_congr fun a _ => ⟨by omega, eq_add_one_of_sum_le_card hU⟩

/-! ### Rows of length two -/

/-- The counting step for rows of length two. Let `c`, `e` and `c'` be the numbers of weights
below, at and above `v`, with `c + c' = 1`. If the lightest and heaviest `k`-subsets are both
counted by `d > 0`, then `m = 2 k` and `d = (2 k - 1).choose k`. -/
private theorem surface_counts {c e c' : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hpart : c + e + c' = m) (hdl : d = e.choose (k - c)) (hdu : d = e.choose (k - c'))
    (hc : c + c' = 1) :
    m = 2 * k ∧ d = (2 * k - 1).choose k := by
  have hchoose : d = (m - 1).choose (k - 1) ∧ d = (m - 1).choose k := by
    rcases (show c = 1 ∧ c' = 0 ∨ c = 0 ∧ c' = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rwa [show e = m - 1 by omega] at hdl, by rwa [show e = m - 1 by omega] at hdu⟩
    · exact ⟨by rwa [show e = m - 1 by omega] at hdu, by rwa [show e = m - 1 by omega] at hdl⟩
  -- Equal adjacent binomial coefficients `(m - 1).choose (k - 1) = (m - 1).choose k` force
  -- `m = 2 k`.
  have hm : m = 2 * k := by
    have hsucc := Nat.choose_succ_right_eq (m - 1) (k - 1)
    rw [Nat.sub_add_cancel hk, ← hchoose.1, ← hchoose.2] at hsucc
    have := Nat.eq_of_mul_eq_mul_left hd hsucc
    omega
  exact ⟨hm, by rw [hchoose.2, hm]⟩

/-- The case `2 k ≤ m` of `TauCeti.surface_exterior_classification`. -/
private theorem surface_exterior_classification_of_two_mul_le (hk : 1 < k) (hkm : 2 * k ≤ m)
    (h : hasEulerianExteriorWeights w k 2 d s) :
    m = 2 * k ∧ d = (2 * k - 1).choose k ∧
      ∃ v : ℤ, (∀ i, w i = v ∨ w i = v + 1) ∧
        (#{i | w i = v} = 1 ∨ #{i | w i = v + 1} = 1) := by
  obtain ⟨hd, v, v', hvv', hwidth, hdl, hdu⟩ := h.exists_extremal hkm
  have hL := card_filter_lt_le_sum w v
  have hU := card_filter_gt_le_sum w v'
  push_cast at hwidth
  -- Since `2 ≤ k`, a width of one forces `v' = v`.
  obtain rfl : v = v' := by
    by_contra hne
    have : (2 : ℤ) ≤ k * (v' - v) := by nlinarith [(by omega : 1 ≤ v' - v)]
    omega
  simp only [sub_self, mul_zero, add_zero] at hwidth
  -- Exactly one index is not of weight `v`, and it is adjacent to `v`.
  have hLs : #{a | w a < v} = 0 → ∑ a with w a < v, (v - w a) = 0 := fun h0 => by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
  have hUs : #{a | v < w a} = 0 → ∑ a with v < w a, (w a - v) = 0 := fun h0 => by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
  have hc : #{a | w a < v} + #{a | v < w a} = 1 := by omega
  obtain ⟨hshape, hlow, hhigh⟩ := shape_of_sum_le_card (w := w) (v := v) (by omega) (by omega)
  obtain ⟨hm, hdm⟩ := surface_counts hd (by omega)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_lt_add_card_filter_eq_add_card_filter_lt Finset.univ w v) hdl hdu hc
  refine ⟨hm, hdm, ?_⟩
  -- A weight class that is empty cannot be taken by any index.
  have hempty (u : ℤ) (hu : #{a | w a = u} = 0) (i : Fin m) : w i ≠ u := fun hi =>
    Finset.card_ne_zero.mpr ⟨i, by simpa using hi⟩ hu
  rcases (show #{a | w a < v} = 1 ∧ #{a | v < w a} = 0 ∨
      #{a | w a < v} = 0 ∧ #{a | v < w a} = 1 by omega) with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · refine ⟨v - 1, fun i => ?_, Or.inl (hlow.trans h1)⟩
    rcases hshape i with hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr (by omega)
    · exact absurd hi (hempty _ (hhigh.trans h0) i)
  · refine ⟨v, fun i => ?_, Or.inr (hhigh.trans h1)⟩
    rcases hshape i with hi | hi | hi
    · exact absurd hi (hempty _ (hlow.trans h0) i)
    · exact Or.inl hi
    · exact Or.inr hi

/-- **Eulerian exterior weights for rows of length two** (Lawrence–Sawin, Lemma B.4). If
`1 < k < m - 1` and the `k`th exterior power of the weights `w` has the multiplicities `d, d`
at two consecutive integers and none elsewhere, then `m = 2 k`, `d = (2 k - 1).choose k`, and
the weights take two adjacent values `v` and `v + 1`, one of which is taken by a single index. -/
theorem surface_exterior_classification (hk : 1 < k) (hkm : k + 1 < m)
    (h : hasEulerianExteriorWeights w k 2 d s) :
    m = 2 * k ∧ d = (2 * k - 1).choose k ∧
      ∃ v : ℤ, (∀ i, w i = v ∨ w i = v + 1) ∧
        (#{i | w i = v} = 1 ∨ #{i | w i = v + 1} = 1) := by
  rcases le_or_gt (2 * k) m with hkm' | hkm'
  · exact surface_exterior_classification_of_two_mul_le hk hkm' h
  · -- The complementary exponent `m - k` would satisfy `m = 2 (m - k)`, contradicting `m < 2 k`.
    have := (surface_exterior_classification_of_two_mul_le (k := m - k) (by omega) (by omega)
      (h.compl (by omega))).1
    omega

/-! ### Rows of length three -/

/-- The counting step for rows of length three when all weights lie in `{v, v + 1}` and `k = 2`:
if `p` weights equal `v` and `q` equal `v + 1`, the endpoint counts `p.choose 2 = q.choose 2 = d`
and the total `(p + q).choose 2 = 6 d` force `p = q = 2` and `d = 1`. -/
private theorem threefold_counts_two_valued {p q : ℕ} (hd : 0 < d) (hp : p.choose 2 = d)
    (hq : q.choose 2 = d) (htotal : (p + q).choose 2 = 6 * d) : p = 2 ∧ q = 2 ∧ d = 1 := by
  rw [Nat.add_choose_two, hp, hq] at htotal
  have hp2 := Nat.sq_eq_add_two_mul_choose_two p
  have hq2 := Nat.sq_eq_add_two_mul_choose_two q
  rw [hp] at hp2
  rw [hq] at hq2
  obtain rfl : p = q := by nlinarith
  have : p = 2 := by nlinarith
  exact ⟨this, this, by nlinarith⟩

/-- The counting step for rows of length three when all weights lie in `{v - 1, v, v + 1}`.
Let `c`, `e` and `c'` be the numbers of weights below, at and above `v`, with `0 < c + c' ≤ 2`.
If the lightest and heaviest `k`-subsets are both counted by `d > 0` and there are `6 d` subsets
in all, then either `m = 4`, `k = 2` and `d = 1`, or `c = c' = 1`. -/
private theorem threefold_counts {c e c' : ℕ} (hk : 1 < k) (hkm : 2 * k ≤ m)
    (htotal : m.choose k = 6 * d) (hpart : c + e + c' = m) (hdl : d = e.choose (k - c))
    (hdu : d = e.choose (k - c')) (hc : c + c' ≤ 2) (hc0 : 0 < c + c') :
    (m = 4 ∧ k = 2 ∧ d = 1) ∨ (c = 1 ∧ c' = 1) := by
  wlog hcc : c ≤ c' generalizing c c'
  · exact (this (by omega) hdu hdl (by omega) (by omega) (by omega)).imp id fun h => ⟨h.2, h.1⟩
  have hd : 0 < d := by
    have := Nat.choose_pos (by omega : k ≤ m)
    omega
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 2 := ⟨m - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases (show c = 0 ∧ c' = 1 ∨ c = 0 ∧ c' = 2 ∨ c = 1 ∧ c' = 1 by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- A single weight differs from `v`: the two endpoint counts, `(N + 1).choose (j + 2)` and
    -- `(N + 1).choose (j + 1)`, account for only `2 d` of the `6 d` subsets.
    obtain rfl : e = N + 1 := by omega
    have hpascal : (N + 2).choose (j + 2) = (N + 1).choose (j + 1) + (N + 1).choose (j + 2) :=
      Nat.choose_succ_succ' (N + 1) (j + 1)
    have : j + 2 - 1 = j + 1 := rfl
    rw [this] at hdu
    rw [Nat.sub_zero] at hdl
    omega
  · -- Two weights on the same side of `v`: the endpoint counts `N.choose (j + 2) = N.choose j = d`
    -- and the total force `N.choose (j + 1) = 2 d`, and then `j = 0` and `N = 2`.
    left
    obtain rfl : N = e := by omega
    rw [Nat.sub_zero] at hdl
    rw [Nat.add_sub_cancel] at hdu
    have hpascal : (N + 2).choose (j + 2) = N.choose j + 2 * N.choose (j + 1) +
        N.choose (j + 2) := by
      rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ']
      ring
    have hmid : N.choose (j + 1) = 2 * d := by omega
    have h1 := Nat.choose_succ_right_eq N j
    have h2 := Nat.choose_succ_right_eq N (j + 1)
    rw [hmid, ← hdu] at h1
    rw [hmid, ← hdl] at h2
    have e1 := Nat.eq_of_mul_eq_mul_left hd (by linarith : d * (2 * (j + 1)) = d * (N - j))
    have e2 := Nat.eq_of_mul_eq_mul_left hd
      (by linarith : d * (j + 1 + 1) = d * (2 * (N - (j + 1))))
    obtain rfl : j = 0 := by omega
    obtain rfl : N = 2 := by omega
    exact ⟨rfl, rfl, by simpa using hdl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The Pell step for rows of length three: if `1 < k`, `2 k ≤ m` and the total dimension
`m.choose k` is six times the endpoint count `d = (m - 2).choose (k - 1)`, then `(k, m - k)` is
an exceptional pair of index at least one and `d` is its exceptional degree. -/
private theorem threefold_pell (hk : 1 < k) (hkm : 2 * k ≤ m) (htotal : m.choose k = 6 * d)
    (hdl : d = (m - 2).choose (k - 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ m = (exceptionalPair j).1 + (exceptionalPair j).2 ∧
      k = (exceptionalPair j).1 ∧ d = exceptionalDegree j := by
  have hpell := (choose_eq_six_mul_iff_pell (a := k) (b := m - k) (by omega) (by omega)).1 (by
    rw [Nat.add_sub_cancel' (by omega : k ≤ m), htotal, hdl])
  obtain ⟨j, hj, -⟩ := (exceptionalPair_classification k (m - k) (by omega) (by omega)).1 hpell
  refine ⟨j, Nat.one_le_iff_ne_zero.mpr fun hj0 => ?_, by rw [hj]; omega, by rw [hj], ?_⟩
  · rw [hj0, exceptionalPair_zero, Prod.mk.injEq] at hj
    omega
  · rw [exceptionalDegree_eq_choose, hj, hdl, Nat.add_sub_cancel' (by omega : k ≤ m)]

/-- **Eulerian exterior weights for rows of length three** (Lawrence–Sawin, Lemmas B.5–B.8).
Let `1 < k` and `2 k ≤ m`, and suppose that the `k`th exterior power of the weights `w` has the
multiplicities `d, 4 d, d` at three consecutive integers and none elsewhere. Then either
`m = 4`, `k = 2` and `d = 1`, or there is `j ≥ 1` with `(k, m - k) = exceptionalPair j` and
`d = exceptionalDegree j`; in the latter case there is `v` such that every weight is `v - 1`,
`v` or `v + 1`, and exactly one index has weight `v - 1` and exactly one has weight `v + 1`.
The normalization `2 k ≤ m` is needed for `k` to be the smaller entry of the pair: the
complementary exponent `m - k` satisfies the same hypotheses with `2 (m - k) ≥ m`. -/
theorem threefold_exterior_classification (hk : 1 < k) (hkm : 2 * k ≤ m)
    (h : hasEulerianExteriorWeights w k 3 d s) :
    (m = 4 ∧ k = 2 ∧ d = 1) ∨
      ∃ j : ℕ, 1 ≤ j ∧ m = (exceptionalPair j).1 + (exceptionalPair j).2 ∧
        k = (exceptionalPair j).1 ∧ d = exceptionalDegree j ∧
        ∃ v : ℤ, (∀ i, w i = v - 1 ∨ w i = v ∨ w i = v + 1) ∧
          #{i | w i = v - 1} = 1 ∧ #{i | w i = v + 1} = 1 := by
  obtain ⟨hd, v, v', hvv', hwidth, hdl, hdu⟩ := h.exists_extremal hkm
  have htotal : m.choose k = 6 * d := h.choose_eq three_pos
  have hL := card_filter_lt_le_sum w v
  have hU := card_filter_gt_le_sum w v'
  push_cast at hwidth
  rcases hvv'.lt_or_eq with hlt | rfl
  · -- If `v < v'`, the width `k (v' - v) = 2` forces `k = 2`, `v' = v + 1`, and no weight lies
    -- outside `{v, v + 1}`; comparing the two endpoint counts with the total gives `m = 4`.
    left
    have : (0 : ℤ) ≤ (k - 2) * (v' - v) := mul_nonneg (by omega) (by omega)
    have hv1 : v' - v = 1 := by nlinarith
    obtain rfl : k = 2 := by nlinarith
    obtain rfl : v' = v + 1 := by omega
    have hpart : #{a | w a < v} + #{a | w a = v} + #{a | w a = v + 1} + #{a | v + 1 < w a} = m := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun a _ => show (if w a < v then 1 else 0) +
        (if w a = v then 1 else 0) + (if w a = v + 1 then 1 else 0) +
        (if v + 1 < w a then 1 else 0) = 1 by split_ifs <;> omega]
      simp
    rw [show #{a | w a < v} = 0 by omega, Nat.sub_zero] at hdl
    rw [show #{a | v + 1 < w a} = 0 by omega, Nat.sub_zero] at hdu
    rw [show m = #{a | w a = v} + #{a | w a = v + 1} by omega] at htotal ⊢
    have := threefold_counts_two_valued hd hdl.symm hdu.symm htotal
    omega
  · simp only [sub_self, mul_zero, add_zero] at hwidth
    have hLs : #{a | w a < v} = 0 → ∑ a with w a < v, (v - w a) = 0 := fun h0 => by
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    have hUs : #{a | v < w a} = 0 → ∑ a with v < w a, (w a - v) = 0 := fun h0 => by
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    have hpart : #{a | w a < v} + #{a | w a = v} + #{a | v < w a} = m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_lt_add_card_filter_eq_add_card_filter_lt Finset.univ w v
    rcases threefold_counts hk hkm htotal hpart hdl hdu (by omega) (by omega)
      with hm | ⟨hc, hc'⟩
    · exact Or.inl hm
    · -- One weight on each side of `v`: the Pell case.
      right
      rw [hc, show #{a | w a = v} = m - 2 by omega] at hdl
      obtain ⟨j, hj, hm, hkj, hdj⟩ := threefold_pell hk hkm htotal hdl
      obtain ⟨hshape, hlow, hhigh⟩ := shape_of_sum_le_card (w := w) (v := v) (by omega) (by omega)
      exact ⟨j, hj, hm, hkj, hdj, v, hshape, hlow.trans hc, hhigh.trans hc'⟩

end TauCeti
