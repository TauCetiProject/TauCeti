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
# Eulerian exterior weights for rows of length two, three and four

Let `w` be a list of `m` integer weights and `1 < k`. Suppose that the multiplicities of the
`k`th exterior power of the corresponding diagonal representation form the Eulerian row
`d A(n, ·)` of length `n`, shifted to start at some integer `s`
(`TauCeti.hasEulerianExteriorWeights`). For a smooth ample hypersurface in an abelian variety
of dimension `n`, this is the constraint that the Hodge–Tate weights impose on a convolution
group acting through an exterior power. This file derives the shape that every solution must
have for `n = 2` when `k + 1 < m` and, after the normalization `2 k ≤ m`, for `n = 3`, and shows
that there is no solution for `n = 4` when `1 < k < m - 1`.

* For `n = 2` and `k + 1 < m` the row is `d, d`. Then `m = 2 k`, `d = (2 k - 1).choose k`, and
  all weights but one are equal, the remaining one being adjacent to them.
* For `n = 3` the row is `d, 4 d, d`. Either `m = 4`, `k = 2` and `d = 1`, as for the exterior
  square of the weights `0, 0, 1, 1` (`TauCeti.hasEulerianExteriorWeights_threefold`), or
  `(k, m - k)` is one of the Pell pairs
  `TauCeti.exceptionalPair j` with `j ≥ 1`, `d` is the exceptional degree
  `TauCeti.exceptionalDegree j`, and all weights but two are equal, the remaining two lying one
  on either side of them.
* For `n = 4` the row is `d, 11 d, 11 d, d`, and no weights realize it, whatever `d`.

All three proofs start from the width equation `TauCeti.hasEulerianExteriorWeights.width_eq`,
which bounds how far the weights spread. For `n = 2` and `n = 3` it suffices to compare the two
endpoint multiplicities computed by `TauCeti.hasEulerianExteriorWeights.eq_choose` and its dual
with the total dimension `m.choose k = n! d`. For `n = 4` the proof compares the endpoint
multiplicities `d` with the two interior ones `11 d`, computed by
`TauCeti.hasEulerianExteriorWeights.mul_eulerianNumber_one_eq` and its dual. Dividing by `d`
turns each interior entry into a sum of two binomial ratios, and every spread of the weights that
the width equation allows violates one of these ratio equations.

## Main results

* `TauCeti.surface_exterior_classification`: the case `n = 2`, assuming `k + 1 < m`.
* `TauCeti.threefold_exterior_classification`: the case `n = 3`.
* `TauCeti.fourfold_exterior_obstruction`: the case `n = 4`, assuming `1 < k` and `k + 1 < m`.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Appendix B, Lemmas B.4–B.9.
-/

public section

open scoped Finset

namespace TauCeti

variable {m k d : ℕ} {w : Fin m → ℤ} {s : ℤ}

/-- If the deficit below `v` and the excess above `v` are at most the numbers of indices below
and above `v`, every weight lies in `{v - 1, v, v + 1}`. -/
private theorem shape_of_sum_le_card {v : ℤ}
    (hL : ∑ a with w a < v, (v - w a) ≤ #{a | w a < v})
    (hU : ∑ a with v < w a, (w a - v) ≤ #{a | v < w a}) :
    (∀ i, w i = v - 1 ∨ w i = v ∨ w i = v + 1) ∧
      #{a | w a = v - 1} = #{a | w a < v} ∧ #{a | w a = v + 1} = #{a | v < w a} := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rcases lt_trichotomy (w i) v with hi | hi | hi
    · exact Or.inl (Finset.eq_sub_one_of_sum_sub_le_card hL (Finset.mem_univ i) hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Finset.eq_add_one_of_sum_sub_le_card hU (Finset.mem_univ i) hi))
  · congr 1
    exact Finset.filter_congr fun a _ =>
      ⟨by omega, Finset.eq_sub_one_of_sum_sub_le_card hL (Finset.mem_univ a)⟩
  · congr 1
    exact Finset.filter_congr fun a _ =>
      ⟨by omega, Finset.eq_add_one_of_sum_sub_le_card hU (Finset.mem_univ a)⟩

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
  have hL := Finset.card_filter_lt_le_sum_sub Finset.univ w v
  have hU := Finset.card_filter_gt_le_sum_sub Finset.univ w v'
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
  have hL := Finset.card_filter_lt_le_sum_sub Finset.univ w v
  have hU := Finset.card_filter_gt_le_sum_sub Finset.univ w v'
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

/-! ### Rows of length four -/

/-- Bounds on the deficit `L = ∑_{w a < v} (v - w a)` of the indices lighter than `v`, in terms of
their number `c` and the number `c₁` of indices of weight `v - 1`: `c₁ ≤ c ≤ L`, `2 c ≤ L + c₁`,
and `L = c` if all of them have weight `v - 1`. -/
private theorem deficit_bounds (v : ℤ) :
    #{a | w a = v - 1} ≤ #{a | w a < v} ∧
      (#{a | w a < v} : ℤ) ≤ ∑ a with w a < v, (v - w a) ∧
      2 * (#{a | w a < v} : ℤ) ≤ ∑ a with w a < v, (v - w a) + #{a | w a = v - 1} ∧
      (#{a | w a = v - 1} < #{a | w a < v} ∨
        ∑ a with w a < v, (v - w a) = #{a | w a < v}) := by
  have hsub : ({a | w a = v - 1} : Finset (Fin m)) ⊆ ({a | w a < v} : Finset (Fin m)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  refine ⟨Finset.card_le_card hsub, Finset.card_filter_lt_le_sum_sub _ w v, ?_, ?_⟩
  · -- Each index lighter than `v` contributes at least two, counting one more at weight `v - 1`.
    have hcount : ∑ a with w a < v, (if w a = v - 1 then (1 : ℤ) else 0) =
        #{a | w a = v - 1} := by
      rw [Finset.sum_boole, Finset.filter_filter,
        Finset.filter_congr fun a _ => show w a < v ∧ w a = v - 1 ↔ w a = v - 1 by omega]
    have := Finset.card_nsmul_le_sum ({a | w a < v} : Finset (Fin m))
      (fun a => v - w a + if w a = v - 1 then 1 else 0) 2 fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, hcount, nsmul_eq_mul] at this
    linarith
  · refine (Finset.card_le_card hsub).lt_or_eq.imp_right fun heq => ?_
    rw [← Finset.eq_of_subset_of_card_le hsub heq.ge,
      Finset.sum_congr rfl fun a ha => show v - w a = 1 by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        omega]
    simp

/-- The bounds of `deficit_bounds` for the excess `U = ∑_{v' < w a} (w a - v')` of the indices
heavier than `v'`, their number and the number of indices of weight `v' + 1`. -/
private theorem excess_bounds (v' : ℤ) :
    #{a | w a = v' + 1} ≤ #{a | v' < w a} ∧
      (#{a | v' < w a} : ℤ) ≤ ∑ a with v' < w a, (w a - v') ∧
      2 * (#{a | v' < w a} : ℤ) ≤ ∑ a with v' < w a, (w a - v') + #{a | w a = v' + 1} ∧
      (#{a | w a = v' + 1} < #{a | v' < w a} ∨
        ∑ a with v' < w a, (w a - v') = #{a | v' < w a}) := by
  have h := deficit_bounds (w := fun a => -w a) (-v')
  rw [Finset.filter_congr fun a _ => show -w a = -v' - 1 ↔ w a = v' + 1 by omega,
    Finset.filter_congr fun a _ => show -w a < -v' ↔ v' < w a by omega,
    Finset.sum_congr rfl fun a _ => show -v' - -w a = w a - v' by ring] at h
  exact h

/-- The arithmetic of rows of length four when the lightest and heaviest `k`-subsets share their
pivot weight `v = v'`. Here `r` and `r'` are their numbers of members of weight `v`, `t` and `t'`
the numbers of indices of weight `v` they omit, `c` and `c'` the numbers of indices below and
above `v`, `a₁` and `b₁` those at `v - 1` and `v + 1`, and `L` and `U` the deficit and the excess.
The equations `hQ` and `hQ'` are the second and third entries `11 d` of the row with the
binomial ratios cleared, and `L + U = 3` is the width equation. -/
private theorem fourfold_eq_aux {r t r' t' c c' a₁ b₁ : ℕ} {L U : ℤ}
    (hrt : r + t = r' + t') (hc : r + c = r' + c')
    (hQ : 11 * ((r + 1) * (t + 1)) = a₁ * t * (t + 1) + b₁ * r * (r + 1))
    (hQ' : 11 * ((r' + 1) * (t' + 1)) = b₁ * t' * (t' + 1) + a₁ * r' * (r' + 1))
    (hadj : r' + 1 = r → r = t + 1) (hadj' : r + 1 = r' → r' = t' + 1)
    (ha : a₁ ≤ c) (hcL : (c : ℤ) ≤ L) (h2c : 2 * (c : ℤ) ≤ L + a₁) (hac : a₁ < c ∨ L = c)
    (hb : b₁ ≤ c') (hcU : (c' : ℤ) ≤ U) (h2c' : 2 * (c' : ℤ) ≤ U + b₁) (hbc : b₁ < c' ∨ U = c')
    (hLU : L + U = 3) : False := by
  -- The hypotheses are symmetric under exchanging the two sides, so we may assume `L ≤ U`.
  wlog hle : L ≤ U generalizing r t r' t' c c' a₁ b₁ L U
  · exact this hrt.symm hc.symm hQ' hQ hadj' hadj hb hcU h2c' hbc ha hcL h2c hac (by omega)
      (by omega)
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, L = l := ⟨L.toNat, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, U = u := ⟨U.toNat, by omega⟩
  norm_cast at hcL h2c hac hcU h2c' hbc hLU hle
  -- Most cases cancel the two ratio equations to linear ones.
  have hcancel (z : ℕ) {x y : ℕ} (h : x * (z + 1) = y * (z + 1)) : x = y :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos z) h
  obtain rfl : u = 3 - l := by omega
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · -- No index below `v`; the excess `3` is one index at `v + 3`, indices at `v + 1` and
    -- `v + 2`, or three indices at `v + 1`.
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ a₁ = 0 := by omega
    rcases (show c' = 1 ∧ b₁ = 0 ∨ c' = 2 ∧ b₁ = 1 ∨ c' = 3 ∧ b₁ = 3 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hQ
    · have e1 : 11 * (t + 1) = r := hcancel r (by linarith)
      have e2 : 11 * (r' + 1) = t' := hcancel t' (by linarith)
      omega
    · have e1 : 11 * (t + 1) = 3 * r := hcancel r (by linarith)
      have e2 : 11 * (r' + 1) = 3 * t' := hcancel t' (by linarith)
      omega
  · -- One index at `v - 1`; the excess `2` is one index at `v + 2` or two at `v + 1`.
    obtain ⟨rfl, rfl⟩ : c = 1 ∧ a₁ = 1 := by omega
    rcases (show c' = 1 ∧ b₁ = 0 ∨ c' = 2 ∧ b₁ = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : 11 * (r + 1) = t := hcancel t (by linarith)
      have e2 : 11 * (t' + 1) = r' := hcancel r' (by linarith)
      omega
    · obtain rfl := hadj (by omega)
      nlinarith

/-- The arithmetic of rows of length four when the lightest and heaviest `k`-subsets have
different pivot weights, necessarily `v` and `v' = v + 1`. Here `e` and `e'` are the numbers of
indices of weight `v` and `v + 1`, `c` and `c'` the numbers below `v` and above `v + 1`, `a₁` and
`b₁` those at `v - 1` and `v + 2`, and `L` and `U` the deficit and the excess. The hypotheses
`hQ` and `hQ'` are the second and third entries `11 d` of the row with the binomial ratios
cleared, and `L + U + k = 3` is the width equation. -/
private theorem fourfold_lt_aux {k e e' c c' a₁ b₁ d : ℕ} {L U : ℤ} (hk : 1 < k)
    (hre : k - c ≤ e) (hre' : k - c' ≤ e') (hde : d = e.choose (k - c))
    (hde' : d = e'.choose (k - c'))
    (hQ : 11 * ((k - c + 1) * (e - (k - c) + 1)) =
      a₁ * (e - (k - c)) * (e - (k - c) + 1) + e' * (k - c) * (k - c + 1))
    (hQ' : 11 * ((k - c' + 1) * (e' - (k - c') + 1)) =
      b₁ * (e' - (k - c')) * (e' - (k - c') + 1) + e * (k - c') * (k - c' + 1))
    (ha : a₁ ≤ c) (hcL : (c : ℤ) ≤ L) (h2c : 2 * (c : ℤ) ≤ L + a₁) (hac : a₁ < c ∨ L = c)
    (hb : b₁ ≤ c') (hcU : (c' : ℤ) ≤ U) (h2c' : 2 * (c' : ℤ) ≤ U + b₁) (hbc : b₁ < c' ∨ U = c')
    (hw : L + U + k = 3) : False := by
  rcases (show k = 3 ∧ c = 0 ∧ c' = 0 ∨ k = 2 ∧ c = 1 ∧ a₁ = 1 ∧ c' = 0 ∨
      k = 2 ∧ c = 0 ∧ c' = 1 ∧ b₁ = 1 by omega) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- `k = 3` and all weights are `v` or `v + 1`: both ratio equations are linear.
    obtain rfl : a₁ = 0 := by omega
    obtain rfl : b₁ = 0 := by omega
    norm_num at hQ hQ' hre hre'
    omega
  · -- `k = 2`, one index at `v - 1`: then `d = e = e'.choose 2` forces `e' = 11` and `e = 55`.
    obtain rfl : b₁ = 0 := by omega
    norm_num at hQ hQ' hre hre' hde hde'
    have h2 : e'.choose 2 * 2 = e' * (e' - 1) := by simpa using Nat.choose_succ_right_eq e' 1
    rw [← hde', hde] at h2
    have h3 : 11 * (e' - 1) = 2 * e := by omega
    obtain rfl : e' = 11 := (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e' - 1) (by linarith)).symm
    obtain rfl : e = 55 := by omega
    norm_num at hQ
  · -- `k = 2`, one index at `v + 2`: then `d = e' = e.choose 2` forces `e = 11` and `e' = 55`.
    obtain rfl : a₁ = 0 := by omega
    norm_num at hQ hQ' hre hre' hde hde'
    have h2 : e.choose 2 * 2 = e * (e - 1) := by simpa using Nat.choose_succ_right_eq e 1
    rw [← hde, hde'] at h2
    have h3 : 11 * (e - 1) = 2 * e' := by omega
    obtain rfl : e = 11 := (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e - 1) (by linarith)).symm
    obtain rfl : e' = 55 := by omega
    norm_num at hQ'

/-- The case `2 k ≤ m` of `TauCeti.fourfold_exterior_obstruction`, given a lightest `k`-subset
`S` with heaviest weight `v` and a heaviest `k`-subset `T` with lightest weight `v'`. -/
private theorem fourfold_exterior_obstruction_of_extremal (hk : 1 < k) (hkm : 2 * k ≤ m)
    (h : hasEulerianExteriorWeights w k 4 d s) (hd : 0 < d) {S T : Finset (Fin m)}
    (hS : S.card = k) (hSs : ∑ a ∈ S, w a = s) (hT : T.card = k)
    (hTs : ∑ a ∈ T, w a = s + (4 : ℕ) - 1) {v v' : ℤ} (hv : IsGreatest (w '' S) v)
    (hv' : IsLeast (w '' T) v') : False := by
  -- The extremal data on both sides: the counts `d` of the extremal subsets, the second and
  -- third entries `11 d` of the row, and the width equation.
  have hr := card_filter_lt_lt_card_of_forall_sum_le (h.forall_sum_le_of_sum_eq hS hSs) hv
  have hr' := card_filter_gt_lt_card_of_forall_sum_le' (h.forall_sum_le_of_sum_eq' hT hTs) hv'
  rw [hS] at hr
  rw [hT] at hr'
  have hE1 := h.eq_choose hS hSs hv
  have hE1' := h.eq_choose' hT hTs hv'
  have hQ := h.eulerianNumber_one_mul_eq hS hSs hv
  have hQ' := h.eulerianNumber_one_mul_eq' hT hTs hv'
  rw [show eulerianNumber 4 1 = 11 by rw [eulerianNumber_one_right]; rfl] at hQ hQ'
  have hre (e r : ℕ) (her : d = e.choose r) : r ≤ e := by
    by_contra hre
    rw [Nat.choose_eq_zero_of_lt (by omega)] at her
    omega
  have hwidth := h.width_eq hS hSs hT hTs hv hv'
  push_cast at hwidth
  obtain ⟨ha, hcL, h2c, hac⟩ := deficit_bounds (w := w) v
  obtain ⟨hb, hcU, h2c', hbc⟩ := excess_bounds (w := w) v'
  rcases (h.le_of_mem_image_of_sum_eq hkm hS hSs hT hTs hv.1 hv'.1).lt_or_eq with hlt | rfl
  · -- Different pivot weights: the width `k (v' - v) ≤ 3` with `k ≥ 2` forces `v' = v + 1`.
    obtain rfl : v' = v + 1 := by nlinarith
    rw [add_sub_cancel_right] at hQ'
    exact fourfold_lt_aux hk (hre _ _ hE1) (hre _ _ hE1') hE1 hE1' hQ hQ' ha hcL h2c hac hb hcU
      h2c' hbc (by rw [add_sub_cancel_left, mul_one] at hwidth; exact hwidth)
  · -- Equal pivot weights.
    have := hre _ _ hE1
    have := hre _ _ hE1'
    refine fourfold_eq_aux (by omega) (by omega) hQ hQ' (fun h1 => ?_) (fun h1 => ?_) ha hcL h2c
      hac hb hcU h2c' hbc (by simpa using hwidth)
    -- Equal adjacent binomial coefficients `e.choose (r + 1) = e.choose r = d` force
    -- `r + 1 = e - r`.
    · have := Nat.choose_succ_right_eq #{a | w a = v} (k - #{a | v < w a})
      rw [h1, ← hE1, ← hE1'] at this
      have := Nat.eq_of_mul_eq_mul_left hd this
      omega
    · have := Nat.choose_succ_right_eq #{a | w a = v} (k - #{a | w a < v})
      rw [h1, ← hE1, ← hE1'] at this
      have := Nat.eq_of_mul_eq_mul_left hd this
      omega

/-- The case `2 k ≤ m` of `TauCeti.fourfold_exterior_obstruction`. -/
private theorem fourfold_exterior_obstruction_of_two_mul_le (hk : 1 < k) (hkm : 2 * k ≤ m) :
    ¬ hasEulerianExteriorWeights w k 4 d s := by
  intro h
  obtain ⟨hd, -⟩ := h.exists_extremal hkm
  obtain ⟨S, hS, hSs⟩ := h.exists_card_eq_sum_eq four_pos hd
  obtain ⟨T, hT, hTs⟩ := h.exists_card_eq_sum_eq' four_pos hd
  obtain ⟨j, hj, hjS⟩ := S.exists_max_image w (Finset.card_pos.mp (by omega))
  obtain ⟨j', hj', hjT⟩ := T.exists_min_image w (Finset.card_pos.mp (by omega))
  exact fourfold_exterior_obstruction_of_extremal hk hkm h hd hS hSs hT hTs
    ⟨Set.mem_image_of_mem w hj, by rintro _ ⟨a, ha, rfl⟩; exact hjS a ha⟩
    ⟨Set.mem_image_of_mem w hj', by rintro _ ⟨a, ha, rfl⟩; exact hjT a ha⟩

/-- **No Eulerian exterior weights for rows of length four** (Lawrence–Sawin, Lemma B.9). If
`1 < k < m - 1`, the multiplicities of the `k`th exterior power of integer weights `w` are never
the row `d, 11 d, 11 d, d` at four consecutive integers with none elsewhere, for any `d`. -/
theorem fourfold_exterior_obstruction (hk : 1 < k) (hkm : k + 1 < m) :
    ¬ hasEulerianExteriorWeights w k 4 d s := by
  intro h
  rcases le_or_gt (2 * k) m with hkm' | hkm'
  · exact fourfold_exterior_obstruction_of_two_mul_le hk hkm' h
  · exact fourfold_exterior_obstruction_of_two_mul_le (k := m - k) (by omega) (by omega)
      (h.compl (by omega))

end TauCeti
