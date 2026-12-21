/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import TauCeti.Analysis.Spline.BSpline.Basic
import TauCeti.Analysis.Spline.BSpline.KnotInsertion
import TauCeti.Data.List.SignVariations.ConvexCombination
import TauCeti.Data.List.SignVariations.Filling

/-!
# The variation-diminishing property of B-spline expansions

For a nondecreasing knot sequence `t`, coefficients `c₀, …, c_{n-1}` and strictly increasing sites
`τ 0 < ⋯ < τ (q - 1)`, the values of the spline `s = ∑_{i<n} cᵢ N_{i,k}` at the sites change sign
no more often than the coefficients:
`S⁻(s(τ 0), …, s(τ (q - 1))) ≤ S⁻(c₀, …, c_{n-1})`,
where `S⁻` is the number of sign changes after deleting the zero entries (`List.signVariations`).
In particular `s` changes sign at most `n - 1` times on any increasing sites.

The proof inserts knots (`TauCeti.insertKnot`). Each insertion writes `s` in the B-splines of the
refined knots with coefficients that are convex combinations of neighbouring old ones
(`TauCeti.sum_mul_bSpline_eq_sum_insertKnot`), which do not have more sign changes
(`List.signVariations_convexCombination_le`). For each pair of sites `τ r < τ s` whose later site
`τ s` lies inside the knots, the proof inserts `τ s` as a knot `k + 1` times (sites outside the
knots give the value `0`). Afterwards `k + 1` knots lie in `(τ r, τ s]`, so no B-spline of degree
`k` is positive at two sites. Then every nonzero value of `s` at a site has the sign of a
coefficient whose B-spline is positive there, and these coefficients occur at increasing indices.

## Main results

* `TauCeti.signVariations_bSpline_sum_le`: the variation-diminishing property.
* `TauCeti.signVariations_bSpline_sum_le_sub_one`: the values of a spline with `n` coefficients
  change sign at most `n - 1` times.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 10.1 and Corollary 10.2, p. 164.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.76, p. 178.
-/

public section

open Finset Set

namespace TauCeti

variable {t : ℕ → ℝ} {k q : ℕ} {τ : Fin q → ℝ}

/-- `t` has the `j + 1` consecutive knots `t m ≤ ⋯ ≤ t (m + j)` in `(a, b]`. -/
private def KnotsIn (t : ℕ → ℝ) (a b : ℝ) (j : ℕ) : Prop :=
  ∃ m, a < t m ∧ t (m + j) ≤ b

/-- `x` lies in `[t 0, t m)` for some `m`, so that a knot can be inserted at `x`. -/
private def Inside (t : ℕ → ℝ) (x : ℝ) : Prop :=
  t 0 ≤ x ∧ ∃ m, x < t m

/-- The variation-diminishing property for the knots `t`, the degree `k` and the sites `τ`, for
every number of coefficients. -/
private def VarDim (t : ℕ → ℝ) (k : ℕ) (τ : Fin q → ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (List.ofFn fun r : Fin q ↦ ∑ j ∈ range n, c j * bSpline t k j (τ r)).signVariations ≤
      (List.ofFn fun j : Fin n ↦ c j).signVariations

/-- Knot insertion: the variation-diminishing property on the refined knots gives it on the
coarse knots, since the refined coefficients have no more sign variations. -/
private theorem varDim_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : VarDim (insertKnot t l u) k τ) : VarDim t k τ := by
  intro n c
  simp only [sum_mul_bSpline_eq_sum_insertKnot ht k l hu n c]
  exact (h (n + 1) _).trans (List.signVariations_convexCombination_le n c _
    fun j _ ↦ boehmWeight_mem_Icc ht k l (Ico_subset_Icc_self hu) j)

/-- A nonzero sum `∑ j ∈ s, c j * w j` with nonnegative weights `w` has a term with positive
weight whose coefficient has the sign of the sum. -/
private theorem exists_pos_sign_eq_of_sum_mul_ne_zero {ι : Type*} {s : Finset ι} {c w : ι → ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (h : ∑ j ∈ s, c j * w j ≠ 0) :
    ∃ j ∈ s, 0 < w j ∧ SignType.sign (c j) = SignType.sign (∑ j ∈ s, c j * w j) := by
  wlog hpos : 0 < ∑ j ∈ s, c j * w j generalizing c
  · have hneg : 0 < ∑ j ∈ s, -c j * w j := by
      simpa [neg_mul, sum_neg_distrib] using h.lt_or_gt.resolve_right hpos
    obtain ⟨j, hj, hb, hs⟩ := this (by rw [← neg_ne_zero]; simpa using h) hneg
    refine ⟨j, hj, hb, neg_injective ?_⟩
    simpa only [neg_mul, sum_neg_distrib, Left.sign_neg] using hs
  obtain ⟨j, hj, hlt⟩ := exists_lt_of_sum_lt (f := 0) (g := fun j ↦ c j * w j) (by simpa using hpos)
  obtain ⟨hc, hb⟩ := (pos_and_pos_or_neg_and_neg_of_mul_pos hlt).resolve_right
    fun h' ↦ h'.2.not_ge (hw j hj)
  exact ⟨j, hj, hb, by rw [sign_pos hc, sign_pos hpos]⟩

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then no B-spline of degree `k` is positive at two sites, and the
variation-diminishing property holds: the values at the sites are carried by coefficients at
increasing indices. -/
private theorem varDim_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → Inside t (τ s) → KnotsIn t (τ r) (τ s) k) : VarDim t k τ := by
  intro n c
  set v : Fin q → ℝ := fun r ↦ ∑ j ∈ range n, c j * bSpline t k j (τ r)
  -- A nonzero value comes from a coefficient of its sign whose B-spline is positive at the site.
  have hex : ∀ r, v r ≠ 0 → ∃ j < n, 0 < bSpline t k j (τ r) ∧
      SignType.sign (c j) = SignType.sign (v r) := by
    intro r hr
    obtain ⟨j, hj, hb, hs⟩ :=
      exists_pos_sign_eq_of_sum_mul_ne_zero (fun j _ ↦ bSpline_nonneg ht k j (τ r)) hr
    exact ⟨j, mem_range.1 hj, hb, hs⟩
  classical
  let ι : Fin q → ℕ := fun r ↦ if hr : v r ≠ 0 then (hex r hr).choose else 0
  have hι : ∀ r (hr : v r ≠ 0), ι r = (hex r hr).choose := fun r hr ↦ by simp [ι, hr]
  -- A positive B-spline at a site has the site in its support.
  have hsupp : ∀ r (hr : v r ≠ 0), τ r ∈ Ico (t (ι r)) (t (ι r + k + 1)) := fun r hr ↦ by
    by_contra h
    exact ((hex r hr).choose_spec.2.1.ne' (hι r hr ▸ bSpline_eq_zero_of_notMem ht k (ι r) h))
  refine List.signVariations_ofFn_le_of_strictMonoOn (ι := ι) (fun r hr ↦ ?_) ?_
  · obtain ⟨hj, -, hs⟩ := (hex r hr).choose_spec
    exact ⟨by simpa [hι r hr] using hj, by simp [hι r hr, hs]⟩
  · intro r hr s hs hrs
    by_contra hle
    replace hle : ι s ≤ ι r := not_lt.1 hle
    have hr' := hsupp r hr
    have hs' := hsupp s hs
    -- Both sites lie in the support of the B-spline `ι s`, between `k + 1` knots: impossible.
    obtain ⟨m, hm, hmk⟩ := hk r s hrs ⟨(ht (Nat.zero_le _)).trans hs'.1, _, hs'.2⟩
    have hrm : ι s < m := by
      by_contra h
      exact (hm.trans_le (ht (not_lt.1 h))).not_ge ((ht hle).trans hr'.1)
    exact (hs'.2.trans_le' (hmk.trans' (ht (by omega)))).not_ge le_rfl

/-- Inserting a knot keeps `j + 1` knots in `(a, b]`. -/
private theorem knotsIn_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Icc (t l) (t (l + 1))) {a b : ℝ} {j : ℕ} (h : KnotsIn t a b j) :
    KnotsIn (insertKnot t l u) a b j := by
  obtain ⟨m, hm, hmj⟩ := h
  rcases le_or_gt m l with hml | hml
  · exact ⟨m, by rwa [insertKnot_of_le t u hml], (insertKnot_le ht hu.2 _).trans hmj⟩
  · refine ⟨m + 1, by rwa [insertKnot_add_one_of_lt t u hml], ?_⟩
    rwa [show m + 1 + j = m + j + 1 by omega, insertKnot_add_one_of_lt t u (by omega)]

/-- Inserting a knot `u ∈ (a, b]` turns `j + 1` knots in `(a, b]` into `j + 2`. -/
private theorem knotsIn_insertKnot_add_one (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Icc (t l) (t (l + 1))) {a b : ℝ} (hab : u ∈ Ioc a b) {j : ℕ}
    (h : KnotsIn t a b j) : KnotsIn (insertKnot t l u) a b (j + 1) := by
  obtain ⟨m, hm, hmj⟩ := h
  rcases lt_or_ge l m with hlm | hlm
  · refine ⟨l + 1, by simpa using hab.1, ?_⟩
    rw [show l + 1 + (j + 1) = l + 1 + j + 1 by omega, insertKnot_add_one_of_lt t u (by omega)]
    exact (ht (by omega)).trans hmj
  · refine ⟨m, by rwa [insertKnot_of_le t u hlm], ?_⟩
    rcases lt_trichotomy (m + j) l with h | h | h
    · rw [insertKnot_of_le t u (by omega)]
      exact (ht (by omega)).trans (hu.1.trans hab.2)
    · rw [show m + (j + 1) = l + 1 by omega, insertKnot_self_add_one]
      exact hab.2
    · rw [show m + (j + 1) = m + j + 1 by omega, insertKnot_add_one_of_lt t u h]
      exact hmj

/-- A point lies inside the knots after inserting a knot exactly when it did before. -/
private theorem inside_insertKnot_iff (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Icc (t l) (t (l + 1))) {x : ℝ} : Inside (insertKnot t l u) x ↔ Inside t x := by
  simp only [Inside, insertKnot_of_le t u (Nat.zero_le l)]
  exact and_congr_right fun _ ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.trans_le (insertKnot_le ht hu.2 m)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m + 1, hm.trans_le (le_insertKnot_add_one ht hu.1 m)⟩⟩

/-- `t'` is obtained from the nondecreasing `t` by inserting knots, as far as the proof of the
variation-diminishing property needs: the property passes from `t'` to `t`, knots in an interval
are kept, and the points inside the knots are the same. -/
private structure Refines (t t' : ℕ → ℝ) (k : ℕ) (τ : Fin q → ℝ) : Prop where
  monotone : Monotone t'
  varDim : VarDim t' k τ → VarDim t k τ
  knotsIn {a b : ℝ} {j : ℕ} : KnotsIn t a b j → KnotsIn t' a b j
  inside {x : ℝ} : Inside t' x ↔ Inside t x

/-- A knot sequence refines itself. -/
private theorem Refines.refl (ht : Monotone t) : Refines t t k τ :=
  ⟨ht, id, id, Iff.rfl⟩

/-- Refinement is transitive. -/
private theorem Refines.trans {t' t'' : ℕ → ℝ} (h : Refines t t' k τ) (h' : Refines t' t'' k τ) :
    Refines t t'' k τ :=
  ⟨h'.monotone, h.varDim ∘ h'.varDim, h'.knotsIn ∘ h.knotsIn, h'.inside.trans h.inside⟩

/-- A knot can be inserted at every point inside the knots. -/
private theorem exists_refines_insertKnot (ht : Monotone t) {u : ℝ} (hu : Inside t u) :
    ∃ l, u ∈ Ico (t l) (t (l + 1)) ∧ Refines t (insertKnot t l u) k τ := by
  classical
  obtain ⟨h0, hm⟩ := hu
  have hpos : Nat.find hm ≠ 0 := fun h ↦ (h ▸ Nat.find_spec hm).not_ge h0
  have hl : u ∈ Ico (t (Nat.find hm - 1)) (t (Nat.find hm - 1 + 1)) := by
    refine ⟨not_lt.1 (Nat.find_min hm (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]
    exact Nat.find_spec hm
  have hl' := Ico_subset_Icc_self hl
  exact ⟨_, hl, monotone_insertKnot ht hl', varDim_of_insertKnot ht hl, knotsIn_insertKnot ht hl',
    inside_insertKnot_iff ht hl'⟩

/-- Inserting a point `b` inside the knots `j + 1` times gives `j + 1` knots in `(a, b]`. -/
private theorem exists_refines_knotsIn (ht : Monotone t) {a b : ℝ} (hab : a < b)
    (hb : Inside t b) (j : ℕ) : ∃ t', Refines t t' k τ ∧ KnotsIn t' a b j := by
  induction j with
  | zero =>
    obtain ⟨l, -, hr⟩ := exists_refines_insertKnot (k := k) (τ := τ) ht hb
    exact ⟨_, hr, l + 1, by simpa using hab, by simp⟩
  | succ j ih =>
    obtain ⟨t', h', hj⟩ := ih
    obtain ⟨l, hl, hr⟩ := exists_refines_insertKnot (k := k) (τ := τ) h'.monotone (h'.inside.2 hb)
    exact ⟨_, h'.trans hr,
      knotsIn_insertKnot_add_one h'.monotone (Ico_subset_Icc_self hl) ⟨hab, le_rfl⟩ hj⟩

/-- Inserting knots puts `k + 1` knots between any two sites of which the second lies inside the
knots. -/
private theorem exists_refines_forall_knotsIn (ht : Monotone t) (hτ : StrictMono τ) :
    ∃ t', Refines t t' k τ ∧ ∀ r s, r < s → Inside t (τ s) → KnotsIn t' (τ r) (τ s) k := by
  classical
  suffices ∀ S : Finset (Fin q × Fin q), ∃ t', Refines t t' k τ ∧
      ∀ p ∈ S, p.1 < p.2 → Inside t (τ p.2) → KnotsIn t' (τ p.1) (τ p.2) k by
    obtain ⟨t', h', hk⟩ := this univ
    exact ⟨t', h', fun r s ↦ hk (r, s) (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨t, .refl ht, by simp⟩
  | insert p S _ ih =>
    obtain ⟨t', h', hS⟩ := ih
    by_cases hp : p.1 < p.2 ∧ Inside t (τ p.2)
    · obtain ⟨t'', h'', hp'⟩ :=
        exists_refines_knotsIn (k := k) (τ := τ) h'.monotone (hτ hp.1) (h'.inside.2 hp.2) k
      refine ⟨t'', h'.trans h'', fun p' hp'' ↦ ?_⟩
      rcases mem_insert.1 hp'' with rfl | hp''
      · exact fun _ _ ↦ hp'
      · exact fun h₁ h₂ ↦ h''.knotsIn (hS p' hp'' h₁ h₂)
    · refine ⟨t', h', fun p' hp'' ↦ ?_⟩
      rcases mem_insert.1 hp'' with rfl | hp''
      · exact fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hp
      · exact hS p' hp''

/-- **Variation diminution** (Schoenberg). For a nondecreasing knot sequence and strictly
increasing sites `τ 0 < ⋯ < τ (q - 1)`, the values of the spline `∑_{i<n} c_i N_{i,k}` at the
sites change sign no more often than the coefficients `c`. -/
theorem signVariations_bSpline_sum_le (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ) :
    (List.ofFn fun r : Fin q ↦ ∑ i : Fin n, c i * bSpline t k i (τ r)).signVariations ≤
      (List.ofFn c).signVariations := by
  obtain ⟨t', h', hk⟩ := exists_refines_forall_knotsIn (k := k) ht hτ
  have hvar := h'.varDim (varDim_of_knotsIn h'.monotone fun r s hrs hs ↦
    hk r s hrs (h'.inside.1 hs))
  let c' : ℕ → ℝ := fun j ↦ if h : j < n then c ⟨j, h⟩ else 0
  convert hvar n c' using 3
  · funext r
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c' j * bSpline t k j (τ r))]
    simp [c']
  · simp [c']

/-- **Zeros of a spline.** The values of a spline `∑_{i<n} c_i N_{i,k}` at strictly increasing
sites change sign at most `n - 1` times. -/
theorem signVariations_bSpline_sum_le_sub_one (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ) :
    (List.ofFn fun r : Fin q ↦ ∑ i : Fin n, c i * bSpline t k i (τ r)).signVariations ≤
      n - 1 :=
  (signVariations_bSpline_sum_le ht k n c hτ).trans
    (by simpa using (List.ofFn c).signVariations_le_length_sub_one)

end TauCeti
