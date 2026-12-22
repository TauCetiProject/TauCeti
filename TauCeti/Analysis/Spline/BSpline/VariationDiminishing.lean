/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Order.Interval.Set.Union
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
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

In its strong form, an alternation `(-1)ʳ s(τ r) > 0` of the spline at the sites is carried by
coefficients: there are indices `ι 0 < ⋯ < ι (q - 1)` with `(-1)ʳ c_{ι r} > 0` and
`N_{ι r, k}(τ r) > 0`. Applied to `s - d` at two sites, with the partition of unity, this shows
that nondecreasing coefficients give a spline that is nondecreasing on `[t k, t n)`.

The proofs insert knots (`TauCeti.insertKnot`). Each insertion writes `s` in the B-splines of the
refined knots with coefficients that are convex combinations of neighbouring old ones
(`TauCeti.sum_mul_bSpline_eq_sum_insertKnot`), which do not have more sign changes
(`List.signVariations_convexCombination_le`); a refined coefficient of a given sign comes from an
old coefficient of that sign at the same index or the one before, whose B-spline is positive
wherever the refined one is (`TauCeti.bSpline_eq_boehm`). For each pair of sites `τ r < τ s` whose
later site `τ s` lies inside the knots, the proof inserts `τ s` as a knot `k + 1` times (sites
outside the knots give the value `0`). Afterwards `k + 1` knots lie in `(τ r, τ s]`, so no B-spline
of degree `k` is positive at two sites. Then every nonzero value of `s` at a site has the sign of a
coefficient whose B-spline is positive there, and these coefficients occur at increasing indices.

## Main results

* `TauCeti.signVariations_bSpline_sum_le`: the variation-diminishing property.
* `TauCeti.signVariations_bSpline_sum_le_sub_one`: the values of a spline with `n` coefficients
  change sign at most `n - 1` times.
* `TauCeti.exists_strictMono_coeff_of_alternating`: the strong form, an alternation of the spline
  at increasing sites is carried by coefficients at increasing indices whose B-splines are
  positive at those sites.
* `TauCeti.monotoneOn_bSpline_sum`: nondecreasing coefficients give a nondecreasing spline on
  `[t k, t n)`.
* `TauCeti.sum_mul_bSpline_nonneg`: nonnegative coefficients give a nonnegative spline.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 10.1 and Corollary 10.2, p. 164.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.76, p. 178, Theorem 4.77, p. 179, and Exercises 4.74–4.75, pp. 177–178.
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

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then no B-spline of degree `k` is positive at two sites. Hence every nonzero value
of a spline at a site is carried by a coefficient of its sign whose B-spline is positive at the
site, and these coefficients occur at increasing indices. -/
private theorem exists_strictMonoOn_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → Inside t (τ s) → KnotsIn t (τ r) (τ s) k) (n : ℕ) (c : ℕ → ℝ) :
    ∃ ι : Fin q → ℕ,
      (∀ r, ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0 → ι r < n ∧
        0 < bSpline t k (ι r) (τ r) ∧
        SignType.sign (c (ι r)) = SignType.sign (∑ j ∈ range n, c j * bSpline t k j (τ r))) ∧
      StrictMonoOn ι {r | ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0} := by
  set v : Fin q → ℝ := fun r ↦ ∑ j ∈ range n, c j * bSpline t k j (τ r)
  -- A nonzero value comes from a coefficient of its sign whose B-spline is positive at the site.
  have hex : ∀ r, ∃ j, v r ≠ 0 → j < n ∧ 0 < bSpline t k j (τ r) ∧
      SignType.sign (c j) = SignType.sign (v r) := by
    intro r
    by_cases hr : v r = 0
    · exact ⟨0, fun h ↦ (h hr).elim⟩
    obtain ⟨j, hj, hb, hs⟩ :=
      exists_pos_sign_eq_of_sum_mul_ne_zero (fun j _ ↦ bSpline_nonneg ht k j (τ r)) hr
    exact ⟨j, fun _ ↦ ⟨mem_range.1 hj, hb, hs⟩⟩
  choose ι hι using hex
  refine ⟨ι, hι, ?_⟩
  -- A positive B-spline at a site has the site in its support.
  have hsupp : ∀ r, v r ≠ 0 → τ r ∈ Ico (t (ι r)) (t (ι r + k + 1)) := fun r hr ↦ by
    by_contra h
    exact (hι r hr).2.1.ne' (bSpline_eq_zero_of_notMem ht k (ι r) h)
  intro r hr s hs hrs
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

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then the variation-diminishing property holds. -/
private theorem varDim_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → Inside t (τ s) → KnotsIn t (τ r) (τ s) k) : VarDim t k τ := by
  intro n c
  obtain ⟨ι, hι, hmono⟩ := exists_strictMonoOn_of_knotsIn ht hk n c
  exact List.signVariations_ofFn_le_of_strictMonoOn (ι := ι)
    (fun r hr ↦ ⟨by simpa using (hι r hr).1, by simp [(hι r hr).2.2]⟩) hmono

/-- The strong form of the variation-diminishing property for the knots `t`, the degree `k` and
the sites `τ`, for every number of coefficients: an alternation of a spline at the sites is
carried by coefficients at increasing indices with the same signs, whose B-splines are positive at
the sites. -/
private def AltCoeffs (t : ℕ → ℝ) (k : ℕ) (τ : Fin q → ℝ) : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * ∑ j ∈ range n, c j * bSpline t k j (τ r)) →
    ∃ ι : Fin q → ℕ, StrictMono ι ∧
      ∀ r, ι r < n ∧ 0 < (-1) ^ (r : ℕ) * c (ι r) ∧ 0 < bSpline t k (ι r) (τ r)

/-- If between any two sites `τ r < τ s`, the second of which lies inside the knots, there are
`k + 1` knots, then the strong form of the variation-diminishing property holds. -/
private theorem altCoeffs_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → Inside t (τ s) → KnotsIn t (τ r) (τ s) k) : AltCoeffs t k τ := by
  intro n c halt
  obtain ⟨ι, hι, hmono⟩ := exists_strictMonoOn_of_knotsIn ht hk n c
  have hne : ∀ r, ∑ j ∈ range n, c j * bSpline t k j (τ r) ≠ 0 := fun r h ↦ by
    simpa [h] using halt r
  refine ⟨ι, fun r s hrs ↦ hmono (hne r) (hne s) hrs, fun r ↦ ?_⟩
  obtain ⟨hn, hb, hs⟩ := hι r (hne r)
  refine ⟨hn, ?_, hb⟩
  rw [← sign_eq_one_iff, sign_mul, hs, ← sign_mul, sign_eq_one_iff]
  exact halt r

/-- One step of the transfer of the strong form across knot insertion: a refined coefficient of
a given sign at index `j` is a convex combination of the coarse coefficients at `j` and `j - 1`,
one of which has that sign with a positive weight; by Boehm's formula the coarse B-spline of that
coefficient is positive wherever the refined B-spline `j` is. -/
private theorem exists_coeff_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {n j : ℕ} (hj : j < n + 1) {c : ℕ → ℝ} {e x : ℝ}
    (hc : 0 < e * (boehmWeight t k l u j * (if j < n then c j else 0) +
      (1 - boehmWeight t k l u j) * (if j = 0 then 0 else c (j - 1))))
    (hb : 0 < bSpline (insertKnot t l u) k j x) :
    ∃ i, (i = j ∨ i + 1 = j) ∧ i < n ∧ 0 < e * c i ∧ 0 < bSpline t k i x := by
  obtain ⟨hω, hN⟩ := bSpline_eq_boehm ht k l hu
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  set ω := boehmWeight t k l u
  have hsplit : e * (ω j * (if j < n then c j else 0) +
      (1 - ω j) * (if j = 0 then 0 else c (j - 1))) =
      ω j * (e * if j < n then c j else 0) +
        (1 - ω j) * (e * if j = 0 then 0 else c (j - 1)) := by ring
  rw [hsplit] at hc
  by_cases h₁ : 0 < ω j * (e * if j < n then c j else 0)
  · -- The coarse coefficient `j` has the sign, with the weight `ω j > 0`.
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₁ with ⟨hωj, hcj⟩ | ⟨hωj, -⟩
    · split_ifs at hcj with hjn
      · refine ⟨j, .inl rfl, hjn, hcj, ?_⟩
        rw [hN j x]
        have := mul_nonneg (sub_nonneg.2 (hω (j + 1)).2) (bSpline_nonneg ht' k (j + 1) x)
        nlinarith
      · simp at hcj
    · exact absurd (hω j).1 hωj.not_ge
  · -- Otherwise the coarse coefficient `j - 1` has the sign, with the weight `1 - ω j > 0`.
    have h₂ : 0 < (1 - ω j) * (e * if j = 0 then 0 else c (j - 1)) := by linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₂ with ⟨hωj, hcj⟩ | ⟨hωj, -⟩
    · split_ifs at hcj with hj0
      · simp at hcj
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero hj0)
        refine ⟨i, .inr rfl, by omega, by simpa using hcj, ?_⟩
        rw [hN i x]
        have := mul_nonneg (hω i).1 (bSpline_nonneg ht' k i x)
        nlinarith
    · linarith [(hω j).2]

/-- Knot insertion: the strong form of the variation-diminishing property on the refined knots
gives it on the coarse knots. Each index of the refined knots is replaced by itself or its
predecessor; two consecutive sites cannot receive the same index, since their coefficients have
opposite signs. -/
private theorem altCoeffs_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : AltCoeffs (insertKnot t l u) k τ) :
    AltCoeffs t k τ := by
  intro n c halt
  simp only [sum_mul_bSpline_eq_sum_insertKnot ht k l hu n c] at halt
  obtain ⟨ι', hι', hι'pos⟩ := h (n + 1) _ halt
  have hex (r : Fin q) : ∃ i, (i = ι' r ∨ i + 1 = ι' r) ∧ i < n ∧
      0 < (-1) ^ (r : ℕ) * c i ∧ 0 < bSpline t k i (τ r) :=
    exists_coeff_of_insertKnot ht hu (hι'pos r).1 (hι'pos r).2.1 (hι'pos r).2.2
  choose ι hι using hex
  refine ⟨ι, fun r s hrs ↦ ?_, fun r ↦ (hι r).2⟩
  have hr := (hι r).1
  have hs := (hι s).1
  have hrs' := hι' hrs
  rcases (show (s : ℕ) = r + 1 ∨ (r : ℕ) + 1 < s by omega) with hsr | hsr
  · -- Consecutive sites: the same index would carry coefficients of opposite signs.
    refine lt_of_le_of_ne (by omega) fun hrs'' ↦ ?_
    have h₁ := (hι r).2.2.1
    have h₂ := (hι s).2.2.1
    rw [hsr, pow_succ, ← hrs''] at h₂
    linarith
  · -- Sites further apart: an intermediate site leaves room between the indices.
    have hm := hι' (show r < ⟨r + 1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
    have hm' := hι' (show (⟨r + 1, by omega⟩ : Fin q) < s from Fin.mk_lt_mk.2 hsr)
    omega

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

/-- `t'` is obtained from the nondecreasing `t` by inserting knots, as far as the proofs of the
variation-diminishing properties need: every property of knot sequences that passes from the
insertion of one knot back to the original sequence passes from `t'` to `t`, knots in an
interval are kept, and the points inside the knots are the same. -/
private structure Refines (t t' : ℕ → ℝ) : Prop where
  monotone : Monotone t'
  transfer {P : (ℕ → ℝ) → Prop}
    (hP : ∀ s l u, Monotone s → u ∈ Set.Ico (s l) (s (l + 1)) → P (insertKnot s l u) → P s) :
    P t' → P t
  knotsIn {a b : ℝ} {j : ℕ} : KnotsIn t a b j → KnotsIn t' a b j
  inside {x : ℝ} : Inside t' x ↔ Inside t x

/-- A knot sequence refines itself. -/
private theorem Refines.refl (ht : Monotone t) : Refines t t :=
  ⟨ht, fun _ ↦ id, id, Iff.rfl⟩

/-- Refinement is transitive. -/
private theorem Refines.trans {t' t'' : ℕ → ℝ} (h : Refines t t') (h' : Refines t' t'') :
    Refines t t'' :=
  ⟨h'.monotone, fun hP ↦ h.transfer hP ∘ h'.transfer hP, h'.knotsIn ∘ h.knotsIn,
    h'.inside.trans h.inside⟩

/-- A knot can be inserted at every point inside the knots. -/
private theorem exists_refines_insertKnot (ht : Monotone t) {u : ℝ} (hu : Inside t u) :
    ∃ l, u ∈ Ico (t l) (t (l + 1)) ∧ Refines t (insertKnot t l u) := by
  obtain ⟨h0, m, hm⟩ := hu
  obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 (Ico_subset_biUnion_Ico m t ⟨h0, hm⟩)
  have hl' := Ico_subset_Icc_self hl
  exact ⟨_, hl, monotone_insertKnot ht hl', fun hP ↦ hP t l u ht hl, knotsIn_insertKnot ht hl',
    inside_insertKnot_iff ht hl'⟩

/-- Inserting a point `b` inside the knots `j + 1` times gives `j + 1` knots in `(a, b]`. -/
private theorem exists_refines_knotsIn (ht : Monotone t) {a b : ℝ} (hab : a < b)
    (hb : Inside t b) (j : ℕ) : ∃ t', Refines t t' ∧ KnotsIn t' a b j := by
  induction j with
  | zero =>
    obtain ⟨l, -, hr⟩ := exists_refines_insertKnot ht hb
    exact ⟨_, hr, l + 1, by simpa using hab, by simp⟩
  | succ j ih =>
    obtain ⟨t', h', hj⟩ := ih
    obtain ⟨l, hl, hr⟩ := exists_refines_insertKnot h'.monotone (h'.inside.2 hb)
    exact ⟨_, h'.trans hr,
      knotsIn_insertKnot_add_one h'.monotone (Ico_subset_Icc_self hl) ⟨hab, le_rfl⟩ hj⟩

/-- Inserting knots puts `k + 1` knots between any two sites of which the second lies inside the
knots. -/
private theorem exists_refines_forall_knotsIn (ht : Monotone t) (hτ : StrictMono τ) :
    ∃ t', Refines t t' ∧ ∀ r s, r < s → Inside t (τ s) → KnotsIn t' (τ r) (τ s) k := by
  classical
  suffices ∀ S : Finset (Fin q × Fin q), ∃ t', Refines t t' ∧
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
        exists_refines_knotsIn h'.monotone (hτ hp.1) (h'.inside.2 hp.2) k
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
  obtain ⟨t', h', hk⟩ := exists_refines_forall_knotsIn ht hτ
  have hvar := h'.transfer (P := fun s ↦ VarDim s k τ)
    (fun _ _ _ hs hu ↦ varDim_of_insertKnot hs hu)
    (varDim_of_knotsIn h'.monotone fun r s hrs hs ↦ hk r s hrs (h'.inside.1 hs))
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

/-- **Strong variation diminution** (Schoenberg; Karlin). If a spline `∑_{i<n} c_i N_{i,k}` on
nondecreasing knots alternates in sign at strictly increasing sites `τ 0 < ⋯ < τ (q - 1)`, starting
positive, then increasing indices `ι 0 < ⋯ < ι (q - 1)` carry coefficients with the same
alternating signs, and the B-spline `ι r` is positive at `τ r`. An alternation starting negative is
the case of `-c`. -/
theorem exists_strictMono_coeff_of_alternating (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ)
    (halt : ∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * ∑ i : Fin n, c i * bSpline t k i (τ r)) :
    ∃ ι : Fin q → Fin n, StrictMono ι ∧
      ∀ r : Fin q, 0 < (-1) ^ (r : ℕ) * c (ι r) ∧ 0 < bSpline t k (ι r) (τ r) := by
  obtain ⟨t', h', hk⟩ := exists_refines_forall_knotsIn ht hτ
  have halt' := h'.transfer (P := fun s ↦ AltCoeffs s k τ)
    (fun _ _ _ hs hu ↦ altCoeffs_of_insertKnot hs hu)
    (altCoeffs_of_knotsIn h'.monotone fun r s hrs hs ↦ hk r s hrs (h'.inside.1 hs))
  let c' : ℕ → ℝ := fun j ↦ if h : j < n then c ⟨j, h⟩ else 0
  obtain ⟨ι, hι, hι'⟩ := halt' n c' fun r ↦ by
    convert halt r using 2
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ c' j * bSpline t k j (τ r))]
    simp [c']
  refine ⟨fun r ↦ ⟨ι r, (hι' r).1⟩, fun r s hrs ↦ hι hrs, fun r ↦ ?_⟩
  obtain ⟨hn, hc, hb⟩ := hι' r
  simp only [c', hn, dite_true] at hc
  exact ⟨hc, hb⟩

/-- **Shape preservation.** Nondecreasing coefficients `c 0 ≤ ⋯ ≤ c (n - 1)` give a spline
`∑_{i<n} c_i N_{i,k}` that is nondecreasing on `[t k, t n)`. -/
theorem monotoneOn_bSpline_sum (ht : Monotone t) (k n : ℕ) {c : ℕ → ℝ}
    (hc : MonotoneOn c (Set.Iio n)) :
    MonotoneOn (fun x ↦ ∑ i ∈ range n, c i * bSpline t k i x) (Ico (t k) (t n)) := by
  set s := fun x ↦ ∑ i ∈ range n, c i * bSpline t k i x
  intro x hx y hy hxy
  by_contra hlt
  replace hlt : s y < s x := not_le.1 hlt
  replace hxy : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
  -- By the partition of unity, `s - d` is a spline with coefficients `c i - d`, and it changes
  -- sign from `x` to `y` for a value `d` strictly between `s y` and `s x`.
  set d := (s x + s y) / 2
  have hsub (z : ℝ) (hz : z ∈ Ico (t k) (t n)) :
      ∑ i : Fin n, (c i - d) * bSpline t k i z = s z - d := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (c i - d) * bSpline t k i z)]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_bSpline_eq_one ht hz, mul_one, s]
  obtain ⟨ι, hι, hι'⟩ := exists_strictMono_coeff_of_alternating ht k n (fun i ↦ c i - d)
    (τ := ![x, y]) (Fin.strictMono_iff_lt_succ.2 fun i ↦ by
      rw [Subsingleton.elim i 0]
      simpa using hxy)
    (Fin.forall_fin_two.2
      ⟨by norm_num [hsub x hx, d]; linarith, by norm_num [hsub y hy, d]; linarith⟩)
  have h₀ := (hι' 0).1
  have h₁ := (hι' 1).1
  norm_num at h₀ h₁
  have := hc (mem_Iio.2 (ι 0).isLt) (mem_Iio.2 (ι 1).isLt) (hι (show (0 : Fin 2) < 1 by decide)).le
  linarith

/-- Nonnegative coefficients give a nonnegative spline. -/
theorem sum_mul_bSpline_nonneg (ht : Monotone t) (k : ℕ) {s : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (x : ℝ) : 0 ≤ ∑ i ∈ s, c i * bSpline t k i x :=
  sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) (bSpline_nonneg ht k i x)

end TauCeti
