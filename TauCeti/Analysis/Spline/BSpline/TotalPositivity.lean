/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Spline.BSpline.KnotInsertion
import TauCeti.Analysis.Spline.BSpline.VariationDiminishing
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Total positivity of the B-spline collocation matrix

For a nondecreasing knot sequence `t`, nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing
B-spline indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is
nonnegative (Karlin). Equivalently, every collocation matrix `(N_{ν j, k}(τ r))_{r, j}` with
nondecreasing sites and indices is totally nonnegative in the sense of `Matrix.IsTotallyNonneg`.
If the sites and the indices are strictly increasing, the minor is positive exactly when all its
diagonal entries `N_{ν r, k}(τ r)` are.

Two equal sites or indices give two equal rows or columns. For strictly increasing sites and
indices the proof is by knot insertion (`TauCeti.insertKnot_induction`). Inserting a knot
writes every B-spline as a combination with nonnegative weights of two consecutive B-splines of the
refined knots (`TauCeti.bSpline_eq_boehm`). Expanding the minor column by column writes it as a
combination with nonnegative weights of minors of the refined collocation matrix whose column
indices are nondecreasing; those with a repeated index vanish. Once `k + 1` knots separate
consecutive sites, a B-spline positive at a site `τ r` is not positive at an earlier site, so the
nonzero entries of the minor move down weakly from left to right, and the minor is the product of
its diagonal entries (`Matrix.det_eq_prod_diag_of_forall_ne_zero_le`).

For positive minors, the same expansion has a positive term when the diagonal of the coarse minor
is positive: for each site one of the two refined B-splines is positive there with a positive
weight, and if both are, taking the left one for sites left of the inserted knot and the right one
otherwise makes the refined indices strictly increasing. Conversely, if a minor does not vanish, a
combination of its columns alternates in sign at the sites, and strong variation diminution
(`Monotone.exists_strictMono_coeff_of_alternating`) shows that the diagonal is positive.

## Main results

* `TauCeti.det_bSpline_collocation_nonneg`: the collocation minors are nonnegative.
* `TauCeti.isTotallyNonneg_bSpline_collocation`: the collocation matrix at nondecreasing sites with
  nondecreasing indices is totally nonnegative.
* `TauCeti.det_bSpline_collocation_pos_iff`: at strictly increasing sites and indices, a minor is
  positive exactly when its diagonal entries are.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  (11.3)–(11.4) and Theorem 11.1, pp. 165–166.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.65, p. 169.
-/

public section

open Finset Set

namespace TauCeti

variable {t : ℕ → ℝ} {k p : ℕ} {τ : Fin p → ℝ}

/-- All collocation minors of the B-splines of degree `k` on the knots `t` at the sites `τ`, with
strictly increasing indices, are nonnegative. -/
private def MinorsNonneg (t : ℕ → ℝ) (k : ℕ) (τ : Fin p → ℝ) : Prop :=
  ∀ ν : Fin p → ℕ, StrictMono ν → 0 ≤ (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det

/-- The weight of the refined B-spline `i + e` in the coarse B-spline `i`, when the knot `u` is
inserted after `t l`. -/
private noncomputable def splitWeight (t : ℕ → ℝ) (k l : ℕ) (u : ℝ) (i : ℕ) (e : Fin 2) : ℝ :=
  if e = 0 then boehmWeight t k l u i else 1 - boehmWeight t k l u (i + 1)

/-- The weights of the refined B-splines are nonnegative. -/
private theorem splitWeight_nonneg (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (i : ℕ) (e : Fin 2) : 0 ≤ splitWeight t k l u i e := by
  have hω := boehmWeight_mem_Icc ht k l (Ico_subset_Icc_self hu)
  rw [splitWeight]
  split_ifs
  · exact (hω i).1
  · exact sub_nonneg.2 (hω (i + 1)).2

/-- Knot insertion in a collocation minor: each column is a combination of two consecutive refined
B-splines, so the minor is a combination of refined minors. -/
private theorem det_collocation_eq_sum_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (ν : Fin p → ℕ) :
    (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det =
      ∑ ε ∈ Fintype.piFinset fun _ : Fin p ↦ (univ : Finset (Fin 2)),
        (∏ j, splitWeight t k l u (ν j) (ε j)) *
          (Matrix.of fun r j : Fin p ↦ bSpline (insertKnot t l u) k (ν j + ε j) (τ r)).det := by
  have hcol : ∀ j x, bSpline t k (ν j) x =
      ∑ e : Fin 2, splitWeight t k l u (ν j) e * bSpline (insertKnot t l u) k (ν j + e) x := by
    intro j x
    simp [Fin.sum_univ_two, splitWeight, (bSpline_eq_boehm ht k l hu).2]
  rw [← Matrix.det_transpose, Matrix.transpose_of]
  simp only [hcol]
  rw [Matrix.det_of_sum_rows (fun _ ↦ univ)
    (fun j e r ↦ splitWeight t k l u (ν j) e * bSpline (insertKnot t l u) k (ν j + e) (τ r))]
  refine sum_congr rfl fun ε _ ↦ ?_
  have hscale := Matrix.det_mul_column (fun j ↦ splitWeight t k l u (ν j) (ε j))
    (Matrix.of fun j r : Fin p ↦ bSpline (insertKnot t l u) k (ν j + ε j) (τ r))
  simp only [Matrix.of_apply] at hscale
  rw [hscale, ← Matrix.det_transpose, Matrix.transpose_of]

/-- The refined indices `ν j + ε j` with `ε j ∈ {0, 1}` are nondecreasing if the indices `ν j` are
strictly increasing. -/
private theorem monotone_add_fin_two {ν : Fin p → ℕ} (hν : StrictMono ν) (ε : Fin p → Fin 2) :
    Monotone fun j ↦ ν j + (ε j : ℕ) := by
  refine monotone_iff_forall_lt.2 fun j j' hjj' ↦ ?_
  have := hν hjj'
  omega

/-- Knot insertion: nonnegative collocation minors on the refined knots give nonnegative minors on
the coarse knots. The minor is a combination with nonnegative weights of refined minors with
nondecreasing column indices, and those with a repeated index vanish. -/
private theorem minorsNonneg_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : MinorsNonneg (insertKnot t l u) k τ) :
    MinorsNonneg t k τ := by
  intro ν hν
  rw [det_collocation_eq_sum_insertKnot ht hu]
  refine sum_nonneg fun ε _ ↦
    mul_nonneg (prod_nonneg fun j _ ↦ splitWeight_nonneg ht hu (ν j) (ε j)) ?_
  by_cases hinj : Function.Injective fun j ↦ ν j + (ε j : ℕ)
  · exact h _ ((monotone_add_fin_two hν ε).strictMono_of_injective hinj)
  · rw [← Matrix.det_transpose, Matrix.transpose_of,
      Matrix.det_of_comp_eq_zero_of_not_injective
        (fun i r ↦ bSpline (insertKnot t l u) k i (τ r)) hinj]

/-- If `k + 1` knots lie between any two sites `τ r < τ s` of which the second lies inside the
knots, then the collocation minors are the products of their diagonal entries: a B-spline positive
at a site is not positive at an earlier site, so the nonzero entries of a minor move down weakly
from left to right. -/
private theorem det_collocation_eq_prod_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s)
    {ν : Fin p → ℕ} (hν : StrictMono ν) :
    (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det =
      ∏ r, bSpline t k (ν r) (τ r) := by
  -- A nonzero entry has its site in the support of its B-spline.
  have hsupp : ∀ r j, bSpline t k (ν j) (τ r) ≠ 0 → τ r ∈ Ico (t (ν j)) (t (ν j + k + 1)) :=
    fun r j h ↦ by_contra fun hx ↦ h (bSpline_eq_zero_of_notMem ht k (ν j) hx)
  rw [Matrix.det_eq_prod_diag_of_forall_ne_zero_le fun r r' j j' hjj' hr hr' ↦ ?_]
  · simp only [Matrix.of_apply]
  by_contra hlt
  replace hlt : r' < r := not_le.1 hlt
  have h₁ := hsupp r j hr
  have h₂ := hsupp r' j' hr'
  obtain ⟨m, hm, hmk⟩ := hk r' r hlt ((ht (Nat.zero_le _)).trans h₁.1) ⟨_, h₁.2⟩
  -- The `k + 1` knots `t m, …, t (m + k)` lie between `τ r'` and `τ r`, so `ν j' < m ≤ ν j`.
  have hj' : ν j' < m := by
    by_contra hle
    exact (hm.trans_le (ht (not_lt.1 hle))).not_ge h₂.1
  have hj : m ≤ ν j := by
    by_contra hle
    exact (h₁.2.trans_le (hmk.trans' (ht (by omega)))).not_ge le_rfl
  exact (hν hjj').not_ge (hj'.le.trans hj)

/-- **Total nonnegativity of B-spline collocation** (Karlin). For a nondecreasing knot sequence,
nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the
collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is nonnegative. -/
theorem det_bSpline_collocation_nonneg (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : Monotone τ) {ν : Fin p → ℕ} (hν : Monotone ν) :
    0 ≤ (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det := by
  by_cases hτinj : Function.Injective τ
  · by_cases hνinj : Function.Injective ν
    · exact insertKnot_induction (P := fun t ↦ MinorsNonneg t k τ) k
        (hτ.strictMono_of_injective hτinj)
        (fun _ _ _ ht hu ↦ minorsNonneg_of_insertKnot ht hu)
        (fun _ ht hk _ hν ↦ (det_collocation_eq_prod_of_knotsIn ht hk hν).symm ▸
          prod_nonneg fun _ _ ↦ bSpline_nonneg ht k _ _)
        ht ν (hν.strictMono_of_injective hνinj)
    · -- Two equal indices give two equal columns.
      rw [← Matrix.det_transpose, Matrix.transpose_of,
        Matrix.det_of_comp_eq_zero_of_not_injective (fun i r ↦ bSpline t k i (τ r)) hνinj]
  · -- Two equal sites give two equal rows.
    rw [Matrix.det_of_comp_eq_zero_of_not_injective (fun x j ↦ bSpline t k (ν j) x) hτinj]

/-- **Total nonnegativity of the collocation matrix.** For a nondecreasing knot sequence and
nondecreasing sites `τ` and B-spline indices `ν` on a partial order `ι`, the collocation matrix
`(N_{ν j, k}(τ r))_{r, j}` is totally nonnegative. With `ν = id` on `ℕ`, or `ν = Fin.val` on
`Fin N`, this is the full collocation matrix of the B-splines of degree `k`. -/
theorem isTotallyNonneg_bSpline_collocation {ι : Type*} [PartialOrder ι] (ht : Monotone t)
    (k : ℕ) {τ : ι → ℝ} (hτ : Monotone τ) {ν : ι → ℕ} (hν : Monotone ν) :
    (Matrix.of fun r j : ι ↦ bSpline t k (ν j) (τ r)).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  convert det_bSpline_collocation_nonneg ht k n (hτ.comp hrows.monotone)
    (hν.comp hcols.monotone) using 2
  ext r j
  simp

/-! ### Positive minors -/

/-- If a coarse B-spline `i` is positive at `x`, then one of its two refined B-splines
`i + e`, `e ∈ {0, 1}`, has positive weight and is positive at `x`. It can be chosen on the side of
`x`: if `e = 0` and the coarse B-spline `i` is changed by the insertion (`ω_i < 1`) then `x ≤ u`,
and if `e = 1` and `ω_{i+1} > 0` then `u ≤ x`. -/
private theorem exists_splitWeight_pos (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {i : ℕ} {x : ℝ} (hx : 0 < bSpline t k i x) :
    ∃ e : Fin 2, 0 < splitWeight t k l u i e ∧ 0 < bSpline (insertKnot t l u) k (i + e) x ∧
      (e = 0 → boehmWeight t k l u i < 1 → x ≤ u) ∧
      (e = 1 → 0 < boehmWeight t k l u (i + 1) → u ≤ x) := by
  obtain ⟨hω, hN⟩ := bSpline_eq_boehm ht k l hu
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  have hN₀ := bSpline_nonneg ht' k i x
  have hN₁ := bSpline_nonneg ht' k (i + 1) x
  have hω₁ := sub_nonneg.2 (hω (i + 1)).2
  rw [hN i x] at hx
  by_cases h₀ : 0 < boehmWeight t k l u i ∧ 0 < bSpline (insertKnot t l u) k i x
  · by_cases h₁ : 0 < 1 - boehmWeight t k l u (i + 1) ∧ 0 < bSpline (insertKnot t l u) k (i + 1) x
    · -- Both refined B-splines can be used: choose by the side of `x`.
      rcases le_total x u with hxu | hxu
      · exact ⟨0, by simpa [splitWeight] using h₀.1, by simpa using h₀.2, fun _ _ ↦ hxu, by simp⟩
      · exact ⟨1, by simpa [splitWeight] using h₁.1, by simpa using h₁.2, by simp, fun _ _ ↦ hxu⟩
    · refine ⟨0, by simpa [splitWeight] using h₀.1, by simpa using h₀.2, fun _ hlt ↦ ?_, by simp⟩
      -- The refined B-spline `i + 1` vanishes at `x`, so `x` is at most its first knot.
      rw [boehmWeight_lt_one_iff ht hu.2] at hlt
      have hlt' : boehmWeight t k l u (i + 1) < 1 := (boehmWeight_lt_one_iff ht hu.2).2 (by omega)
      have hxi := ((bSpline_pos_iff ht' k i).1 h₀.2).1
      have hle : x ≤ insertKnot t l u (i + 1) := by
        by_contra! hgt
        exact h₁ ⟨sub_pos.2 hlt', bSpline_pos ht' k (i + 1) ⟨hgt, hxi.trans_le (ht' (by omega))⟩⟩
      refine hle.trans ((ht' (?_ : i + 1 ≤ l + 1)).trans_eq (insertKnot_self_add_one t l u))
      by_contra! hli
      exact h₀.1.ne' (boehmWeight_of_lt t u (by omega))
  · have h₁ : 0 < (1 - boehmWeight t k l u (i + 1)) * bSpline (insertKnot t l u) k (i + 1) x := by
      refine hx.trans_eq (add_eq_right.2 ?_)
      rcases not_and_or.1 h₀ with h | h
      · rw [le_antisymm (not_lt.1 h) (hω i).1, zero_mul]
      · rw [le_antisymm (not_lt.1 h) hN₀, mul_zero]
    have hw := pos_of_mul_pos_left h₁ hN₁
    have hb := pos_of_mul_pos_right h₁ hω₁
    refine ⟨1, by simpa [splitWeight] using hw, by simpa using hb, by simp, fun _ hpos ↦ ?_⟩
    -- The refined B-spline `i` vanishes at `x`, so `x` is at least its last knot.
    have hli : l < i + 1 + k := (boehmWeight_lt_one_iff ht hu.2).1 (sub_pos.1 hw)
    have hpos' : 0 < boehmWeight t k l u i := (boehmWeight_pos_iff ht hu.2).2 <|
      ((boehmWeight_pos_iff ht hu.2).1 hpos).imp (by omega) ((ht (Nat.le_succ i)).trans_lt)
    have hge : insertKnot t l u (i + k + 1) ≤ x := by
      by_contra! hlt
      have hxi : x ≤ insertKnot t l u i := by
        by_contra! hgt
        exact h₀ ⟨hpos', bSpline_pos ht' k i ⟨hgt, hlt⟩⟩
      rcases ((bSpline_pos_iff ht' k (i + 1)).1 hb).2 with h | h
      · exact h.not_ge (hxi.trans (ht' (Nat.le_succ i)))
      · rw [Nat.add_right_comm] at h
        exact h.not_gt hlt
    exact ((insertKnot_self_add_one t l u).symm.trans_le (ht' (by omega))).trans hge

/-- Knot insertion: if the refined collocation minors with positive diagonal are positive, then so
are the coarse ones. The refined B-splines chosen by `exists_splitWeight_pos` have strictly
increasing indices, so they contribute a positive term to the expansion of the coarse minor. -/
private theorem det_collocation_pos_of_insertKnot (ht : Monotone t) (hτ : StrictMono τ) {l : ℕ}
    {u : ℝ} (hu : u ∈ Ico (t l) (t (l + 1)))
    (h : ∀ ν : Fin p → ℕ, StrictMono ν → (∀ r, 0 < bSpline (insertKnot t l u) k (ν r) (τ r)) →
      0 < (Matrix.of fun r j : Fin p ↦ bSpline (insertKnot t l u) k (ν j) (τ r)).det)
    {ν : Fin p → ℕ} (hν : StrictMono ν) (hdiag : ∀ r, 0 < bSpline t k (ν r) (τ r)) :
    0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det := by
  choose ε hw hb hε₀ hε₁ using fun r ↦ exists_splitWeight_pos ht hu (hdiag r)
  have hmono : StrictMono fun j ↦ ν j + (ε j : ℕ) := by
    intro j j' hjj'
    have hνj := hν hjj'
    by_contra hle
    dsimp only at hle
    -- Otherwise the refined index `ν j + 1 = ν j'` is chosen for both sites, and `u` separates
    -- them in the wrong order.
    have h₁ : ε j = 1 := by omega
    have h₀ : ε j' = 0 := by omega
    have hνeq : ν j + 1 = ν j' := by simp only [h₁, h₀] at hle; omega
    have hw₁ := hw j
    have hw₀ := hw j'
    simp only [splitWeight, h₁, h₀, one_ne_zero, ite_true, ite_false, hνeq] at hw₁ hw₀
    exact (hτ hjj').not_ge ((hε₀ j' h₀ (sub_pos.1 hw₁)).trans (hε₁ j h₁ (hνeq ▸ hw₀)))
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  rw [det_collocation_eq_sum_insertKnot ht hu]
  refine sum_pos' (fun η _ ↦ mul_nonneg
    (prod_nonneg fun j _ ↦ splitWeight_nonneg ht hu (ν j) (η j)) ?_)
    ⟨ε, by simp, mul_pos (prod_pos fun j _ ↦ hw j) (h _ hmono hb)⟩
  exact det_bSpline_collocation_nonneg ht' k p hτ.monotone (monotone_add_fin_two hν η)

/-- If a collocation minor at strictly increasing sites with strictly increasing indices does not
vanish, then its diagonal entries are positive. Some combination of its columns alternates in sign
at the sites, and strong variation diminution assigns to the sites increasing indices of B-splines
positive there. These are `p` of the `p` columns, in order. -/
private theorem bSpline_pos_of_det_collocation_ne_zero (ht : Monotone t) (hτ : StrictMono τ)
    {ν : Fin p → ℕ} (hν : StrictMono ν)
    (hdet : (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det ≠ 0) (r : Fin p) :
    0 < bSpline t k (ν r) (τ r) := by
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) fun r : Fin p ↦ (-1 : ℝ) ^ (r : ℕ)
  obtain ⟨n, hn⟩ : ∃ n, ∀ j, ν j < n := by
    obtain ⟨n, hn⟩ := (Set.finite_range ν).bddAbove
    exact ⟨n + 1, fun j ↦ Nat.lt_succ_of_le (hn (mem_range_self j))⟩
  -- The coefficient `c j` is placed at the index `ν j`.
  let f : Fin p → Fin n := fun j ↦ ⟨ν j, hn j⟩
  have hf : StrictMono f := fun _ _ h ↦ hν h
  obtain ⟨ι, hι, hι'⟩ := ht.exists_strictMono_coeff_of_alternating k n (Function.extend f c 0) hτ
    fun r ↦ by
      have hsum : ∑ i : Fin n, Function.extend f c 0 i * bSpline t k i (τ r) = (-1) ^ (r : ℕ) := by
        rw [← congrFun hc r, Matrix.mulVec, dotProduct]
        refine (sum_of_injOn f hf.injective.injOn (by simp) (fun i _ hi ↦ ?_) fun j _ ↦ ?_).symm
        · rw [Function.extend_apply' _ _ _ (by simpa using hi), Pi.zero_apply, zero_mul]
        · rw [hf.injective.extend_apply, Matrix.of_apply, mul_comm]
      rw [hsum, ← mul_pow]
      norm_num
  -- A nonzero coefficient sits at an index `ν j`, and the only increasing choice of `j` is `j = r`.
  have hex : ∀ r, ∃ j, f j = ι r := fun r ↦ by
    by_contra hne
    simpa [Function.extend_apply' _ _ _ hne] using (hι' r).1
  choose σ hσ using hex
  have hσmono : StrictMono σ := fun r s hrs ↦ hf.lt_iff_lt.1 (by simpa only [hσ] using hι hrs)
  have h := (hι' r).2
  rwa [← hσ r, hσmono.eq_id] at h

/-- **Positive collocation minors** (Karlin). For a nondecreasing knot sequence, strictly
increasing sites `τ 0 < ⋯ < τ (p - 1)` and strictly increasing indices `ν 0 < ⋯ < ν (p - 1)`, the
collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is positive exactly when its diagonal entries
`N_{ν r, k}(τ r)` are. The knots may be repeated, and `TauCeti.bSpline_pos_iff` expresses the
condition on the diagonal by the knots. -/
theorem det_bSpline_collocation_pos_iff (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : StrictMono τ) {ν : Fin p → ℕ} (hν : StrictMono ν) :
    0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det ↔
      ∀ r, 0 < bSpline t k (ν r) (τ r) := by
  refine ⟨fun h ↦ bSpline_pos_of_det_collocation_ne_zero ht hτ hν h.ne', fun h ↦ ?_⟩
  exact insertKnot_induction (P := fun t ↦ ∀ ν : Fin p → ℕ, StrictMono ν →
      (∀ r, 0 < bSpline t k (ν r) (τ r)) →
        0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det) k hτ
    (fun _ _ _ ht hu h _ ↦ det_collocation_pos_of_insertKnot ht hτ hu h)
    (fun _ ht hk _ hν hdiag ↦ (det_collocation_eq_prod_of_knotsIn ht hk hν).symm ▸
      prod_pos fun r _ ↦ hdiag r) ht ν hν h

end TauCeti
