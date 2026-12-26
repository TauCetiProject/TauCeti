/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Inverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Spline.BSpline.KnotInsertion
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.ZeroBlock
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective

/-!
# Total positivity of the B-spline collocation matrix

For a nondecreasing knot sequence `t`, nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing
B-spline indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is
nonnegative (Karlin). Equivalently, every collocation matrix `(N_{ν j, k}(τ r))_{r, j}` with
nondecreasing sites and indices is totally nonnegative in the sense of `Matrix.IsTotallyNonneg`.
For strictly increasing sites and indices the minor is positive exactly when its diagonal entries
`N_{ν r, k}(τ r)` are (de Boor). With `ν r = r` this is the Schoenberg–Whitney theorem: the
collocation matrix `(N_{j,k}(τ r))_{r, j < N}` is invertible if and only if `N_{r,k}(τ r) ≠ 0` for
every `r`, and then all data at the sites are interpolated by exactly one spline
`∑_j c_j N_{j,k}`. By Cramer's rule, the inverse of a collocation matrix at nondecreasing sites
has the checkerboard sign pattern: its entries alternate in sign along every row and column.

Two equal sites or indices give two equal rows or columns. For strictly increasing sites and
indices the proof is by knot insertion (`TauCeti.insertKnot_induction`). Inserting a knot
writes every B-spline as a combination with nonnegative weights of two consecutive B-splines of the
refined knots (`TauCeti.bSpline_eq_boehm`). Expanding the minor column by column writes it as a
combination with nonnegative weights of minors of the refined collocation matrix whose column
indices are nondecreasing; those with a repeated index vanish. Once `k + 1` knots separate
consecutive sites, a B-spline positive at a site `τ r` is not positive at an earlier site, so the
nonzero entries of the minor move down weakly from left to right, and the minor is the product of
its diagonal entries (`Matrix.det_eq_prod_diag_of_forall_ne_zero_le`).

For positivity, one term of the expansion is positive. If the knot `u` is inserted, a coarse
B-spline positive at a site to the left of `u` has its left refined B-spline positive there with a
positive weight, and one positive at a site to the right of `u` has its right refined B-spline
positive there with a positive weight (at the site `u` itself, the left one when `u` lies to the
left of the penultimate knot `t (i + k)` of the coarse B-spline `N_{i, k}`, and the right one
otherwise). Choosing the left refined B-spline at the sites left
of `u` and the right one at the sites right of `u` keeps the indices strictly increasing and the
diagonal positive. Conversely, a vanishing diagonal entry `N_{ν r, k}(τ r) = 0` means that `τ r`
lies at or to the right of the last knot of `N_{ν r, k}`, or at or to the left of its first knot and
to the left of its penultimate one (`TauCeti.bSpline_pos_iff`). Then the rows from `r` on vanish in
the columns up to `r`, or the rows up to `r` vanish in the columns from `r` on, and this zero
block forces the minor to vanish (`Matrix.det_eq_zero_of_card_lt_card_add_card`).

## Main results

* `TauCeti.det_bSpline_collocation_nonneg`: the collocation minors are nonnegative.
* `TauCeti.isTotallyNonneg_bSpline_collocation`: the collocation matrix at nondecreasing sites with
  nondecreasing indices is totally nonnegative.
* `TauCeti.det_bSpline_collocation_pos_iff`: a collocation minor with strictly increasing sites
  and indices is positive if and only if its diagonal entries are positive.
* `TauCeti.det_bSpline_collocation_ne_zero_iff`: the Schoenberg–Whitney theorem.
* `TauCeti.forall_existsUnique_sum_mul_bSpline_eq_iff`: spline interpolation at the sites is
  uniquely solvable for all data if and only if the Schoenberg–Whitney condition holds.
* `TauCeti.neg_one_pow_mul_inv_bSpline_collocation_nonneg`: the inverse of a collocation matrix
  has the checkerboard sign pattern.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 9.1, p. 161, and (11.3)–(11.4) and Theorem 11.1, pp. 165–166; the checkerboard
  inverse is on p. 165.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.61 and Corollary 4.62, pp. 165–166, and Theorem 4.65, p. 169.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (2.4.5.7), p. 121.
* C. de Boor, *Total positivity of the spline collocation matrix*, Indiana Univ. Math. J. 25
  (1976), 541–551.
-/

public section

open Finset Set

namespace TauCeti

variable {t : ℕ → ℝ} {k p : ℕ} {τ : Fin p → ℝ}

/-! ### Knot insertion and separated knots -/

/-- The weight of the refined B-spline `i + e` in Boehm's formula for the coarse B-spline `i`,
for `e = 0, 1`. -/
private noncomputable def boehmPairWeight (t : ℕ → ℝ) (k l : ℕ) (u : ℝ) (i : ℕ) (e : Fin 2) : ℝ :=
  if e = 0 then boehmWeight t k l u i else 1 - boehmWeight t k l u (i + 1)

private theorem boehmPairWeight_nonneg (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (i : ℕ) (e : Fin 2) : 0 ≤ boehmPairWeight t k l u i e := by
  have hω := (bSpline_eq_boehm ht k l hu).1
  by_cases he : e = 0
  · simpa [boehmPairWeight, he] using (hω i).1
  · simpa [boehmPairWeight, he] using (hω (i + 1)).2

/-- Knot insertion expands a collocation minor: each column is a combination of two consecutive
refined B-splines, so the minor is the sum, over the choices `ε j ∈ {0, 1}`, of the refined minors
with indices `ν j + ε j` weighted by the products of Boehm's weights. -/
private theorem det_bSpline_collocation_eq_sum_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (ν : Fin p → ℕ) :
    (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det =
      ∑ ε : Fin p → Fin 2, (∏ j, boehmPairWeight t k l u (ν j) (ε j)) *
        (Matrix.of fun r j : Fin p ↦ bSpline (insertKnot t l u) k (ν j + ε j) (τ r)).det := by
  set t' := insertKnot t l u
  have hcol : ∀ j x, bSpline t k (ν j) x =
      ∑ e : Fin 2, boehmPairWeight t k l u (ν j) e * bSpline t' k (ν j + e) x := by
    intro j x
    simp [Fin.sum_univ_two, boehmPairWeight, t', (bSpline_eq_boehm ht k l hu).2]
  rw [← Matrix.det_transpose, Matrix.transpose_of]
  simp only [hcol]
  rw [Matrix.det_of_sum_rows (fun _ ↦ univ)
    (fun j e r ↦ boehmPairWeight t k l u (ν j) e * bSpline t' k (ν j + e) (τ r)),
    Fintype.piFinset_univ]
  refine sum_congr rfl fun ε _ ↦ ?_
  have hscale := Matrix.det_mul_column (fun j ↦ boehmPairWeight t k l u (ν j) (ε j))
    (Matrix.of fun j r : Fin p ↦ bSpline t' k (ν j + ε j) (τ r))
  simp only [Matrix.of_apply] at hscale
  rw [hscale, ← Matrix.det_transpose (Matrix.of _), Matrix.transpose_of]

/-- All collocation minors of the B-splines of degree `k` on the knots `t` at the sites `τ`, with
strictly increasing indices, are nonnegative. -/
private def MinorsNonneg (t : ℕ → ℝ) (k : ℕ) (τ : Fin p → ℝ) : Prop :=
  ∀ ν : Fin p → ℕ, StrictMono ν → 0 ≤ (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det

/-- Knot insertion: nonnegative collocation minors on the refined knots give nonnegative minors on
the coarse knots. Each column is a combination with nonnegative weights of two consecutive refined
B-splines, so the minor is a combination with nonnegative weights of refined minors with
nondecreasing column indices, and those with a repeated index vanish. -/
private theorem minorsNonneg_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : MinorsNonneg (insertKnot t l u) k τ) :
    MinorsNonneg t k τ := by
  intro ν hν
  rw [det_bSpline_collocation_eq_sum_insertKnot ht hu]
  refine sum_nonneg fun ε _ ↦
    mul_nonneg (prod_nonneg fun j _ ↦ boehmPairWeight_nonneg ht hu _ _) ?_
  -- The refined indices `ν j + ε j` are nondecreasing.
  have hmono : Monotone fun j ↦ ν j + (ε j : ℕ) := by
    intro j j' hjj'
    rcases hjj'.lt_or_eq with hlt | rfl
    · have := hν hlt
      have := (ε j).isLt
      dsimp only
      omega
    · exact le_rfl
  by_cases hinj : Function.Injective fun j ↦ ν j + (ε j : ℕ)
  · exact h _ (hmono.strictMono_of_injective hinj)
  · rw [← Matrix.det_transpose, Matrix.transpose_of,
      Matrix.det_of_comp_eq_zero_of_not_injective (fun i r ↦ bSpline (insertKnot t l u) k i (τ r))
        hinj]

/-- If `k + 1` knots lie between any two sites `τ r < τ s` of which the second lies inside the
knots, then a collocation minor with strictly increasing indices is the product of its diagonal
entries: a B-spline positive at a site is not positive at an earlier site, so the nonzero entries of
the minor move down weakly from left to right. -/
private theorem det_bSpline_collocation_eq_prod_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s)
    {ν : Fin p → ℕ} (hν : StrictMono ν) :
    (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det = ∏ r, bSpline t k (ν r) (τ r) := by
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

/-- If `k + 1` knots lie between any two sites `τ r < τ s` of which the second lies inside the
knots, then the collocation minors are nonnegative. -/
private theorem minorsNonneg_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    MinorsNonneg t k τ := fun _ hν ↦ by
  rw [det_bSpline_collocation_eq_prod_of_knotsIn ht hk hν]
  exact prod_nonneg fun r _ ↦ bSpline_nonneg ht k _ _

/-! ### Total nonnegativity -/

/-- **Total nonnegativity of B-spline collocation** (Karlin). For a nondecreasing knot sequence,
nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the
collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is nonnegative. -/
theorem det_bSpline_collocation_nonneg (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : Monotone τ) {ν : Fin p → ℕ} (hν : Monotone ν) :
    0 ≤ (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det := by
  by_cases hτinj : Function.Injective τ
  · by_cases hνinj : Function.Injective ν
    · exact insertKnot_induction k (hτ.strictMono_of_injective hτinj)
        (fun _ _ _ ht hu ↦ minorsNonneg_of_insertKnot ht hu) (fun _ ↦ minorsNonneg_of_knotsIn)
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

/-! ### Positive minors and the Schoenberg–Whitney theorem -/

/-- All collocation minors of the B-splines of degree `k` on the knots `t` at the sites `τ`, with
strictly increasing indices and positive diagonal entries, are positive. -/
private def MinorsPos (t : ℕ → ℝ) (k : ℕ) (τ : Fin p → ℝ) : Prop :=
  ∀ ν : Fin p → ℕ, StrictMono ν → (∀ r, 0 < bSpline t k (ν r) (τ r)) →
    0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det

/-- Inserting `u ∈ [t l, t (l + 1))`: if the B-spline `i` is positive at a point `x` to the left
of `u`, or at `u` when `u < t (i + k)` (equivalently `l < i + k`), then so is the refined
B-spline `i`, and its weight in Boehm's formula is positive. -/
private theorem boehm_left_pos (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {i : ℕ} {x : ℝ} (hx : 0 < bSpline t k i x)
    (hxu : x < u ∨ x = u ∧ l < i + k) :
    0 < boehmWeight t k l u i ∧ 0 < bSpline (insertKnot t l u) k i x := by
  obtain ⟨hx₁, hx₂⟩ := (bSpline_pos_iff ht k i).1 hx
  have hix : t i ≤ x := hx₂.elim le_of_lt fun h ↦ (ht (Nat.le_add_right i k)).trans h
  have hxu' : x ≤ u := hxu.elim le_of_lt fun h ↦ h.1.le
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  rcases le_or_gt (i + k) l with hil | hil
  · refine ⟨by rw [boehmWeight_of_add_le t u hil]; exact one_pos,
      bSpline_pos_of_lt_or_le ht' k i ?_ ?_⟩
    · rcases (show i + k + 1 ≤ l ∨ i + k + 1 = l + 1 by omega) with h | h
      · rwa [insertKnot_of_le t u h]
      · rw [h, insertKnot_self_add_one]
        exact hxu.resolve_right fun h' ↦ by omega
    · rwa [insertKnot_of_le t u (by omega : i ≤ l), insertKnot_of_le t u hil]
  · have hil' : i ≤ l := by
      by_contra h
      linarith [ht (show l + 1 ≤ i by omega), hu.2]
    have hk : t (l + 1) ≤ t (i + k) := ht (by omega)
    have htix : t i < x := hx₂.resolve_right fun h ↦ by linarith [hu.2]
    refine ⟨?_, bSpline_pos_of_lt_or_le ht' k i ?_ (Or.inl ?_)⟩
    · rw [boehmWeight_of_le_of_lt t u hil' hil]
      exact div_pos (by linarith) (by linarith [hu.2])
    · rw [insertKnot_add_one_of_lt t u hil]
      linarith [hu.2]
    · rwa [insertKnot_of_le t u hil']

/-- Inserting `u ∈ [t l, t (l + 1))`: if the B-spline `i` is positive at a point `x` to the right
of `u`, or at `u` when `t (i + k) ≤ u` (equivalently `i + k ≤ l`), then so is the refined B-spline
`i + 1`, and its weight `1 - ω_{i+1}` in Boehm's formula is positive. -/
private theorem boehm_right_pos (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) {i : ℕ} {x : ℝ} (hx : 0 < bSpline t k i x)
    (hxu : u < x ∨ x = u ∧ i + k ≤ l) :
    0 < 1 - boehmWeight t k l u (i + 1) ∧ 0 < bSpline (insertKnot t l u) k (i + 1) x := by
  obtain ⟨hx₁, hx₂⟩ := (bSpline_pos_iff ht k i).1 hx
  have hux : u ≤ x := hxu.elim le_of_lt fun h ↦ h.1.ge
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  -- The last knot of the coarse B-spline lies to the right of `u`.
  have hl : l < i + k + 1 := by
    by_contra h
    linarith [ht (show i + k + 1 ≤ l by omega), hu.1]
  refine ⟨sub_pos.2 ?_, bSpline_pos_of_lt_or_le ht' k (i + 1) ?_ ?_⟩
  · rcases lt_or_ge l (i + 1) with h | h
    · rw [boehmWeight_of_lt t u h]
      exact one_pos
    · rw [boehmWeight_of_le_of_lt t u h (by omega)]
      have h₁ : t (i + 1) ≤ u := (ht h).trans hu.1
      have h₂ : u < t (i + 1 + k) := by
        rw [show i + 1 + k = i + k + 1 by omega]
        linarith
      exact (div_lt_one (by linarith)).2 (by linarith)
  · rw [show i + 1 + k + 1 = i + k + 1 + 1 by omega, insertKnot_add_one_of_lt t u hl]
    exact hx₁
  · rcases lt_or_ge (l + 1) (i + 1) with h | h
    · rw [insertKnot_add_one_of_lt t u (by omega : l < i), show i + 1 + k = i + k + 1 by omega,
        insertKnot_add_one_of_lt t u (by omega : l < i + k)]
      exact hx₂
    · have h₁ : insertKnot t l u (i + 1) ≤ u := by
        rcases h.lt_or_eq with h | h
        · rw [insertKnot_of_le t u (by omega)]
          exact (ht (by omega)).trans hu.1
        · rw [h, insertKnot_self_add_one]
      rcases hxu with hxu | ⟨rfl, hik⟩
      · exact Or.inl (h₁.trans_lt hxu)
      · right
        rw [show i + 1 + k = l + 1 by omega, insertKnot_self_add_one]

/-- Knot insertion: positivity of the collocation minors with positive diagonal on the refined
knots gives it on the coarse knots. In the expansion of a coarse minor, choose the left refined
B-spline at the sites to the left of the inserted knot `u` and the right one at the sites to its
right; this term is positive and the others are nonnegative. -/
private theorem minorsPos_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (hτ : StrictMono τ)
    (h : MinorsPos (insertKnot t l u) k τ) : MinorsPos t k τ := by
  intro ν hν hpos
  have ht' := monotone_insertKnot ht (Ico_subset_Icc_self hu)
  rw [det_bSpline_collocation_eq_sum_insertKnot ht hu]
  let ε : Fin p → Fin 2 := fun j ↦ if τ j < u ∨ τ j = u ∧ l < ν j + k then 0 else 1
  -- The choice moves from the left to the right refined B-spline once, as the sites pass `u`.
  have hε : ∀ j j', j < j' → (ε j : ℕ) ≤ ε j' := by
    intro j j' hjj'
    by_cases hc : τ j < u ∨ τ j = u ∧ l < ν j + k
    · simp [ε, hc]
    · have hu' : u < τ j' := (not_lt.1 fun h' ↦ hc (Or.inl h')).trans_lt (hτ hjj')
      have hc' : ¬(τ j' < u ∨ τ j' = u ∧ l < ν j' + k) := by
        rintro (h' | ⟨h', -⟩) <;> linarith
      simp [ε, hc, hc']
  have hj : ∀ j, 0 < boehmPairWeight t k l u (ν j) (ε j) ∧
      0 < bSpline (insertKnot t l u) k (ν j + ε j) (τ j) := by
    intro j
    by_cases hc : τ j < u ∨ τ j = u ∧ l < ν j + k
    · simpa [ε, hc, boehmPairWeight] using boehm_left_pos ht hu (hpos j) hc
    · have hc' : u < τ j ∨ τ j = u ∧ ν j + k ≤ l := by
        rcases lt_trichotomy (τ j) u with h' | h' | h'
        · exact absurd (Or.inl h') hc
        · exact Or.inr ⟨h', not_lt.1 fun h'' ↦ hc (Or.inr ⟨h', h''⟩)⟩
        · exact Or.inl h'
      simpa [ε, hc, boehmPairWeight] using boehm_right_pos ht hu (hpos j) hc'
  refine sum_pos' (fun ε' _ ↦ mul_nonneg
    (prod_nonneg fun j _ ↦ boehmPairWeight_nonneg ht hu _ _)
    (det_bSpline_collocation_nonneg ht' k p hτ.monotone fun j j' hjj' ↦ ?_))
    ⟨ε, mem_univ _, mul_pos (prod_pos fun j _ ↦ (hj j).1)
      (h _ (fun j j' hjj' ↦ ?_) fun j ↦ (hj j).2)⟩
  · -- The refined indices `ν j + ε' j` are nondecreasing.
    rcases hjj'.lt_or_eq with hlt | rfl
    · have := hν hlt
      have := (ε' j).isLt
      omega
    · exact le_rfl
  · have := hν hjj'
    have := hε j j' hjj'
    omega

/-- If `k + 1` knots lie between any two sites `τ r < τ s` of which the second lies inside the
knots, then the collocation minors with positive diagonal entries are positive. -/
private theorem minorsPos_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    MinorsPos t k τ := fun _ hν hpos ↦ by
  rw [det_bSpline_collocation_eq_prod_of_knotsIn ht hk hν]
  exact prod_pos fun r _ ↦ hpos r

/-- **Positivity of B-spline collocation minors** (de Boor). For a nondecreasing knot sequence,
strictly increasing sites `τ 0 < ⋯ < τ (p - 1)` and strictly increasing indices
`ν 0 < ⋯ < ν (p - 1)`, the collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is positive when its
diagonal entries `N_{ν r, k}(τ r)` are. -/
theorem det_bSpline_collocation_pos (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : StrictMono τ) {ν : Fin p → ℕ} (hν : StrictMono ν)
    (hpos : ∀ r, 0 < bSpline t k (ν r) (τ r)) :
    0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det :=
  insertKnot_induction (P := fun t ↦ MinorsPos t k τ) k hτ
    (fun _ _ _ ht hu ↦ minorsPos_of_insertKnot ht hu hτ) (fun _ ↦ minorsPos_of_knotsIn) ht
    ν hν hpos

/-- A collocation minor `det (N_{ν j, k}(τ r))_{r, j}` at nondecreasing sites with nondecreasing
indices vanishes when one of its diagonal entries `N_{ν r, k}(τ r)` does. -/
theorem det_bSpline_collocation_eq_zero (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : Monotone τ) {ν : Fin p → ℕ} (hν : Monotone ν) {r : Fin p}
    (hr : bSpline t k (ν r) (τ r) = 0) :
    (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det = 0 := by
  have hr' := (bSpline_pos_iff ht k (ν r)).not.1 hr.not_gt
  rw [not_and_or, not_lt, not_or, not_lt, not_le] at hr'
  rcases hr' with hge | ⟨hle, hlt⟩
  · refine Matrix.det_eq_zero_of_card_lt_card_add_card (I := Ici r) (J := Iic r) ?_
      fun s hs j hj ↦ bSpline_eq_zero_of_le ht k _ ?_
    · rw [Fintype.card_fin, Fin.card_Ici, Fin.card_Iic]
      omega
    · have := hν (mem_Iic.1 hj)
      exact (ht (by omega)).trans (hge.trans (hτ (mem_Ici.1 hs)))
  · refine Matrix.det_eq_zero_of_card_lt_card_add_card (I := Iic r) (J := Ici r) ?_
      fun s hs j hj ↦ bSpline_eq_zero_of_le_of_lt ht k _ ?_ ?_
    · rw [Fintype.card_fin, Fin.card_Ici, Fin.card_Iic]
      omega
    · exact (hτ (mem_Iic.1 hs)).trans (hle.trans (ht (hν (mem_Ici.1 hj))))
    · have := hν (mem_Ici.1 hj)
      exact (hτ (mem_Iic.1 hs)).trans_lt (hlt.trans_le (ht (by omega)))

/-- **Positive collocation minors** (de Boor). For a nondecreasing knot sequence, strictly
increasing sites `τ 0 < ⋯ < τ (p - 1)` and strictly increasing indices `ν 0 < ⋯ < ν (p - 1)`, the
collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is positive if and only if its diagonal entries
`N_{ν r, k}(τ r)` are positive. -/
theorem det_bSpline_collocation_pos_iff (ht : Monotone t) (k p : ℕ) {τ : Fin p → ℝ}
    (hτ : StrictMono τ) {ν : Fin p → ℕ} (hν : StrictMono ν) :
    0 < (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r)).det ↔
      ∀ r, 0 < bSpline t k (ν r) (τ r) :=
  ⟨fun h _ ↦ (bSpline_nonneg ht k _ _).lt_of_ne' fun hr ↦
      h.ne' (det_bSpline_collocation_eq_zero ht k p hτ.monotone hν.monotone hr),
    det_bSpline_collocation_pos ht k p hτ hν⟩

/-- **The Schoenberg–Whitney theorem.** For a nondecreasing knot sequence and strictly increasing
sites `τ 0 < ⋯ < τ (N - 1)`, the collocation matrix `(N_{j,k}(τ r))_{r, j < N}` of the first `N`
B-splines of degree `k` is invertible if and only if `N_{r,k}(τ r) ≠ 0` for every `r`. -/
theorem det_bSpline_collocation_ne_zero_iff (ht : Monotone t) (k N : ℕ) {τ : Fin N → ℝ}
    (hτ : StrictMono τ) :
    (Matrix.of fun r j : Fin N ↦ bSpline t k j (τ r)).det ≠ 0 ↔
      ∀ r : Fin N, bSpline t k r (τ r) ≠ 0 :=
  (det_bSpline_collocation_nonneg ht k N hτ.monotone Fin.val_strictMono.monotone).lt_iff_ne'.symm
    |>.trans <| (det_bSpline_collocation_pos_iff ht k N hτ Fin.val_strictMono).trans <|
      forall_congr' fun _ ↦ (bSpline_nonneg ht k _ _).lt_iff_ne'

/-- **Unique solvability of spline interpolation** (Schoenberg–Whitney). For a nondecreasing knot
sequence and strictly increasing sites `τ 0 < ⋯ < τ (N - 1)`, the following are equivalent: for all
data `y` exactly one spline `∑_{j < N} c_j N_{j,k}` takes the value `y r` at `τ r` for every `r`;
and `N_{r,k}(τ r) ≠ 0` for every `r`. -/
theorem forall_existsUnique_sum_mul_bSpline_eq_iff (ht : Monotone t) (k N : ℕ) {τ : Fin N → ℝ}
    (hτ : StrictMono τ) :
    (∀ y : Fin N → ℝ, ∃! c : Fin N → ℝ, ∀ r, ∑ j, c j * bSpline t k j (τ r) = y r) ↔
      ∀ r : Fin N, bSpline t k r (τ r) ≠ 0 := by
  set A := Matrix.of fun r j : Fin N ↦ bSpline t k j (τ r)
  have hA (c y : Fin N → ℝ) : (∀ r, ∑ j, c j * bSpline t k j (τ r) = y r) ↔ A.mulVec c = y := by
    simp [A, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  simp only [hA]
  rw [← Function.bijective_iff_existsUnique, ← Matrix.mulVec_injective_iff_bijective_of_card_eq rfl,
    Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_bSpline_collocation_ne_zero_iff ht k N hτ

/-- **Checkerboard inverse of the collocation matrix.** For a nondecreasing knot sequence,
nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the
inverse of the collocation matrix `A = (N_{ν j, k}(τ r))_{r, j}` satisfies
`0 ≤ (-1) ^ (i + r) * A⁻¹ i r`: its entries alternate in sign along every row and every column.
For strictly increasing sites and indices `A` is nonsingular exactly when its diagonal entries
`N_{ν r, k}(τ r)` are positive (`TauCeti.det_bSpline_collocation_pos_iff`); a singular `A` has
`A⁻¹ = 0`. -/
theorem neg_one_pow_mul_inv_bSpline_collocation_nonneg (ht : Monotone t) (k p : ℕ)
    {τ : Fin p → ℝ} (hτ : Monotone τ) {ν : Fin p → ℕ} (hν : Monotone ν) (i r : Fin p) :
    0 ≤ (-1) ^ ((i : ℕ) + r) * (Matrix.of fun r j : Fin p ↦ bSpline t k (ν j) (τ r))⁻¹ i r :=
  (isTotallyNonneg_bSpline_collocation ht k hτ hν).neg_one_pow_mul_inv_nonneg i r

end TauCeti
