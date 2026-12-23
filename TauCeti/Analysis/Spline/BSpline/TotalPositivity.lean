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
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Total nonnegativity of the B-spline collocation matrix

For a nondecreasing knot sequence `t`, nondecreasing sites `τ 0 ≤ ⋯ ≤ τ (p - 1)` and nondecreasing
B-spline indices `ν 0 ≤ ⋯ ≤ ν (p - 1)`, the collocation minor `det (N_{ν j, k}(τ r))_{r, j}` is
nonnegative (Karlin). Equivalently, every collocation matrix `(N_{ν j, k}(τ r))_{r, j}` with
nondecreasing sites and indices is totally nonnegative in the sense of `Matrix.IsTotallyNonneg`.

Two equal sites or indices give two equal rows or columns. For strictly increasing sites and
indices the proof is by knot insertion (`TauCeti.insertKnot_induction`). Inserting a knot
writes every B-spline as a combination with nonnegative weights of two consecutive B-splines of the
refined knots (`TauCeti.bSpline_eq_boehm`). Expanding the minor column by column writes it as a
combination with nonnegative weights of minors of the refined collocation matrix whose column
indices are nondecreasing; those with a repeated index vanish. Once `k + 1` knots separate
consecutive sites, a B-spline positive at a site `τ r` is not positive at an earlier site, so the
nonzero entries of the minor move down weakly from left to right, and the minor is the product of
its diagonal entries (`Matrix.det_eq_prod_diag_of_forall_ne_zero_le`).

## Main results

* `TauCeti.det_bSpline_collocation_nonneg`: the collocation minors are nonnegative.
* `TauCeti.isTotallyNonneg_bSpline_collocation`: the collocation matrix at nondecreasing sites with
  nondecreasing indices is totally nonnegative.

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

/-- Knot insertion: nonnegative collocation minors on the refined knots give nonnegative minors on
the coarse knots. Each column is a combination with nonnegative weights of two consecutive refined
B-splines, so the minor is a combination with nonnegative weights of refined minors with
nondecreasing column indices, and those with a repeated index vanish. -/
private theorem minorsNonneg_of_insertKnot (ht : Monotone t) {l : ℕ} {u : ℝ}
    (hu : u ∈ Ico (t l) (t (l + 1))) (h : MinorsNonneg (insertKnot t l u) k τ) :
    MinorsNonneg t k τ := by
  intro ν hν
  set t' := insertKnot t l u
  set ω := boehmWeight t k l u
  have hω := (bSpline_eq_boehm ht k l hu).1
  -- The weight of the refined B-spline `ν j + e` in the coarse B-spline `ν j`.
  let w : Fin p → Fin 2 → ℝ := fun j e ↦ if e = 0 then ω (ν j) else 1 - ω (ν j + 1)
  have hw : ∀ j e, 0 ≤ w j e := fun j e ↦ by
    by_cases he : e = 0
    · simpa [w, he] using (hω (ν j)).1
    · simpa [w, he] using (hω (ν j + 1)).2
  have hcol : ∀ j x, bSpline t k (ν j) x = ∑ e : Fin 2, w j e * bSpline t' k (ν j + e) x := by
    intro j x
    simp [Fin.sum_univ_two, w, t', ω, (bSpline_eq_boehm ht k l hu).2]
  rw [← Matrix.det_transpose, Matrix.transpose_of]
  simp only [hcol]
  rw [Matrix.det_of_sum_rows (fun _ ↦ univ)
    (fun j e r ↦ w j e * bSpline t' k (ν j + e) (τ r))]
  refine sum_nonneg fun ε _ ↦ ?_
  have hscale := Matrix.det_mul_column (fun j ↦ w j (ε j))
    (Matrix.of fun j r : Fin p ↦ bSpline t' k (ν j + ε j) (τ r))
  simp only [Matrix.of_apply] at hscale
  rw [hscale]
  refine mul_nonneg (prod_nonneg fun j _ ↦ hw j (ε j)) ?_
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
  · rw [← Matrix.det_transpose, Matrix.transpose_of]
    exact h _ (hmono.strictMono_of_injective hinj)
  · rw [Matrix.det_of_comp_eq_zero_of_not_injective (fun i r ↦ bSpline t' k i (τ r)) hinj]

/-- If `k + 1` knots lie between any two sites `τ r < τ s` of which the second lies inside the
knots, then the collocation minors are nonnegative: a B-spline positive at a site is not positive
at an earlier site, so the nonzero entries of a minor move down weakly from left to right and the
minor is the product of its diagonal entries. -/
private theorem minorsNonneg_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    MinorsNonneg t k τ := by
  intro ν hν
  -- A nonzero entry has its site in the support of its B-spline.
  have hsupp : ∀ r j, bSpline t k (ν j) (τ r) ≠ 0 → τ r ∈ Ico (t (ν j)) (t (ν j + k + 1)) :=
    fun r j h ↦ by_contra fun hx ↦ h (bSpline_eq_zero_of_notMem ht k (ν j) hx)
  rw [Matrix.det_eq_prod_diag_of_forall_ne_zero_le fun r r' j j' hjj' hr hr' ↦ ?_]
  · exact prod_nonneg fun r _ ↦ bSpline_nonneg ht k _ _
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

end TauCeti
