/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.SignVariations
public import TauCeti.Analysis.Spline.BSpline.Basic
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
`k + 1` knots, then no B-spline of degree `k` is positive at two sites, and the
variation-diminishing property holds: the values at the sites are carried by coefficients at
increasing indices. -/
private theorem varDim_of_knotsIn (ht : Monotone t)
    (hk : ∀ r s, r < s → t 0 ≤ τ s → (∃ m, τ s < t m) → ∃ m, τ r < t m ∧ t (m + k) ≤ τ s) :
    VarDim t k τ := by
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
    obtain ⟨m, hm, hmk⟩ := hk r s hrs ((ht (Nat.zero_le _)).trans hs'.1) ⟨_, hs'.2⟩
    have hrm : ι s < m := by
      by_contra h
      exact (hm.trans_le (ht (not_lt.1 h))).not_ge ((ht hle).trans hr'.1)
    exact (hs'.2.trans_le' (hmk.trans' (ht (by omega)))).not_ge le_rfl

/-- **Variation diminution** (Schoenberg). For a nondecreasing knot sequence and strictly
increasing sites `τ 0 < ⋯ < τ (q - 1)`, the values of the spline `∑_{i<n} c_i N_{i,k}` at the
sites change sign no more often than the coefficients `c`. -/
theorem signVariations_bSpline_sum_le (ht : Monotone t) (k n : ℕ) (c : Fin n → ℝ)
    (hτ : StrictMono τ) :
    (List.ofFn fun r : Fin q ↦ ∑ i : Fin n, c i * bSpline t k i (τ r)).signVariations ≤
      (List.ofFn c).signVariations := by
  have hvar : VarDim t k τ := insertKnot_induction k hτ
    (fun _ _ _ ht hu ↦ varDim_of_insertKnot ht hu) (fun _ ↦ varDim_of_knotsIn) ht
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
