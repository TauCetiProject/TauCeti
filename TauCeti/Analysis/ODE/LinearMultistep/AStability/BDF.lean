/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LinearMultistep.AStability.Basic
public import TauCeti.Analysis.ODE.LinearMultistep.BDF
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.ODE.LinearMultistep.AStability.Barrier

/-!
# Absolute stability of the backward differentiation formulas

The backward differentiation formula `TauCeti.bdf k` has `σ = X ^ k`, so in terms of the reciprocal
`w = 1 / z` the equation `ρ(z) = μ σ(z)` of its stability polynomial solves for `μ`: it reads
`μ = ∑ j, α j w ^ (k - j)`. The region of absolute stability is therefore the complement of the
image of the closed unit disc under one polynomial, and the formula is A-stable when that
polynomial has nonnegative real part on the disc.

## Main statements

* `TauCeti.stabilityRegion_bdf`: the region of absolute stability of `bdf k` is the complement of
  the image of the closed unit disc under `w ↦ ∑ j, α j w ^ (k - j)`.
* `TauCeti.isAStable_bdf_two`: the two-step backward differentiation formula is A-stable.
* `TauCeti.isAStable_bdf_iff`: `bdf k` is A-stable if and only if `k ≤ 2`. For `3 ≤ k` this is the
  second Dahlquist barrier, since `bdf k` has order `k`.

## References

* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024,
  Section 6.5.
* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, Definitions 9–11 and Theorem 16.
-/

public section

namespace TauCeti

open LinearMultistepMethod Metric

/-- The region of absolute stability of the `k`-step backward differentiation formula is the
complement of the image of the closed unit disc under `w ↦ ∑ j, α j w ^ (k - j)`. -/
theorem stabilityRegion_bdf (k : ℕ) :
    (bdf k).stabilityRegion =
      ((fun w : ℂ ↦ ∑ j : Fin (k + 1), ((bdf k).α j : ℂ) * w ^ (k - (j : ℕ))) ''
        closedBall 0 1)ᶜ := by
  ext μ
  have hsum (w : ℂ) : ∑ j : Fin (k + 1), (((bdf k).α j : ℂ) - μ * (bdf k).β j) * w ^ (k - (j : ℕ)) =
      ∑ j : Fin (k + 1), ((bdf k).α j : ℂ) * w ^ (k - (j : ℕ)) - μ := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (Fin.last k) (fun j _ hj ↦ ?_) (by simp)]
    · simp
    · simp [show (j : ℕ) ≠ k from fun h ↦ hj (Fin.ext h)]
  simp only [mem_stabilityRegion_iff_forall_sum_ne_zero, hsum, sub_ne_zero, Set.mem_compl_iff,
    Set.mem_image, mem_closedBall_zero_iff, not_exists, not_and, ne_eq]

/-- If `∑ j, α j w ^ (k - j)` has nonnegative real part for `w` in the closed unit disc, then
`bdf k` is A-stable. -/
private theorem isAStable_bdf_of_forall_re_nonneg {k : ℕ}
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 →
      0 ≤ (∑ j : Fin (k + 1), ((bdf k).α j : ℂ) * w ^ (k - (j : ℕ))).re) :
    (bdf k).IsAStable := by
  refine (isAStable_iff _).2 fun μ hμ ↦ ?_
  rw [stabilityRegion_bdf]
  rintro ⟨w, hw, rfl⟩
  exact (h w (mem_closedBall_zero_iff.1 hw)).not_gt hμ

/-- The two-step backward differentiation formula is A-stable. -/
theorem isAStable_bdf_two : (bdf 2).IsAStable := by
  refine isAStable_bdf_of_forall_re_nonneg fun w hw ↦ ?_
  have hw' : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg w) hw
  have hre : (∑ j : Fin 3, ((bdf 2).α j : ℂ) * w ^ (2 - (j : ℕ))).re =
      3 / 2 - 2 * w.re + (w.re * w.re - w.im * w.im) / 2 := by
    simp [bdf_two, Fin.sum_univ_three, pow_two]
    ring
  rw [hre]
  nlinarith [sq_nonneg (1 - w.re)]

/-- **A-stability of the backward differentiation formulas.** The `k`-step formula is A-stable if
and only if `k ≤ 2`. -/
@[simp] theorem isAStable_bdf_iff {k : ℕ} : (bdf k).IsAStable ↔ k ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · by_contra! hk
    exact not_orderConditions_three_of_isAStable h ((bdf_orderConditions k).1.mono hk)
  · interval_cases k
    · exact isAStable_bdf_of_forall_re_nonneg fun w _ ↦ by simp [bdf_α]
    · refine isAStable_bdf_of_forall_re_nonneg fun w hw ↦ ?_
      simpa [bdf_one, Fin.sum_univ_two] using (Complex.re_le_norm w).trans hw
    · exact isAStable_bdf_two

end TauCeti
