/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Filter.Basic

/-!
# Gaps between eigenvalues and points off an interval

Let the eigenvalues of a family of Hermitian matrices eventually lie below every `y > b`. Then they
eventually have a positive distance from every real `x > b`. If they also eventually lie above every
`y < c`, then the same holds for every real `x` outside `[c, b]`. The distances are stated in the
base field, in the form in which the resolvent bounds of
`TauCeti.Analysis.Matrix.Resolvent.Basic` use them.

## Main results

* `Matrix.IsHermitian.le_norm_eigenvalues_sub_ofReal`: the distance of a real number above the
  eigenvalues of one matrix.
* `Matrix.exists_eventually_le_norm_eigenvalues_sub_ofReal_of_lt`: the gap above the eigenvalues.
* `Matrix.exists_eventually_le_norm_eigenvalues_sub_ofReal`: the gap outside an interval.
-/

public section

open Filter

namespace Matrix

/-- A real number that exceeds every eigenvalue of a Hermitian matrix by at least `δ` has distance
at least `δ` from the eigenvalues. -/
theorem IsHermitian.le_norm_eigenvalues_sub_ofReal {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {μ δ : ℝ}
    (h : ∀ j, hA.eigenvalues j + δ ≤ μ) (j : n) :
    δ ≤ ‖(hA.eigenvalues j : 𝕜) - μ‖ := by
  rw [norm_sub_rev, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
  exact (le_sub_iff_add_le'.2 (h j)).trans (le_abs_self _)

variable {κ 𝕜 : Type*} [RCLike 𝕜] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] {A : ∀ k, Matrix (ι k) (ι k) 𝕜} (hA : ∀ k, (A k).IsHermitian)
  {b c x : ℝ}

include hA

/-- Let the eigenvalues of the Hermitian matrices `A k` eventually lie below every `y > b`. Then for
every real `x > b` they eventually have a positive distance from `x`. -/
theorem exists_eventually_le_norm_eigenvalues_sub_ofReal_of_lt
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hA k).eigenvalues j < y) (hx : b < x) :
    ∃ δ, 0 < δ ∧ ∀ᶠ k in l, ∀ j, δ ≤ ‖((hA k).eigenvalues j : 𝕜) - (x : 𝕜)‖ := by
  obtain ⟨y, hy, hyx⟩ := exists_between hx
  exact ⟨x - y, sub_pos.2 hyx, (hb y hy).mono fun k hk ↦
    (hA k).le_norm_eigenvalues_sub_ofReal fun j ↦ by linarith [hk j]⟩

/-- **Separation of a point off an interval from the eigenvalues.** Let the eigenvalues of the
Hermitian matrices `A k` eventually lie below every `y > b` and above every `y < c`. Then for every
real `x` outside `[c, b]` they eventually have a positive distance from `x`. -/
theorem exists_eventually_le_norm_eigenvalues_sub_ofReal
    (hb : ∀ y, b < y → ∀ᶠ k in l, ∀ j, (hA k).eigenvalues j < y)
    (hc : ∀ y, y < c → ∀ᶠ k in l, ∀ j, y < (hA k).eigenvalues j) (hx : x ∉ Set.Icc c b) :
    ∃ δ, 0 < δ ∧ ∀ᶠ k in l, ∀ j, δ ≤ ‖((hA k).eigenvalues j : 𝕜) - (x : 𝕜)‖ := by
  rcases lt_or_ge x c with h | h
  · obtain ⟨y, hxy, hy⟩ := exists_between h
    refine ⟨y - x, sub_pos.2 hxy, (hc y hy).mono fun k hk j ↦ ?_⟩
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
    exact (sub_le_sub_right (hk j).le x).trans (le_abs_self _)
  · exact exists_eventually_le_norm_eigenvalues_sub_ofReal_of_lt hA hb
      (not_le.1 fun h' ↦ hx ⟨h, h'⟩)

end Matrix
