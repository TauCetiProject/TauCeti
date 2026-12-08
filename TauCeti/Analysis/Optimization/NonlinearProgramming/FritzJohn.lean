/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification
import TauCeti.Analysis.Optimization.NonlinearProgramming.MangasarianFromovitz

/-!
# The Fritz John theorem

Let `x` be a local minimizer of `f` on the feasible set of finitely many inequality constraints
`g i ≤ 0` and equality constraints `h j = 0` in a real Banach space. The *Fritz John theorem* says
that there are multipliers `μ₀ ≥ 0`, `μ ≥ 0` and `ν`, not all zero, with complementary slackness
`μ i * g i x = 0` and
`μ₀ • fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`.
Unlike the Karush–Kuhn–Tucker conditions, which ask for `μ₀ = 1`, this needs no constraint
qualification: it only asks that the inactive inequality constraints be continuous at `x` and the
equality constraints strictly differentiable there. On `{x : ℝ | x ^ 2 ≤ 0}` the minimizer `0` of
`f x = x` has Fritz John multipliers, but only with `μ₀ = 0`.

It extends Mathlib's Lagrange multiplier rule
`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` from equality to inequality constraints,
at a local minimum.

As elsewhere in this directory, the statement uses `fderiv`, which is `0` at a point of
non-differentiability. No differentiability of `f` or of the active inequality constraints is
assumed: if one of them is not differentiable at `x`, its own coefficient `1` is a Fritz John
multiplier.

## Main statements

* `IsLocalMinOn.exists_fritzJohn`: the Fritz John theorem.

## Implementation notes

Adjoin to the inequality constraints the constraint `f y - f x ≤ 0`, which is active at `x`, by
indexing them by `Option ι`. At a local minimizer this enlarged system fails the
Mangasarian–Fromovitz condition: when the derivatives of the `h j` are linearly independent, a
direction decreasing `f` and every active `g i` to first order and stationary for every `h j` is
tangent to the feasible set
(`TauCeti.NonlinearProgramming.mem_posTangentConeAt_feasibleSet_of_fderiv_lt`), which contradicts
the first-order condition `IsLocalMinOn.hasFDerivWithinAt_nonneg`. The dual form of the
Mangasarian–Fromovitz condition
(`TauCeti.NonlinearProgramming.mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero`) turns this
failure into a nonzero relation, which is the Fritz John multiplier. When the derivatives of the
`h j` are linearly dependent, the relation has `μ₀ = 0` and `μ = 0`.

## References

* D. P. Bertsekas and A. E. Ozdaglar, Pseudonormality and a Lagrange multiplier theory for
  constrained optimization, *J. Optim. Theory Appl.* 114 (2002), 287–343, Proposition 2.1, p. 295.
* N. Andréasson, A. Evgrafov and M. Patriksson, *An Introduction to Optimization: Foundations
  and Fundamental Algorithms*, Chalmers University of Technology, 2005, Theorem 5.15, p. 125.
* F. John, Extremum problems with inequalities as subsidiary conditions, in *Studies and Essays
  Presented to R. Courant on his 60th Birthday*, Interscience, New York, 1948, 187–204.
-/

public section

open Set

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

/-- **No strict descent direction at a local minimizer.** Let `x` be a local minimizer of `f` on
the feasible set, with every inactive inequality constraint continuous at `x` and every equality
constraint strictly differentiable at `x`. Adjoining the constraint `f y - f x ≤ 0` to the
inequality constraints (as the index `none` of `Option ι`) gives a system that fails the
Mangasarian–Fromovitz condition at `x`. -/
private theorem _root_.IsLocalMinOn.not_mfcq_option_elim [Finite ι] [Finite κ]
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) :
    ¬ MFCQ (fun o : Option ι ↦ o.elim (fun y ↦ f y - f x) g) h x := by
  rintro ⟨hli, d, hdg, hdh⟩
  have hfd : fderiv ℝ f x d < 0 := by simpa [fderiv_sub_const] using hdg none (by simp)
  -- `d` decreases every active constraint to first order, so it is tangent to the feasible set.
  have hd : d ∈ posTangentConeAt (feasibleSet g h) x :=
    mem_posTangentConeAt_feasibleSet_of_fderiv_lt hx hgc hh hli (fun i hi ↦ hdg (some i) hi) hdh
  have hf : DifferentiableAt ℝ f x := by
    by_contra hnd
    simp [fderiv_zero_of_not_differentiableAt hnd] at hfd
  exact (hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hd).not_gt hfd

/-- **The Fritz John theorem.** Let `x` be a local minimizer of `f` on the feasible set of finitely
many inequality constraints `g i ≤ 0` and equality constraints `h j = 0` in a real Banach space,
with every inactive inequality constraint continuous at `x` and every equality constraint strictly
differentiable at `x`. Then there are `μ₀ ≥ 0`, `μ ≥ 0` and `ν`, not all zero, with
`μ i * g i x = 0` for every `i` and
`μ₀ • fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`. -/
theorem _root_.IsLocalMinOn.exists_fritzJohn [Fintype ι] [Fintype κ]
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) :
    ∃ (μ₀ : ℝ) (μ : ι → ℝ) (ν : κ → ℝ), 0 ≤ μ₀ ∧ 0 ≤ μ ∧ (μ₀, μ, ν) ≠ 0 ∧
      (∀ i, μ i * g i x = 0) ∧
      μ₀ • fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0 := by
  -- The enlarged system fails the Mangasarian–Fromovitz condition, so by its dual form it has a
  -- nonzero relation, nonnegative on the inequality constraints and supported on the active ones.
  have H := hmin.not_mfcq_option_elim hx hgc hh
  rw [mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero] at H
  push Not at H
  obtain ⟨μ, ν, hμ, hμg, hsum, hne⟩ := H
  refine ⟨μ none, fun i ↦ μ (some i), ν, hμ none, fun i ↦ hμ (some i), ?_, fun i ↦ ?_, ?_⟩
  · intro h0
    simp only [Prod.mk_eq_zero] at h0
    refine hne (funext fun o ↦ ?_) h0.2.2
    cases o with
    | none => exact h0.1
    | some i => exact congrFun h0.2.1 i
  · by_cases hi : g i x = 0
    · simp [hi]
    · simp [hμg (some i) hi]
  · simpa [Fintype.sum_option, fderiv_sub_const, add_assoc] using hsum

end TauCeti.NonlinearProgramming
