/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.PoissonEquation.FirstEntrance

/-!
# The Poisson equation of the two-state chain

For the chain `twoStateChain a b` on `Bool`, which moves from `false` to `true` with probability
`a` and back with probability `b`, both nonzero, the first-entrance solution of the Poisson equation
for `f` under the equilibrium law, at the reference state `x`, takes the value
`(f y - f x) / (a + b)` at `y`.
For `a = 1 / 3`, `b = 1 / 2` and `f` the indicator of `false`, this is `-6 / 5` at `true` for the
reference state `false`, and `6 / 5` at `false` for the reference state `true`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {a b : unitInterval}

/-- **The first-entrance solution of the two-state chain.** If both switching probabilities are
nonzero, the solution for `f` at the reference state `x` takes the value `(f y - f x) / (a + b)` at
`y`. -/
theorem poissonSolution_twoStateChain (ha : a ≠ 0) (hb : b ≠ 0) (f : Bool → ℝ) (x y : Bool) :
    (twoStateChain a b).poissonSolution (twoStateEquilibrium a b) f x y =
      (f y - f x) / (a + b) := by
  have := (twoStateChain_isIrreducible_iff a b).mpr ⟨ha, hb⟩
  have ha' : 0 < (a : ℝ) := unitInterval.pos_iff_ne_zero.mpr ha
  have hb' : 0 < (b : ℝ) := unitInterval.pos_iff_ne_zero.mpr hb
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- At the other state the Poisson equation has a single unknown.
  have h := (twoStateChain_invariant_twoStateEquilibrium a b).poissonSolution_sub_integral
    (f := f) .of_finite x y
  rw [integral_fintype .of_finite, integral_fintype .of_finite] at h
  cases x <;> cases y <;> simp only [ne_eq, not_true_eq_false] at hxy <;>
    simp [twoStateEquilibrium_real_false_of_add_ne_zero a b (by positivity)] at h <;>
    field_simp at h ⊢
  · exact mul_left_cancel₀ hb'.ne' (by linear_combination h)
  · exact mul_left_cancel₀ ha'.ne' (by linear_combination h)

end TauCeti.Probability
