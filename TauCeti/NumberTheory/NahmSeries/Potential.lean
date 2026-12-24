/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ExpNeg
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Rogers
public import TauCeti.NumberTheory.NahmSeries.Equations

/-!
# The Nahm potential

The *Nahm potential* of a real matrix `A` indexed by a finite type `ι` is the function

`V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))` for `s ∈ ℝ^ι`.

Its critical points in the open positive orthant are the points `s = -log x` for the solutions `x`
of the unsigned Nahm equations `1 - x i = ∏ j, x j ^ A i j`. If `ε` tends to `0`, then the term of
index `n` of the Nahm sum of `A` at `q = exp (-ε)` has size about
`exp ((N π² / 6 - V(ε n)) / ε)`, where `N` is the number of variables.

The dilogarithm term of `V` is convex. So for symmetric `A` the potential exceeds its value at a
critical point `s` at least by the quadratic form `(u - s)ᵀ A (u - s) / 2`. This holds on the whole
closed orthant, not only near `s`, and it shows that the terms of the Nahm sum far from `n = s / ε`
are negligible. The critical value is the sum of the Rogers dilogarithms `R(x i)`.

## Main definitions

* `TauCeti.nahmPotential A`: the Nahm potential of `A`.

## Main results

* `TauCeti.NahmEq.nahmPotential_neg_log`: the critical value `V(-log x) = ∑ i, R(x i)`.
* `TauCeti.NahmEq.sum_rogers_add_le_nahmPotential`: the quadratic lower bound.

## References

* M. Vlasenko, S. Zwegers, *Nahm's conjecture: asymptotic computations and counterexamples*,
  Commun. Number Theory Phys. 5 (2011), Lemma 2.1 and Theorem 2.3.
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A.
-/

public section

open Matrix

namespace TauCeti

open Polylog

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {x : ι → ℝ}

/-- The Nahm potential `V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))`. Its critical points in the open
positive orthant are the points `s = -log x` for the solutions `x` of the unsigned Nahm
equations. -/
noncomputable def nahmPotential (A : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  s ⬝ᵥ A *ᵥ s / 2 + ∑ i, dilogExpNeg (s i)

theorem nahmPotential_def (A : Matrix ι ι ℝ) (s : ι → ℝ) :
    nahmPotential A s = s ⬝ᵥ A *ᵥ s / 2 + ∑ i, dilogExpNeg (s i) :=
  (rfl)

@[fun_prop]
theorem continuous_nahmPotential (A : Matrix ι ι ℝ) : Continuous (nahmPotential A) := by
  unfold nahmPotential
  fun_prop

/-- **The critical value of the Nahm potential.** At `s = -log x`, for a solution `x` of the
unsigned Nahm equations, the Nahm potential is the sum of the Rogers dilogarithms of the
coordinates of `x`. -/
theorem NahmEq.nahmPotential_neg_log (h : NahmEq A x) :
    nahmPotential A (-fun i ↦ Real.log (x i)) = ∑ i, rogers (x i) := by
  rw [nahmPotential_def, mulVec_neg, neg_dotProduct_neg, dotProduct, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (nahmEq_iff_log_one_sub_eq.1 h).2 i, dilogExpNeg_def, Pi.neg_apply, neg_neg,
    Real.exp_log (h.pos i), rogers_def, add_comm]

/-- **The quadratic lower bound for the Nahm potential.** Let `x` solve the unsigned Nahm equations
of a symmetric matrix `A` and let `s = -log x`. Then `V(s) + (u - s)ᵀ A (u - s) / 2 ≤ V(u)` for
every `u` in the closed positive orthant, with the critical value `V(s) = ∑ i, R(x i)`. -/
theorem NahmEq.sum_rogers_add_le_nahmPotential (h : NahmEq A x) (hA : A.IsSymm) {u : ι → ℝ}
    (hu : 0 ≤ u) :
    ∑ i, rogers (x i) + (u + fun i ↦ Real.log (x i)) ⬝ᵥ A *ᵥ (u + fun i ↦ Real.log (x i)) / 2 ≤
      nahmPotential A u := by
  set l : ι → ℝ := fun i ↦ Real.log (x i)
  have hAl (i : ι) : (A *ᵥ l) i = Real.log (1 - x i) := ((nahmEq_iff_log_one_sub_eq.1 h).2 i).symm
  -- The tangent of `t ↦ Li₂(exp (-t))` at `-l i` has the slope `(A l) i`.
  have htan (i : ι) : dilogExpNeg (-l i) + (u + l) i * (A *ᵥ l) i ≤ dilogExpNeg (u i) := by
    have := dilogExpNeg_add_log_mul_sub_le (neg_pos.2 (Real.log_neg (h.pos i) (h.lt_one i))) (hu i)
    rwa [neg_neg, Real.exp_log (h.pos i), ← hAl, sub_neg_eq_add, mul_comm] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ htan i
  rw [Finset.sum_add_distrib] at hsum
  have hdot : ∑ i, (u + l) i * (A *ᵥ l) i = u ⬝ᵥ A *ᵥ l + l ⬝ᵥ A *ᵥ l := by
    rw [← add_dotProduct, dotProduct]
  rw [← h.nahmPotential_neg_log, nahmPotential_def, nahmPotential_def]
  simp only [mulVec_neg, neg_dotProduct_neg, mulVec_add, dotProduct_add, add_dotProduct,
    (hA.dotProduct_mulVec_comm : l ⬝ᵥ A *ᵥ u = _), Pi.neg_apply]
  linarith

end TauCeti
