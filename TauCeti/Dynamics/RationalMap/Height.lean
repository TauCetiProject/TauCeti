/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.Projectivization
public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.NumberTheory.Height.ProjectiveForms

/-!
# Heights and rational maps of the projective line

Let `K` be a field with an admissible family of absolute values (`Height.AdmissibleAbsValues`),
such as a number field, so that points of `ℙ¹(K)` have a logarithmic height
`h = Projectivization.logHeight`. A rational self-map `f` of `ℙ¹` over `K` of degree `d` changes
heights by the factor `d` up to a bounded error:

`|h (f P) - d * h P| ≤ C` for all `P ∈ ℙ¹(K)`.

For a homogeneous lift `F` of `f` the upper bound `h (F x) ≤ d * h x + C₁` is Mathlib's
`Height.logHeight_eval_le`. The lower bound comes from the resultant: the forms of `F` generate
`X_k ^ (2 d - 1)` with coefficients `q` homogeneous of degree `d - 1`
(`TauCeti.HomogeneousLift.exists_sum_mul_forms_eq_X_pow`), and Mathlib's
`Height.logHeight_eval_ge` turns this into `d * h x - C₂ ≤ h (F x)`, with `C₂` explicit in `q`.

## Main results

* `TauCeti.HomogeneousLift.exists_forall_le_logHeight_eval`: the lower height bound for the
  values of a homogeneous lift, with an explicit constant built from forms `q` with
  `∑ⱼ qₖⱼ Fⱼ = X_k ^ (2 d - 1)`.
* `TauCeti.HomogeneousLift.zeroLocus_span_range_forms_subset`: the forms of a lift have no common
  zero over an algebraic closure of `K` other than the origin.
* `TauCeti.HomogeneousLift.exists_abs_logHeight_eval_sub_le`: `h (F x) = d * h x + O(1)`.
* `TauCeti.RationalMap.exists_abs_logHeight_toEnd_sub_le`: `h (f P) = deg f * h P + O(1)`.

## References

* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*, Compositio
  Math. 89 (1993), Theorem 1.1.
* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §4.1,
  Theorem 12.
-/

public section

open Height MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {K : Type*} [Field K] {d : ℕ}

namespace HomogeneousLift

/-- The forms of a homogeneous lift have no common zero over an algebraic closure of `K` other
than the origin; in degree zero they have no common zero at all. -/
theorem zeroLocus_span_range_forms_subset (F : HomogeneousLift K d) :
    zeroLocus (AlgebraicClosure K) (Ideal.span (Set.range F.forms)) ⊆ {0} := by
  obtain ⟨q, -, hq⟩ := F.exists_sum_mul_forms_eq_X_pow
  intro y hy
  have hF (j : Fin 2) : aeval y (F.forms j) = 0 := hy _ (Ideal.subset_span ⟨j, rfl⟩)
  funext k
  have h := congrArg (aeval y) (hq k)
  simp only [map_sum, map_mul, hF, mul_zero, Finset.sum_const_zero, map_pow, aeval_X] at h
  exact eq_zero_of_pow_eq_zero h.symm

variable [AdmissibleAbsValues K]

/-- **Lower height bound for a lift**: for a homogeneous lift `F` of degree `d` there are binary
forms `q` of degree `d - 1` with `∑ⱼ qₖⱼ Fⱼ = X_k ^ (2 d - 1)` for each `k` (for `d ≥ 1`, the
resultant certificate divided by the resultant) such that
`d * h x - log (2 ^ totalWeight K * max (mulHeightBound q) 1) ≤ h (F x)` for every `x ∈ K²`. -/
theorem exists_forall_le_logHeight_eval (F : HomogeneousLift K d) :
    ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K, (∀ a, (q a).IsHomogeneous (d - 1)) ∧
      (∀ k, ∑ j, q (k, j) * F.forms j = X k ^ (d - 1 + d)) ∧
      ∀ x : Fin 2 → K,
        -Real.log (2 ^ totalWeight K * max (mulHeightBound q) 1) + d * logHeight x ≤
          logHeight (F.eval x) := by
  obtain ⟨q, hq, hsum⟩ := F.exists_sum_mul_forms_eq_X_pow
  refine ⟨q, hq, hsum, fun x ↦ ?_⟩
  have h (k : Fin 2) :
      ∑ j, (q (k, j)).eval x * (F.forms j).eval x = x k ^ (d - 1 + d) := by
    simpa using congrArg (MvPolynomial.eval x) (hsum k)
  rw [show F.eval x = fun i ↦ (F.forms i).eval x from funext (F.eval_apply x)]
  simpa using Height.logHeight_eval_ge hq F.forms h

/-- **A homogeneous lift of degree `d` multiplies heights by `d` up to a bounded error**:
`|h (F x) - d * h x| ≤ C` for all `x ∈ K²`. -/
theorem exists_abs_logHeight_eval_sub_le (F : HomogeneousLift K d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin 2 → K, |logHeight (F.eval x) - d * logHeight x| ≤ C := by
  obtain ⟨C, hC, h⟩ := Height.exists_abs_logHeight_eval_sub_le ∅ (by simp) F.forms
    F.isHomogeneous_forms (by simpa using fun _ ↦ F.zeroLocus_span_range_forms_subset)
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [show F.eval x = fun i ↦ (F.forms i).eval x from funext (F.eval_apply x)]
  exact h x (by simp)

end HomogeneousLift

namespace RationalMap

variable [AdmissibleAbsValues K]

/-- **`h (f P) = deg f * h P + O(1)`**: a rational map of degree `d` multiplies the height of
points of `ℙ¹(K)` by `d` up to a uniformly bounded error. In degree zero `f` is constant and the
statement says that `h (f P)` is bounded. -/
theorem exists_abs_logHeight_toEnd_sub_le (f : RationalMap K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℙ K (Fin 2 → K),
      |(toEnd f P).logHeight - f.degree * P.logHeight| ≤ C := by
  induction f with | mk d F =>
  obtain ⟨C, hC, h⟩ := F.exists_abs_logHeight_eval_sub_le
  refine ⟨C, hC, fun P ↦ ?_⟩
  induction P using Projectivization.ind with | h x hx =>
  rw [toEnd_mk, Projectivization.logHeight_mk, Projectivization.logHeight_mk, degree_mk]
  exact h x

end RationalMap

end TauCeti
