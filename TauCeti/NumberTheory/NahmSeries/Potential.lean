/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ExpNeg
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Rogers
public import TauCeti.NumberTheory.NahmSeries.Equations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The Nahm potential

The *Nahm potential* of a real matrix `A` indexed by a finite type `ι` is the function

`V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))` for `s ∈ ℝ^ι`.

For symmetric `A` its critical points in the open positive orthant are the points `s = -log x` for
the solutions `x` of the unsigned Nahm equations `1 - x i = ∏ j, x j ^ A i j`. If `ε` tends to `0`,
then the term of index `n` of the Nahm sum of `A` at `q = exp (-ε)` has size about
`exp ((N π² / 6 - V(ε n)) / ε)`, where `N` is the number of variables.

The dilogarithm term of `V` is convex. So for symmetric `A` the potential exceeds its value at a
critical point `s` at least by the quadratic form `(u - s)ᵀ A (u - s) / 2`. This holds on the whole
closed orthant, not only near `s`, and it shows that the terms of the Nahm sum far from `n = s / ε`
are negligible. The critical value is the sum of the Rogers dilogarithms `R(x i)`.

## Main definitions

* `TauCeti.nahmPotential A`: the Nahm potential of `A`.

## Main results

* `TauCeti.hasLineDerivAt_nahmPotential_single`: the partial derivatives
  `(A s) i + log (1 - exp (-s i))` for symmetric `A`.
* `TauCeti.nahmEq_exp_neg_iff_lineDeriv_eq_zero`: the critical points in the open positive orthant
  are the solutions of the Nahm equations.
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

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {x : ι → ℝ}

/-- The Nahm potential `V(s) = sᵀ A s / 2 + ∑ i, Li₂(exp (-s i))`. For symmetric `A` its critical
points in the open positive orthant are the points `s = -log x` for the solutions `x` of the
unsigned Nahm equations (`TauCeti.nahmEq_exp_neg_iff_lineDeriv_eq_zero`). -/
noncomputable def nahmPotential (A : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  s ⬝ᵥ A *ᵥ s / 2 + ∑ i, dilogExpNeg (s i)

theorem nahmPotential_def (A : Matrix ι ι ℝ) (s : ι → ℝ) :
    nahmPotential A s = s ⬝ᵥ A *ᵥ s / 2 + ∑ i, dilogExpNeg (s i) :=
  (rfl)

@[fun_prop]
theorem continuous_nahmPotential (A : Matrix ι ι ℝ) : Continuous (nahmPotential A) := by
  unfold nahmPotential
  fun_prop

/-- The Nahm potential is invariant under a simultaneous permutation of the rows and columns of `A`
and of the coordinates of `s`. -/
@[simp]
theorem nahmPotential_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) (s : ι → ℝ) :
    nahmPotential (A.submatrix e.symm e.symm) (s ∘ e.symm) = nahmPotential A s := by
  rw [nahmPotential_def, nahmPotential_def, submatrix_mulVec_equiv, Equiv.symm_symm,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, comp_equiv_dotProduct_comp_equiv]
  exact congrArg _ (e.symm.sum_comp fun i ↦ dilogExpNeg (s i))

/-! ### Critical points -/

/-- The Nahm potential of a symmetric matrix along the line through `s` in the direction of the
`i`-th coordinate. -/
theorem nahmPotential_add_smul_single [DecidableEq ι] (hA : A.IsSymm) (s : ι → ℝ) (i : ι)
    (t : ℝ) :
    nahmPotential A (s + t • Pi.single i 1) = nahmPotential A s +
      (t * (A *ᵥ s) i + t ^ 2 * A i i / 2 + (dilogExpNeg (s i + t) - dilogExpNeg (s i))) := by
  have h₁ : Pi.single i 1 ⬝ᵥ A *ᵥ s = (A *ᵥ s) i := single_one_dotProduct _ _
  have h₂ : s ⬝ᵥ A *ᵥ Pi.single i 1 = (A *ᵥ s) i := hA.dotProduct_mulVec_comm.trans h₁
  have h₃ : Pi.single i 1 ⬝ᵥ A *ᵥ Pi.single i (1 : ℝ) = A i i := by
    simp
  have hsum : ∑ j, dilogExpNeg ((s + t • Pi.single i 1 : ι → ℝ) j) =
      ∑ j, dilogExpNeg (s j) + (dilogExpNeg (s i + t) - dilogExpNeg (s i)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  simp only [nahmPotential_def, hsum, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h₁, h₂, h₃]
  ring

/-- The derivative of the Nahm potential of a symmetric matrix along the line through `s` in the
direction of the `i`-th coordinate, where that coordinate is positive. -/
theorem hasDerivAt_nahmPotential_add_smul_single [DecidableEq ι] (hA : A.IsSymm) {s : ι → ℝ}
    {i : ι} {t : ℝ} (ht : 0 < s i + t) :
    HasDerivAt (fun t ↦ nahmPotential A (s + t • Pi.single i 1))
      ((A *ᵥ s) i + t * A i i + Real.log (1 - Real.exp (-(s i + t)))) t := by
  simp only [nahmPotential_add_smul_single hA]
  convert ((((hasDerivAt_id' t).mul_const ((A *ᵥ s) i)).add
    (((hasDerivAt_pow 2 t).mul_const (A i i)).div_const 2)).add
    (((hasDerivAt_dilogExpNeg ht).comp_const_add (s i) t).sub_const
      (dilogExpNeg (s i)))).const_add (nahmPotential A s) using 1
  push_cast
  ring

/-- **The partial derivatives of the Nahm potential.** For symmetric `A` and `s i > 0` the `i`-th
partial derivative of the Nahm potential at `s` is `(A s) i + log (1 - exp (-s i))`. -/
theorem hasLineDerivAt_nahmPotential_single [DecidableEq ι] (hA : A.IsSymm) {s : ι → ℝ} {i : ι}
    (hs : 0 < s i) :
    HasLineDerivAt ℝ (nahmPotential A) ((A *ᵥ s) i + Real.log (1 - Real.exp (-s i))) s
      (Pi.single i 1) := by
  simpa [HasLineDerivAt] using
    hasDerivAt_nahmPotential_add_smul_single hA (t := 0) (by simpa using hs)

/-- **The critical points of the Nahm potential.** For symmetric `A` and `s` in the open positive
orthant, all partial derivatives of the Nahm potential vanish at `s` exactly when `x = exp (-s)`
solves the unsigned Nahm equations. -/
theorem nahmEq_exp_neg_iff_lineDeriv_eq_zero [DecidableEq ι] (hA : A.IsSymm) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) :
    NahmEq A (fun i ↦ Real.exp (-s i)) ↔
      ∀ i, lineDeriv ℝ (nahmPotential A) s (Pi.single i 1) = 0 := by
  simp only [nahmEq_exp_neg_iff, hs, implies_true, true_and,
    (hasLineDerivAt_nahmPotential_single hA (hs _)).lineDeriv]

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
