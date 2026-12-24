/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The modern Hopfield network: energy, update and energy descent

The modern (continuous) Hopfield network of Ramsauer et al. stores finitely many patterns
`X : ι → E` in a real inner product space `E`. At inverse temperature `β` a state `ξ : E` is
moved to the average of the patterns weighted by the softmax of the similarities `⟪X j, ξ⟫`:
`f(ξ) = ∑ j, p j • X j` with `p j = exp (β ⟪X j, ξ⟫) / ∑ k, exp (β ⟪X k, ξ⟫)`. Its energy is
`E(ξ) = -β⁻¹ log ∑ j, exp (β ⟪X j, ξ⟫) + ‖ξ‖² / 2 + β⁻¹ log N + M² / 2`, where `N` is the number
of patterns and `M` the largest pattern norm.

The log-sum-exp term is Tau Ceti's soft maximum `TauCeti.softMaximum` at the vector of
similarities `TauCeti.patternScores X ξ`, and the weights `p j` are its soft weights
`TauCeti.softWeight`, so the update is the gradient of the log-sum-exp term. This file proves:

* `TauCeti.sq_norm_sub_patternRadius_div_two_le_modernEnergy`: the energy is at least
  `(‖ξ‖ - M)² / 2`, in particular nonnegative (`TauCeti.modernEnergy_nonneg`);
* `TauCeti.modernUpdate_mem_convexHull`: the update lies in the convex hull of the patterns;
* `TauCeti.hasFDerivAt_modernEnergy`: for `β ≠ 0` the energy has derivative
  `v ↦ ⟪ξ - f ξ, v⟫`, so the fixed points of the update are exactly the stationary points of the
  energy (`TauCeti.fderiv_modernEnergy_eq_zero_iff`);
* `TauCeti.modernEnergy_modernUpdate_add_le`: for `β > 0` one update lowers the energy by at
  least `‖f ξ - ξ‖² / 2`.

The descent inequality comes from the tangent-plane bound for the convex log-sum-exp term
(`TauCeti.sum_softWeight_mul_sub_le_softMaximum_sub`, Jensen's inequality for `exp`), with no
smoothness bound on the energy: the energy need not have a `1`-Lipschitz gradient, so this is not
an instance of the sufficient decrease of a gradient step.

## References

* H. Ramsauer et al., *Hopfield Networks is All You Need*, ICLR 2021, arXiv:2008.02217v3:
  eqs. (1)–(3) (energy and update), Lemma A1 (the lower bound), eqs. (36)–(40) (the update as
  the gradient of log-sum-exp) and Theorem A1 with eq. (50) (`E(f ξ) ≤ E(ξ)`, by the
  concave–convex procedure), without the quadratic gain `‖f ξ - ξ‖² / 2`.
* Earlier Lean results: B. Cassie's modern-hopfield-lean proves `E(f ξ) ≤ E(ξ)` in coordinates
  (`energy_descent`), for `β > 0` and at least one pattern; or4nge19's SpinGlass proves the
  derivative and the convexity of log-sum-exp (`hasFDerivAt_logSumExp`,
  `convexOn_log_sum_exp`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

open ContinuousLinearMap

namespace TauCeti

variable {ι E : Type*}

/-! ### The pattern radius -/

section Radius

variable [NormedAddCommGroup E] (X : ι → E)

/-- The pattern radius is the largest norm of a pattern, and `0` when there are no patterns. -/
def patternRadius : ℝ :=
  ⨆ j, ‖X j‖

lemma patternRadius_def : patternRadius X = ⨆ j, ‖X j‖ := (rfl)

/-- Every pattern has norm at most the pattern radius. -/
lemma norm_le_patternRadius [Finite ι] (j : ι) : ‖X j‖ ≤ patternRadius X := by
  rw [patternRadius_def]
  exact le_ciSup (Set.finite_range fun j ↦ ‖X j‖).bddAbove j

/-- The pattern radius is nonnegative. -/
lemma patternRadius_nonneg : 0 ≤ patternRadius X := by
  rw [patternRadius_def]
  exact Real.iSup_nonneg fun j ↦ norm_nonneg (X j)

/-- The pattern radius is at most every nonnegative bound on the pattern norms. -/
lemma patternRadius_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, ‖X j‖ ≤ M) : patternRadius X ≤ M := by
  rw [patternRadius_def]
  exact Real.iSup_le h hM

/-- With no patterns the pattern radius is `0`. -/
@[simp] lemma patternRadius_of_isEmpty [IsEmpty ι] : patternRadius X = 0 := by
  rw [patternRadius_def]
  exact Real.iSup_of_isEmpty _

end Radius

/-! ### The similarity scores -/

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Scores

variable (X : ι → E)

/-- The similarities `⟪X j, ξ⟫` of a state `ξ` with the patterns `X j`, as a continuous linear
map from states to the Euclidean space of score vectors. -/
def patternScores : E →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ innerSL ℝ (X j))

/-- The `j`-th score of `ξ` is its inner product with the `j`-th pattern. -/
@[simp] lemma patternScores_apply (ξ : E) (j : ι) : patternScores X ξ j = ⟪X j, ξ⟫ := by
  simp [patternScores]

end Scores

/-! ### Energy and update -/

variable [Fintype ι] (X : ι → E) (β : ℝ)

/-- The energy of the modern Hopfield network with patterns `X` at inverse temperature `β`:
`-β⁻¹ log ∑ j, exp (β ⟪X j, ξ⟫) + ‖ξ‖² / 2 + β⁻¹ log N + M² / 2`, with `N` the number of
patterns and `M` the pattern radius. The log-sum-exp term is written with the soft maximum. -/
def modernEnergy (ξ : E) : ℝ :=
  -softMaximum β (patternScores X ξ) + ‖ξ‖ ^ 2 / 2 + Real.log (Fintype.card ι) / β +
    patternRadius X ^ 2 / 2

/-- The update of the modern Hopfield network: the average of the patterns weighted by the
softmax at inverse temperature `β` of their similarities with the state. -/
def modernUpdate (ξ : E) : E :=
  ∑ j, softWeight β (patternScores X ξ) j • X j

lemma modernEnergy_def (ξ : E) :
    modernEnergy X β ξ = -softMaximum β (patternScores X ξ) + ‖ξ‖ ^ 2 / 2 +
      Real.log (Fintype.card ι) / β + patternRadius X ^ 2 / 2 := (rfl)

lemma modernUpdate_def (ξ : E) :
    modernUpdate X β ξ = ∑ j, softWeight β (patternScores X ξ) j • X j := (rfl)

/-- The log-sum-exp term of the energy in terms of the similarities. -/
lemma softMaximum_patternScores (ξ : E) :
    softMaximum β (patternScores X ξ) = Real.log (∑ j, Real.exp (β * ⟪X j, ξ⟫)) / β := by
  simp [softMaximum_def, expPartition_def]

/-- The weight of the `j`-th pattern in the update: the softmax of the scaled similarities. -/
lemma softWeight_patternScores (ξ : E) (j : ι) :
    softWeight β (patternScores X ξ) j =
      Real.exp (β * ⟪X j, ξ⟫) / ∑ k, Real.exp (β * ⟪X k, ξ⟫) := by
  simp [softWeight_def, expPartition_def]

/-- With no patterns the update is `0`. -/
@[simp] lemma modernUpdate_of_isEmpty [IsEmpty ι] (ξ : E) : modernUpdate X β ξ = 0 := by
  simp [modernUpdate_def]

/-- With at least one pattern the update lies in the convex hull of the patterns. -/
lemma modernUpdate_mem_convexHull [Nonempty ι] (ξ : E) :
    modernUpdate X β ξ ∈ convexHull ℝ (Set.range X) :=
  (convex_convexHull ℝ _).sum_mem (fun j _ ↦ softWeight_nonneg _ _ j) (sum_softWeight _ _)
    fun j _ ↦ subset_convexHull ℝ _ (Set.mem_range_self j)

/-! ### The lower bound -/

/-- The log-sum-exp term of the energy is at most `M ‖ξ‖ + β⁻¹ log N`, with `M` the pattern
radius and `N` the number of patterns. This holds for every `β`: at `β = 0` and with no patterns
both log-sum-exp terms are `0`. -/
lemma softMaximum_patternScores_le (ξ : E) :
    softMaximum β (patternScores X ξ) ≤
      patternRadius X * ‖ξ‖ + Real.log (Fintype.card ι) / β := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  rcases eq_or_ne β 0 with rfl | hβ
  · simpa using mul_nonneg (patternRadius_nonneg X) (norm_nonneg ξ)
  refine (softMaximum_le_sup'_add_log_card_div hβ _).trans (add_le_add_left ?_ _)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  rw [patternScores_apply]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_patternRadius X j) (norm_nonneg ξ))

/-- The energy is at least `(‖ξ‖ - M)² / 2`, with `M` the pattern radius. -/
theorem sq_norm_sub_patternRadius_div_two_le_modernEnergy (ξ : E) :
    (‖ξ‖ - patternRadius X) ^ 2 / 2 ≤ modernEnergy X β ξ := by
  have h := softMaximum_patternScores_le X β ξ
  rw [modernEnergy_def]
  linarith only [h]

/-- The energy is nonnegative. -/
theorem modernEnergy_nonneg (ξ : E) : 0 ≤ modernEnergy X β ξ :=
  (div_nonneg (sq_nonneg _) zero_le_two).trans
    (sq_norm_sub_patternRadius_div_two_le_modernEnergy X β ξ)

/-! ### The derivative of the energy -/

/-- For `β ≠ 0` the energy has derivative `v ↦ ⟪ξ - f ξ, v⟫` at `ξ`, with `f` the update. -/
theorem hasFDerivAt_modernEnergy {β : ℝ} (hβ : β ≠ 0) (ξ : E) :
    HasFDerivAt (modernEnergy X β) (innerSL ℝ (ξ - modernUpdate X β ξ)) ξ := by
  have hs := (hasFDerivAt_softMaximum hβ (patternScores X ξ)).comp ξ
    (patternScores X).hasFDerivAt
  have hn := ((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h := ((hs.neg.add hn).add_const (Real.log (Fintype.card ι) / β)).add_const
    (patternRadius X ^ 2 / 2)
  rw [funext (modernEnergy_def X β)]
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun η ↦ ?_)
  · ext v
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      PiLp.proj_apply, patternScores_apply, smul_eq_mul, coe_innerSL_apply, modernUpdate_def,
      map_sub, map_sum, map_smul, sub_apply, two_smul, smul_add]
    ring
  · simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
    ring

/-- For `β ≠ 0` the derivative of the energy at `ξ` is `v ↦ ⟪ξ - f ξ, v⟫`. -/
theorem fderiv_modernEnergy {β : ℝ} (hβ : β ≠ 0) (ξ : E) :
    fderiv ℝ (modernEnergy X β) ξ = innerSL ℝ (ξ - modernUpdate X β ξ) :=
  (hasFDerivAt_modernEnergy X hβ ξ).fderiv

/-- For `β ≠ 0` the stationary points of the energy are exactly the fixed points of the update. -/
theorem fderiv_modernEnergy_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (ξ : E) :
    fderiv ℝ (modernEnergy X β) ξ = 0 ↔ modernUpdate X β ξ = ξ := by
  rw [fderiv_modernEnergy X hβ, ← norm_eq_zero, innerSL_apply_norm, norm_eq_zero, sub_eq_zero,
    eq_comm]

/-! ### Energy descent -/

/-- For `β > 0` the log-sum-exp term lies above its tangent hyperplane at `ξ`, whose slope is the
update: `⟪f ξ, η - ξ⟫` is at most the increment of the log-sum-exp term from `ξ` to `η`. -/
theorem inner_modernUpdate_sub_le_softMaximum_sub {β : ℝ} (hβ : 0 < β) (ξ η : E) :
    ⟪modernUpdate X β ξ, η - ξ⟫ ≤
      softMaximum β (patternScores X η) - softMaximum β (patternScores X ξ) := by
  have h := sum_softWeight_mul_sub_le_softMaximum_sub hβ (patternScores X ξ) (patternScores X η)
  simp only [patternScores_apply, ← inner_sub_right] at h
  simpa only [modernUpdate_def, sum_inner, real_inner_smul_left] using h

/-- **Energy descent.** For `β > 0` one update lowers the energy by at least half the squared
length of the step: `E (f ξ) + ‖f ξ - ξ‖² / 2 ≤ E ξ`. -/
theorem modernEnergy_modernUpdate_add_le {β : ℝ} (hβ : 0 < β) (ξ : E) :
    modernEnergy X β (modernUpdate X β ξ) + ‖modernUpdate X β ξ - ξ‖ ^ 2 / 2 ≤
      modernEnergy X β ξ := by
  have h := inner_modernUpdate_sub_le_softMaximum_sub X hβ ξ (modernUpdate X β ξ)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [modernEnergy_def, modernEnergy_def, norm_sub_sq_real]
  linarith only [h]

/-- For `β > 0` the update does not increase the energy. -/
theorem modernEnergy_modernUpdate_le {β : ℝ} (hβ : 0 < β) (ξ : E) :
    modernEnergy X β (modernUpdate X β ξ) ≤ modernEnergy X β ξ :=
  le_of_add_le_of_nonneg_left (modernEnergy_modernUpdate_add_le X hβ ξ)
    (div_nonneg (sq_nonneg _) zero_le_two)

end TauCeti
