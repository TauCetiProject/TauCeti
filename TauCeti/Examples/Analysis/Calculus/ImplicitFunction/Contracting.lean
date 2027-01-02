/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Checks for the derivative of a parametrized fixed point

These examples evaluate the formula `w′ = (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` of
`TauCeti.hasFDerivAt_fixedPointMap` on families whose fixed points are known in closed form.
The affine case `Φ (r, v) = r + T v`, where the formula gives the resolvent `(1 - T)⁻¹`, is
`TauCeti.hasFDerivAt_fixedPointMap_inverse`.

* On `ℝ`, if the slices `w ↦ r * w + l` are contractions (for instance if `|r| < 1`), the fixed
  point of `Φ (l, w) = r * w + l` is `l / (1 - r)`, and its derivative with respect to `l` is
  `1 / (1 - r)`; for `r = 1 / 2, -2 / 3, 0` this is `2, 3 / 5, 1`.
* Policy evaluation of a Markov decision process with two states, discount `γ = 1 / 2` and
  transition matrix `P = !![1/2, 1/2; 1, 0]`, in the sup norm: the value of the policy depends on
  the reward through the resolvent `(1 - γ P)⁻¹ = !![8/5, 2/5; 4/5, 6/5]`, whose norm is
  `2 = 1 / (1 - γ)`. So the bound `‖w′‖ ≤ ‖∂₁Φ‖ / (1 - q)` of
  `TauCeti.norm_fderiv_fixedPointMap_le` is attained.
* For `q = 0` every slice is constant, the fixed point is `Φ (t, x)` for any `x`, and the formula
  reduces to `w′ = ∂₁Φ`.
* The contraction hypothesis cannot be dropped: the slices of `Φ (l, w) = w + l` are isometries,
  have no fixed point for `l ≠ 0`, and `1 - ∂₂Φ = 0` is not invertible.

The formula checked here is equation (4), proved as Theorem A.1, (24), of Grazzi, Franceschi,
Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218).
There the weight is the first variable of `Φ` and the parameter the second, so `∂₁` and `∂₂` are
exchanged. Lemma 2.2 of the paper is the invertibility of `1 - ∂₂Φ` and the bound `1 / (1 - q)` on
the norm of its inverse.
-/

public section

open scoped NNReal
open ContinuousLinearMap TauCeti

namespace TauCeti.Examples.FixedPointHypergradient

/-! ### A scalar affine family -/

section Scalar

/-- The scalar family `Φ (l, w) = r * w + l` is the affine family with `T = r • 1`. -/
theorem mul_add_eq_add_smul_one (r l w : ℝ) :
    r * w + l = l + (r • (1 : ℝ →L[ℝ] ℝ)) w := by
  simp [add_comm]

/-- The linearized residual `1 - r • 1` of the scalar family is `(1 - r) • id`. -/
theorem one_sub_smul_one_eq_smul_id (r : ℝ) :
    (1 : ℝ →L[ℝ] ℝ) - r • 1 = (1 - r) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp

/-- For `|r| < 1` the slices of `Φ (l, w) = r * w + l` are contractions. -/
example {r : ℝ} (hr : |r| < 1) (l : ℝ) : ContractingWith ‖r‖₊ fun w : ℝ ↦ r * w + l := by
  have hr' : ‖r‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    simpa using hr
  have h := contractingWith_of_apply_eq_add (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (T := r • (1 : ℝ →L[ℝ] ℝ)) (fun l w ↦ mul_add_eq_add_smul_one r l w)
    (by simpa [nnNorm_smul] using hr') l
  simpa [nnNorm_smul] using h

/-- If one slice `w ↦ r * w + l` is a contraction, then `r ≠ 1`. -/
theorem one_sub_ne_zero_of_contractingWith_mul_add {r l : ℝ} {q : ℝ≥0}
    (hc : ContractingWith q fun w : ℝ ↦ r * w + l) : 1 - r ≠ 0 := by
  have h := isInvertible_one_sub_of_apply_eq_add (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (fun l w ↦ mul_add_eq_add_smul_one r l w) (r₀ := l) hc
  rwa [one_sub_smul_one_eq_smul_id, isInvertible_smul_id_iff] at h

variable {r : ℝ} {q : ℝ≥0} (hc : ∀ l, ContractingWith q fun w : ℝ ↦ r * w + l)
include hc

/-- If the slices `w ↦ r * w + l` are contractions, the fixed point of `w ↦ r * w + l` is
`l / (1 - r)`. -/
example (l : ℝ) : fixedPointMap (fun p : ℝ × ℝ ↦ r * p.2 + p.1) hc l = l / (1 - r) := by
  rw [fixedPointMap_eq_inverse_apply (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (fun l w ↦ mul_add_eq_add_smul_one r l w) hc, one_sub_smul_one_eq_smul_id, inverse_smul,
    inverse_id, smul_apply, id_apply, smul_eq_mul, div_eq_inv_mul]

/-- If the slices `w ↦ r * w + l` are contractions, the formula of
`TauCeti.hasFDerivAt_fixedPointMap` gives the derivative `1 / (1 - r)` of the fixed point
`l / (1 - r)` with respect to `l`. -/
theorem hasDerivAt_fixedPointMap_mul_add (l : ℝ) :
    HasDerivAt (fixedPointMap (fun p : ℝ × ℝ ↦ r * p.2 + p.1) hc) (1 - r)⁻¹ l := by
  have h := (hasFDerivAt_fixedPointMap_inverse (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (fun l w ↦ mul_add_eq_add_smul_one r l w) hc l).hasDerivAt
  rwa [one_sub_smul_one_eq_smul_id, inverse_smul, inverse_id, smul_apply, id_apply, smul_eq_mul,
    mul_one] at h

example (hc : ∀ l, ContractingWith q fun w : ℝ ↦ 1 / 2 * w + l) (l : ℝ) :
    HasDerivAt (fixedPointMap (fun p : ℝ × ℝ ↦ 1 / 2 * p.2 + p.1) hc) 2 l := by
  convert hasDerivAt_fixedPointMap_mul_add hc l using 1
  norm_num

example (hc : ∀ l, ContractingWith q fun w : ℝ ↦ -2 / 3 * w + l) (l : ℝ) :
    HasDerivAt (fixedPointMap (fun p : ℝ × ℝ ↦ -2 / 3 * p.2 + p.1) hc) (3 / 5) l := by
  convert hasDerivAt_fixedPointMap_mul_add hc l using 1
  norm_num

example (hc : ∀ l, ContractingWith q fun w : ℝ ↦ 0 * w + l) (l : ℝ) :
    HasDerivAt (fixedPointMap (fun p : ℝ × ℝ ↦ 0 * p.2 + p.1) hc) 1 l := by
  convert hasDerivAt_fixedPointMap_mul_add hc l using 1
  norm_num

end Scalar

/-! ### Policy evaluation -/

section PolicyEvaluation

open Matrix
open scoped Matrix.Norms.Operator

/-- The discounted transition operator `v ↦ γ P v` of the policy with discount `γ = 1 / 2` and
transition matrix `P = !![1/2, 1/2; 1, 0]`, as a continuous linear map in the sup norm. -/
noncomputable def discountedTransition : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ((1 / 2 : ℝ) • !![1 / 2, 1 / 2; 1, 0]).mulVecCLM

/-- The discounted transition operator applies the matrix `γ P` to a value function. -/
@[simp]
theorem discountedTransition_apply (v : Fin 2 → ℝ) :
    discountedTransition v = ((1 / 2 : ℝ) • !![1 / 2, 1 / 2; 1, 0]) *ᵥ v := by
  rw [discountedTransition, mulVecCLM_apply]

/-- The resolvent `(1 - γ P)⁻¹ = !![8/5, 2/5; 4/5, 6/5]`, as a continuous linear map. -/
noncomputable def resolvent : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  !![8 / 5, 2 / 5; 4 / 5, 6 / 5].mulVecCLM

/-- The resolvent applies the matrix `!![8/5, 2/5; 4/5, 6/5]` to a reward. -/
@[simp]
theorem resolvent_apply (v : Fin 2 → ℝ) :
    resolvent v = !![8 / 5, 2 / 5; 4 / 5, 6 / 5] *ᵥ v := by
  rw [resolvent, mulVecCLM_apply]

/-- In the sup norm, `γ P` has norm `γ = 1 / 2`, since `P` is a stochastic matrix. -/
@[simp]
theorem nnNorm_discountedTransition : ‖discountedTransition‖₊ = 1 / 2 := by
  rw [discountedTransition, ← linfty_opNNNorm_toMatrix, toLinearMap_mulVecCLM,
    toMatrix'_mulVecLin, linfty_opNNNorm_def]
  simp [Fin.univ_succ]
  norm_num

/-- The resolvent `(1 - γ P)⁻¹` is `!![8/5, 2/5; 4/5, 6/5]`. -/
@[simp]
theorem inverse_one_sub_discountedTransition : (1 - discountedTransition).inverse = resolvent := by
  have h : (1 - discountedTransition) ∘L resolvent = 1 := by
    ext v i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring
  exact inverse_eq h (comp_eq_one_comm.mp h)

/-- In the sup norm, the resolvent `(1 - γ P)⁻¹` has norm `2 = 1 / (1 - γ)`. -/
@[simp]
theorem norm_resolvent : ‖resolvent‖ = 2 := by
  rw [resolvent, ← linfty_opNorm_toMatrix, toLinearMap_mulVecCLM, toMatrix'_mulVecLin,
    linfty_opNorm_def]
  simp [Fin.univ_succ]
  norm_num

variable {Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}
  (hΦ : ∀ r v, Φ (r, v) = r + ((1 / 2 : ℝ) • !![1 / 2, 1 / 2; 1, 0]) *ᵥ v)
include hΦ

/-- The policy evaluation operator is the affine family `Φ (r, v) = r + γ P v`. -/
theorem apply_eq_add_discountedTransition (r v : Fin 2 → ℝ) :
    Φ (r, v) = r + discountedTransition v := by
  rw [hΦ, discountedTransition_apply]

/-- The policy evaluation operator `v ↦ r + γ P v` is a contraction with constant `γ = 1 / 2`. -/
example (r : Fin 2 → ℝ) : ContractingWith (1 / 2) fun v ↦ Φ (r, v) := by
  simpa only [nnNorm_discountedTransition] using
    contractingWith_of_apply_eq_add (apply_eq_add_discountedTransition hΦ)
      (by rw [nnNorm_discountedTransition]; norm_num) r

variable {q : ℝ≥0} (hc : ∀ r, ContractingWith q fun v ↦ Φ (r, v))
include hc

/-- The value of the policy with reward `r` is `(1 - γ P)⁻¹ r`. -/
example (r : Fin 2 → ℝ) : fixedPointMap Φ hc r = !![8 / 5, 2 / 5; 4 / 5, 6 / 5] *ᵥ r := by
  rw [fixedPointMap_eq_inverse_apply (apply_eq_add_discountedTransition hΦ) hc,
    inverse_one_sub_discountedTransition, resolvent_apply]

/-- The derivative of the value of the policy with respect to the reward is the resolvent
`(1 - γ P)⁻¹ = !![8/5, 2/5; 4/5, 6/5]`. -/
theorem hasFDerivAt_fixedPointMap_resolvent (r : Fin 2 → ℝ) :
    HasFDerivAt (fixedPointMap Φ hc) resolvent r := by
  simpa only [inverse_one_sub_discountedTransition] using
    hasFDerivAt_fixedPointMap_inverse (apply_eq_add_discountedTransition hΦ) hc r

/-- With the contraction constant `q = γ = 1 / 2`, the bound `‖w′‖ ≤ ‖∂₁Φ‖ / (1 - q)` of
`TauCeti.norm_fderiv_fixedPointMap_le` is an equality: both sides are `2`. -/
example (hc : ∀ r, ContractingWith (1 / 2) fun v ↦ Φ (r, v)) (r : Fin 2 → ℝ) :
    ‖fderiv ℝ (fixedPointMap Φ hc) r‖ =
      ‖fderiv ℝ Φ (r, fixedPointMap Φ hc r) ∘L .inl ℝ _ _‖ / (1 - ((1 / 2 : ℝ≥0) : ℝ)) := by
  rw [(hasFDerivAt_fixedPointMap_resolvent hΦ hc r).fderiv, norm_resolvent,
    fderiv_comp_inl_of_apply_eq_add (apply_eq_add_discountedTransition hΦ), norm_id]
  norm_num

end PolicyEvaluation

/-! ### Constant slices -/

section ConstantSlices

variable {𝕜 P X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {Φ : P × X → X}
  (hc : ∀ t, ContractingWith 0 fun x ↦ Φ (t, x))

/-- For `q = 0` the fixed point is the value of the slice at any point. -/
example (t : P) (x : X) : fixedPointMap Φ hc t = Φ (t, x) :=
  fixedPointMap_eq_apply_of_contractingWith_zero hc t x

/-- For `q = 0` the formula of `TauCeti.hasFDerivAt_fixedPointMap` reduces to `w′ = ∂₁Φ`. -/
example (t : P) :
    fderiv 𝕜 (fixedPointMap Φ hc) t = fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X :=
  fderiv_fixedPointMap_of_contractingWith_zero hc t

end ConstantSlices

/-! ### The contraction hypothesis cannot be dropped -/

section Translation

/-- The slices of `Φ (l, w) = w + l` are isometries, hence `1`-Lipschitz. -/
example (l : ℝ) : LipschitzWith 1 fun w : ℝ ↦ w + l :=
  (isometry_add_right l).lipschitzWith

/-- For `l ≠ 0` the slice `w ↦ w + l` has no fixed point, so it is not a contraction for any
constant. -/
example {l : ℝ} (hl : l ≠ 0) :
    Function.fixedPoints (fun w : ℝ ↦ w + l) = ∅ ∧
      ∀ q : ℝ≥0, ¬ContractingWith q fun w : ℝ ↦ w + l := by
  have h : Function.fixedPoints (fun w : ℝ ↦ w + l) = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hw ↦ hl (by simpa using (Function.mem_fixedPoints.mp hw).eq)
  refine ⟨h, fun q hc ↦ ?_⟩
  have hmem := Function.mem_fixedPoints.mpr hc.fixedPoint_isFixedPt
  simp [h] at hmem

/-- For `Φ (l, w) = w + l`, the linearized residual `1 - ∂₂Φ` is `0`, which is not invertible. -/
example (l w : ℝ) :
    ¬(1 - spatialFDeriv (𝕜 := ℝ) (fun p : ℝ × ℝ ↦ p.2 + p.1) w l).IsInvertible := by
  rw [spatialFDeriv_of_apply_eq_add (T := 1) (fun l w ↦ by simp [add_comm]), sub_self]
  exact fun h ↦ not_subsingleton ℝ (isInvertible_zero_iff.mp h).1

end Translation

end TauCeti.Examples.FixedPointHypergradient
