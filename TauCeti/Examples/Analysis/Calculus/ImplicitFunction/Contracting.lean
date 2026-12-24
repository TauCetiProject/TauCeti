/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting

/-!
# Checks for the derivative of a parametrized fixed point

These examples evaluate the formula `w′ = (1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` of
`TauCeti.hasFDerivAt_fixedPointMap` on families whose fixed points are known in closed form.

* For an affine family `Φ (r, v) = r + T v` with contracting slices, the fixed point is
  `(1 - T)⁻¹ r` and the formula gives the resolvent `(1 - T)⁻¹` as its derivative.
* On `ℝ`, `Φ (l, w) = r * w + l` has fixed point `l / (1 - r)` and derivative `1 / (1 - r)`;
  for `r = 1 / 2, -2 / 3, 0` this is `2, 3 / 5, 1`.
* Policy evaluation of a Markov decision process with two states, discount `γ = 1 / 2` and
  transition matrix `P = !![1/2, 1/2; 1, 0]`, in the sup norm: the value of the policy depends on
  the reward through the resolvent `(1 - γ P)⁻¹ = !![8/5, 2/5; 4/5, 6/5]`, whose norm is
  `2 = 1 / (1 - γ)`. So the bound `‖w′‖ ≤ ‖∂₁Φ‖ / (1 - q)` of
  `TauCeti.norm_fderiv_fixedPointMap_le` is attained.
* For `q = 0` every slice is constant, the fixed point is `Φ (t, x)` for any `x`, and the formula
  reduces to `w′ = ∂₁Φ`.
* The contraction hypothesis cannot be dropped: the slices of `Φ (l, w) = w + l` are isometries,
  have no fixed point for `l ≠ 0`, and `1 - ∂₂Φ = 0` is not invertible.

The formula checked here is Lemma 2.2 of Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218).
-/

public section

open scoped NNReal
open ContinuousLinearMap TauCeti

namespace TauCeti.Examples.FixedPointHypergradient

/-! ### Affine families -/

section Affine

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {T : X →L[𝕜] X} {Φ : X × X → X}

/-- The joint derivative of the affine family `Φ (r, v) = r + T v`. -/
theorem hasFDerivAt_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (p : X × X) :
    HasFDerivAt Φ (fst 𝕜 X X + T ∘L snd 𝕜 X X) p := by
  have h : Φ = fun p ↦ p.1 + T p.2 := funext fun p ↦ hΦ p.1 p.2
  subst h
  exact (hasFDerivAt_fst).add (T.hasFDerivAt.comp p hasFDerivAt_snd)

/-- The derivative of the affine family `Φ (r, v) = r + T v` in the weights is `T`. -/
theorem spatialFDeriv_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (r v : X) :
    spatialFDeriv (𝕜 := 𝕜) Φ v r = T := by
  rw [spatialFDeriv_def, (hasFDerivAt_of_apply_eq_add hΦ (r, v)).fderiv]
  ext x
  simp

/-- The derivative of the affine family `Φ (r, v) = r + T v` in the parameter is the identity. -/
theorem fderiv_comp_inl_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (r v : X) :
    fderiv 𝕜 Φ (r, v) ∘L inl 𝕜 X X = .id 𝕜 X := by
  rw [(hasFDerivAt_of_apply_eq_add hΦ (r, v)).fderiv]
  ext x
  simp

/-- If `‖T‖₊ < 1`, the slices of `Φ (r, v) = r + T v` are contractions with constant `‖T‖₊`. -/
theorem contractingWith_of_apply_eq_add (hΦ : ∀ r v, Φ (r, v) = r + T v) (hT : ‖T‖₊ < 1)
    (r : X) : ContractingWith ‖T‖₊ fun v ↦ Φ (r, v) := by
  refine ⟨hT, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [hΦ, dist_eq_norm, coe_nnNorm]
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact T.le_opNorm _

variable [CompleteSpace X] {q : ℝ≥0} (hΦ : ∀ r v, Φ (r, v) = r + T v)
  (hc : ∀ r, ContractingWith q fun v ↦ Φ (r, v))
include hΦ hc

/-- If the slices of `Φ (r, v) = r + T v` are contractions, then `1 - T` is invertible. -/
theorem isInvertible_one_sub_of_apply_eq_add : (1 - T).IsInvertible := by
  simpa only [spatialFDeriv_of_apply_eq_add hΦ 0 0] using
    (hc 0).isInvertible_one_sub_spatialFDeriv (𝕜 := 𝕜) (0 : X)

/-- The fixed point of the affine family `Φ (r, v) = r + T v` solves `(1 - T) w = r`. -/
theorem one_sub_apply_fixedPointMap (r : X) : (1 - T) (fixedPointMap Φ hc r) = r := by
  have h := apply_fixedPointMap Φ hc r
  rw [hΦ] at h
  rw [sub_apply, one_apply_eq_self, sub_eq_iff_eq_add]
  exact h.symm

/-- The fixed point of the affine family `Φ (r, v) = r + T v` is `(1 - T)⁻¹ r`. -/
theorem fixedPointMap_eq_inverse_apply (r : X) :
    fixedPointMap Φ hc r = (1 - T).inverse r := by
  rw [← (isInvertible_one_sub_of_apply_eq_add hΦ hc).inverse_apply_self (fixedPointMap Φ hc r),
    one_sub_apply_fixedPointMap hΦ hc]

/-- **The derivative of an affine fixed point is the resolvent.** For the affine family
`Φ (r, v) = r + T v`, the formula `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` of `TauCeti.hasFDerivAt_fixedPointMap`
evaluates to `(1 - T)⁻¹`. -/
theorem hasFDerivAt_fixedPointMap_inverse (r : X) :
    HasFDerivAt (fixedPointMap Φ hc) (1 - T).inverse r := by
  have h := hasFDerivAt_fixedPointMap (𝕜 := 𝕜) hc
    (hasFDerivAt_of_apply_eq_add hΦ (r, fixedPointMap Φ hc r)).differentiableAt
  rwa [spatialFDeriv_of_apply_eq_add hΦ, fderiv_comp_inl_of_apply_eq_add hΦ, comp_id] at h

end Affine

/-! ### A scalar affine family -/

section Scalar

/-- The scalar family `Φ (l, w) = r * w + l` is the affine family with `T = r • 1`. -/
theorem mul_add_eq_add_smul_one (r l w : ℝ) :
    r * w + l = l + (r • (1 : ℝ →L[ℝ] ℝ)) w := by
  simp [add_comm]

/-- For `|r| < 1` the slices of `Φ (l, w) = r * w + l` are contractions. -/
example {r : ℝ} (hr : |r| < 1) (l : ℝ) : ContractingWith ‖r‖₊ fun w : ℝ ↦ r * w + l := by
  have hr' : ‖r‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    simpa using hr
  have h := contractingWith_of_apply_eq_add (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (T := r • (1 : ℝ →L[ℝ] ℝ)) (fun l w ↦ mul_add_eq_add_smul_one r l w)
    (by simpa [nnNorm_smul] using hr') l
  simpa [nnNorm_smul] using h

variable {r : ℝ} {q : ℝ≥0} (hc : ∀ l, ContractingWith q fun w : ℝ ↦ r * w + l)
include hc

/-- A contraction constant of `w ↦ r * w + l` forces `r ≠ 1`. -/
theorem one_sub_ne_zero_of_contractingWith_mul_add : 1 - r ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, r * x + 1 = x := ⟨_, (hc 1).fixedPoint_isFixedPt.eq⟩
  obtain rfl : r = 1 := (sub_eq_zero.mp h).symm
  linarith

/-- The fixed point of `w ↦ r * w + l` is `l / (1 - r)`. -/
example (l : ℝ) : fixedPointMap (fun p : ℝ × ℝ ↦ r * p.2 + p.1) hc l = l / (1 - r) := by
  have h := one_sub_apply_fixedPointMap (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    (T := r • (1 : ℝ →L[ℝ] ℝ)) (fun l w ↦ mul_add_eq_add_smul_one r l w) hc l
  simp only [sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul] at h
  rw [eq_div_iff (one_sub_ne_zero_of_contractingWith_mul_add hc)]
  linear_combination h

/-- The formula of `TauCeti.hasFDerivAt_fixedPointMap` gives the derivative `1 / (1 - r)` of the
fixed point `l / (1 - r)` of `w ↦ r * w + l`. -/
theorem hasDerivAt_fixedPointMap_mul_add (l : ℝ) :
    HasDerivAt (fixedPointMap (fun p : ℝ × ℝ ↦ r * p.2 + p.1) hc) (1 - r)⁻¹ l := by
  have hΦ (l w : ℝ) := mul_add_eq_add_smul_one r l w
  have h := (hasFDerivAt_fixedPointMap_inverse (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    hΦ hc l).hasDerivAt
  have h1 := (isInvertible_one_sub_of_apply_eq_add (Φ := fun p : ℝ × ℝ ↦ r * p.2 + p.1)
    hΦ hc).self_apply_inverse 1
  convert h using 1
  have h2 : (1 - r) * (1 - r • (1 : ℝ →L[ℝ] ℝ)).inverse 1 = 1 := by simpa [sub_mul] using h1
  exact (eq_inv_of_mul_eq_one_right h2).symm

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
noncomputable abbrev discountedTransition : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (mulVecLin ((1 / 2 : ℝ) • !![1 / 2, 1 / 2; 1, 0]))

/-- The resolvent `(1 - γ P)⁻¹ = !![8/5, 2/5; 4/5, 6/5]`, as a continuous linear map. -/
noncomputable abbrev resolvent : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (mulVecLin !![8 / 5, 2 / 5; 4 / 5, 6 / 5])

/-- In the sup norm, `γ P` has norm `γ = 1 / 2`, since `P` is a stochastic matrix. -/
theorem nnNorm_discountedTransition : ‖discountedTransition‖₊ = 1 / 2 := by
  rw [← linfty_opNNNorm_toMatrix, LinearMap.coe_toContinuousLinearMap, toMatrix'_mulVecLin,
    linfty_opNNNorm_def]
  simp [Fin.univ_succ]
  norm_num

/-- The resolvent `(1 - γ P)⁻¹` is `!![8/5, 2/5; 4/5, 6/5]`. -/
theorem inverse_one_sub_discountedTransition : (1 - discountedTransition).inverse = resolvent := by
  have h₁ : (1 - discountedTransition) ∘L resolvent = .id ℝ _ := by
    ext v i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring
  have h₂ : resolvent ∘L (1 - discountedTransition) = .id ℝ _ := by
    ext v i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring
  exact inverse_equiv (.ofContinuousLinearMap _ _ h₁ h₂)

/-- In the sup norm, the resolvent `(1 - γ P)⁻¹` has norm `2 = 1 / (1 - γ)`. -/
theorem norm_resolvent : ‖resolvent‖ = 2 := by
  rw [← linfty_opNorm_toMatrix, LinearMap.coe_toContinuousLinearMap, toMatrix'_mulVecLin,
    linfty_opNorm_def]
  simp [Fin.univ_succ]
  norm_num

variable {Φ : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}
  (hΦ : ∀ r v, Φ (r, v) = r + ((1 / 2 : ℝ) • !![1 / 2, 1 / 2; 1, 0]) *ᵥ v)
include hΦ

/-- The policy evaluation operator is the affine family `Φ (r, v) = r + γ P v`. -/
theorem apply_eq_add_discountedTransition (r v : Fin 2 → ℝ) :
    Φ (r, v) = r + discountedTransition v := by
  simp [hΦ]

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
    inverse_one_sub_discountedTransition]
  simp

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

/-- For `q = 0` every slice is constant, and its fixed point is its value at any point. -/
theorem fixedPointMap_eq_apply_of_contractingWith_zero {P X : Type*} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] {Φ : P × X → X} (hc : ∀ t, ContractingWith 0 fun x ↦ Φ (t, x))
    (t : P) (x : X) : fixedPointMap Φ hc t = Φ (t, x) := by
  have hconst (y z : X) : Φ (t, y) = Φ (t, z) := by
    simpa using (hc t).toLipschitzWith.dist_le_mul y z
  rw [eq_comm, eq_fixedPointMap_iff]
  exact hconst _ _

variable {𝕜 P X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {Φ : P × X → X}
  (hc : ∀ t, ContractingWith 0 fun x ↦ Φ (t, x))

/-- For `q = 0` the formula of `TauCeti.hasFDerivAt_fixedPointMap` reduces to `w′ = ∂₁Φ`. -/
example (t : P) (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) :
    fderiv 𝕜 (fixedPointMap Φ hc) t = fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X := by
  have h0 : spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t = 0 := by
    simpa using (hasFDerivAt_timeSlice hΦ).le_of_lipschitz (hc t).toLipschitzWith
  rw [fderiv_fixedPointMap hc hΦ, h0, sub_zero, one_def, inverse_id, id_comp]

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
  rintro ⟨e, he⟩
  have h := congr($he 1)
  simp at h

end Translation

end TauCeti.Examples.FixedPointHypergradient
