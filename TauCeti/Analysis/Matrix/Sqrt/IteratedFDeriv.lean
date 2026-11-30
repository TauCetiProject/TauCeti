/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.PosDef

/-!
# Bounded derivatives of the square root of a matrix-valued function

Let `A : X → Matrix n n ℝ` be a family of symmetric matrices with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)` for some `0 < c`, whose entries are `C^m` with bounded derivatives
of order `≤ m`. Then the entries of `x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` have
bounded derivatives of order `≤ m` (`Matrix.exists_bound_iteratedFDeriv_sqrt_comp`,
`Matrix.exists_bound_iteratedFDeriv_inv_sqrt_comp`). Matrices are differentiated and bounded
entrywise, as functions into `n → n → ℝ` through `Matrix.of.symm`. No upper bound on the quadratic
form is assumed: the bound on the derivative of order zero already bounds the values of `A`.

The positive definite matrices are not open in the space of all matrices, so the square root is
read through the symmetric part, `p ↦ CFC.sqrt (TauCeti.PDE.coefficientSymmetricPart (of p))`,
which is smooth on the open set `TauCeti.posQuadForm n` of arrays with positive quadratic form
(`Matrix.contDiffOn_sqrt`). The values of `A` lie in a compact subset of this open set, on which
the derivatives of the square root are bounded, and
`TauCeti.exists_bound_iteratedFDeriv_comp_of_isCompact` gives the result.

## Main results

* `Matrix.contDiffOn_sqrt_coefficientSymmetricPart`,
  `Matrix.contDiffOn_inv_sqrt_coefficientSymmetricPart`: the square root of the symmetric part and
  its inverse are smooth, entrywise, on the arrays with positive quadratic form.
* `Matrix.exists_bound_iteratedFDeriv_sqrt_comp`,
  `Matrix.exists_bound_iteratedFDeriv_inv_sqrt_comp`: bounded derivatives of the square root and
  of the inverse square root of a uniformly positive definite family with bounded derivatives.
-/

public section

noncomputable section

open Set TauCeti TauCeti.PDE
open scoped Matrix ContDiff

namespace Matrix

variable {n : Type*} [Fintype n]

section Smooth

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The symmetric part `coefficientSymmetricPart (of p)` of an array of entries, as a continuous
linear map into the matrices with the operator norm. -/
private def symmPartCLM (n : Type*) [Fintype n] [DecidableEq n] :
    (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap ((1 / 2 : ℝ) •
    ((transposeLinearEquiv n n ℝ ℝ).toLinearMap + LinearMap.id) ∘ₗ
      (ofLinearEquiv ℝ (m := n) (n := n) (α := ℝ)).toLinearMap)

private theorem symmPartCLM_apply [DecidableEq n] (p : n → n → ℝ) :
    symmPartCLM n p = coefficientSymmetricPart (of p) := by
  simp [symmPartCLM, coefficientSymmetricPart_def, add_comm]

/-- `Matrix.of.symm` as a continuous linear map out of the matrices with the operator norm. -/
private def ofSymmCLM (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℝ →L[ℝ] (n → n → ℝ) :=
  LinearMap.toContinuousLinearMap (ofLinearEquiv ℝ).symm.toLinearMap

private theorem ofSymmCLM_apply [DecidableEq n] (P : Matrix n n ℝ) : ofSymmCLM n P = of.symm P :=
  rfl

/-- The symmetric part maps the arrays with positive quadratic form into the positive definite
matrices. -/
private theorem mapsTo_symmPartCLM_posQuadForm [DecidableEq n] :
    MapsTo (symmPartCLM n) (posQuadForm n) {P | P.PosDef} := fun p hp ↦ by
  rw [mem_ofPred_eq, symmPartCLM_apply]
  exact posDef_coefficientSymmetricPart_of_mem_posQuadForm hp

/-- The square root of the symmetric part is smooth, as a matrix with the operator norm, on the
arrays with positive quadratic form. -/
private theorem contDiffOn_sqrt_comp_symmPartCLM [DecidableEq n] {k : ℕ∞ω} :
    ContDiffOn ℝ k (CFC.sqrt ∘ symmPartCLM n) (posQuadForm n) :=
  (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ) (k := k)).comp
    (symmPartCLM n).contDiff.contDiffOn mapsTo_symmPartCLM_posQuadForm

open scoped Classical in
/-- The square root of the symmetric part is smooth, entrywise, on the arrays with positive
quadratic form. -/
theorem contDiffOn_sqrt_coefficientSymmetricPart {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : n → n → ℝ ↦ of.symm (CFC.sqrt (coefficientSymmetricPart (of p))))
      (posQuadForm n) := by
  refine ((ofSymmCLM n).contDiff.comp_contDiffOn contDiffOn_sqrt_comp_symmPartCLM).congr
    fun p _ ↦ ?_
  simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply]

/-- The inverse of the square root of the symmetric part is smooth, entrywise, on the arrays with
positive quadratic form. -/
theorem contDiffOn_inv_sqrt_coefficientSymmetricPart [DecidableEq n] {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : n → n → ℝ ↦ of.symm (CFC.sqrt (coefficientSymmetricPart (of p)))⁻¹)
      (posQuadForm n) := by
  intro p hp
  have hunit : IsUnit (CFC.sqrt (symmPartCLM n p)) :=
    (mapsTo_symmPartCLM_posQuadForm hp).isStrictlyPositive.isUnit_cfcSqrt _
  have hinv := (contDiffAt_ringInverse ℝ (n := k) hunit.unit).comp_contDiffWithinAt p
    (contDiffOn_sqrt_comp_symmPartCLM p hp)
  have h := (ofSymmCLM n).contDiff.contDiffAt.comp_contDiffWithinAt p hinv
  refine h.congr (fun q _ ↦ ?_) ?_ <;>
    simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply,
      nonsing_inv_eq_ringInverse]

end Smooth

section Bound

open scoped MatrixOrder

/-- The arrays with `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)` and entries bounded by `C` form a compact
set. -/
private theorem isCompact_setOf_le_dotProduct (c C : ℝ) :
    IsCompact ({p : n → n → ℝ | ∀ ξ : n → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)} ∩
      Metric.closedBall 0 C) := by
  have hof : Continuous (of : (n → n → ℝ) → Matrix n n ℝ) := continuous_matrixOf.2 continuous_id
  refine (isCompact_closedBall 0 C).inter_left ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun ξ ↦ isClosed_le continuous_const
    (continuous_const.dotProduct (hof.matrix_mulVec continuous_const))

/-- If `F y = g (of.symm (A y))` with `g` smooth on the arrays with positive quadratic form and
`A` a uniformly positive family with bounded derivatives, then `F` has bounded derivatives. -/
private theorem exists_bound_iteratedFDeriv_of_eq_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {m : ℕ}
    {g : (n → n → ℝ) → (n → n → ℝ)} {F : X → n → n → ℝ}
    (hg : ContDiffOn ℝ m g (posQuadForm n)) (hF : ∀ y, F y = g (of.symm (A y)))
    (hA : ContDiff ℝ m fun x ↦ of.symm (A x)) {c C : ℝ}
    (hc : 0 < c) (hpos : ∀ x (ξ : n → ℝ), c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C) :
    ∃ C', ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ C' := by
  rw [show F = g ∘ fun y ↦ of.symm (A y) from funext hF]
  refine exists_bound_iteratedFDeriv_comp_of_isCompact isOpen_posQuadForm
    (isCompact_setOf_le_dotProduct c C) (fun p hp ↦ mem_posQuadForm.2 fun ξ hξ ↦ ?_) hg hA
    (fun x ↦ ⟨hpos x, ?_⟩) fun i _ hi ↦ hC i hi
  · exact (mul_pos hc (by simpa using dotProduct_star_self_pos_iff.2 hξ)).trans_le (hp.1 ξ)
  · simpa [norm_iteratedFDeriv_zero] using hC 0 (Nat.zero_le _) x

open scoped Classical in
/-- **Derivative bounds for the square root.** Let `A x` be symmetric with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)`, `0 < c`, and let the entries of `A` be `C^m` with derivatives of
order `≤ m` bounded by `C`. Then the derivatives of order `≤ m` of the entries of
`x ↦ CFC.sqrt (A x)` are bounded. -/
theorem exists_bound_iteratedFDeriv_sqrt_comp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {m : ℕ}
    (hA : ContDiff ℝ m fun x ↦ of.symm (A x)) (hsymm : ∀ x, (A x).IsSymm) {c C : ℝ} (hc : 0 < c)
    (hpos : ∀ x (ξ : n → ℝ), c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (CFC.sqrt (A y))) x‖ ≤ C' := by
  refine exists_bound_iteratedFDeriv_of_eq_comp contDiffOn_sqrt_coefficientSymmetricPart
    (fun y ↦ ?_) hA hc hpos hC
  rw [Equiv.apply_symm_apply, coefficientSymmetricPart_eq_self_of_isSymm (hsymm y)]

/-- **Derivative bounds for the inverse square root.** Let `A x` be symmetric with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)`, `0 < c`, and let the entries of `A` be `C^m` with derivatives of
order `≤ m` bounded by `C`. Then the derivatives of order `≤ m` of the entries of
`x ↦ (CFC.sqrt (A x))⁻¹` are bounded. -/
theorem exists_bound_iteratedFDeriv_inv_sqrt_comp [DecidableEq n] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {m : ℕ}
    (hA : ContDiff ℝ m fun x ↦ of.symm (A x)) (hsymm : ∀ x, (A x).IsSymm) {c C : ℝ} (hc : 0 < c)
    (hpos : ∀ x (ξ : n → ℝ), c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C) :
    ∃ C' : ℝ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (CFC.sqrt (A y))⁻¹) x‖ ≤ C' := by
  refine exists_bound_iteratedFDeriv_of_eq_comp contDiffOn_inv_sqrt_coefficientSymmetricPart
    (fun y ↦ ?_) hA hc hpos hC
  rw [Equiv.apply_symm_apply, coefficientSymmetricPart_eq_self_of_isSymm (hsymm y)]

end Bound

end Matrix
