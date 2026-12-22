/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Bounded derivatives of the square root of a matrix-valued function

Let `A : X → Matrix n n ℝ` be a family of symmetric matrices with
`c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ)` for some `0 < c`, whose entries are `C^m` with bounded derivatives
of order `≤ m`. Then the entries of `x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` have
bounded derivatives of order `≤ m` (`TauCeti.exists_bound_iteratedFDeriv_sqrt_comp`,
`TauCeti.exists_bound_iteratedFDeriv_inv_sqrt_comp`). Matrices are differentiated and bounded
entrywise, as functions into `n → n → ℝ` through `Matrix.of.symm`. No upper bound on the quadratic
form is assumed: the bound on the derivative of order zero already bounds the values of `A`.

The positive definite matrices are not open in the space of all matrices, so the square root is
read through the symmetric part, `p ↦ CFC.sqrt (TauCeti.PDE.coefficientSymmetricPart (of p))`,
which is smooth on the open set `TauCeti.strictlyAccretiveEntries n` of arrays with positive
definite quadratic form (`Matrix.contDiffOn_sqrt`), since the symmetric part of such an array is
positive definite (`TauCeti.posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries`).
The values of `A` lie in a compact subset of this open set, on which the derivatives of the square
root are bounded, and `TauCeti.exists_bound_iteratedFDeriv_comp_of_isCompact` gives the result.

## Main results

* `TauCeti.posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries`: the symmetric part
  of an array with positive definite quadratic form is positive definite.
* `TauCeti.contDiffOn_sqrt_coefficientSymmetricPart`,
  `TauCeti.contDiffOn_inv_sqrt_coefficientSymmetricPart`: the square root of the symmetric part and
  its inverse are smooth, entrywise, on the arrays with positive definite quadratic form.
* `TauCeti.contDiff_sqrt_comp`, `TauCeti.contDiff_inv_sqrt_comp`: the square root and the inverse
  square root of a `C^k` family of positive definite matrices are `C^k`, entrywise, with the
  single-entry forms `TauCeti.contDiff_sqrt_comp_apply` and `TauCeti.contDiff_inv_sqrt_comp_apply`.
* `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp`,
  `TauCeti.exists_bound_iteratedFDeriv_inv_sqrt_comp`: bounded derivatives of the square root and
  of the inverse square root of a uniformly positive definite family with bounded derivatives.
-/

public section

noncomputable section

open Set TauCeti TauCeti.PDE
open scoped Matrix ContDiff

namespace TauCeti

/-- The symmetric part of an array with positive definite quadratic form is positive definite. -/
theorem posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries {n : Type*} [Fintype n]
    {p : n → n → ℝ} (hp : p ∈ strictlyAccretiveEntries n) :
    (coefficientSymmetricPart (Matrix.of p)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨Matrix.isHermitian_iff_isSymm.2 (coefficientSymmetricPart_isSymm _), fun ξ hξ ↦ ?_⟩
  rw [star_trivial, dotProduct_coefficientSymmetricPart_mulVec]
  exact mem_strictlyAccretiveEntries.1 hp ξ hξ

open Matrix

variable {n : Type*} [Fintype n]

section Smooth

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The symmetric part `coefficientSymmetricPart (of p)` of an array of entries, as a continuous
linear map into the matrices with the operator norm. -/
private def symmPartCLM (n : Type*) [Fintype n] :
    (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap ((1 / 2 : ℝ) •
    ((transposeLinearEquiv n n ℝ ℝ).toLinearMap + LinearMap.id) ∘ₗ
      (ofLinearEquiv ℝ (m := n) (n := n) (α := ℝ)).toLinearMap)

private theorem symmPartCLM_apply (p : n → n → ℝ) :
    symmPartCLM n p = coefficientSymmetricPart (of p) := by
  simp [symmPartCLM, coefficientSymmetricPart_def, add_comm]

/-- `Matrix.of.symm` as a continuous linear map out of the matrices with the operator norm. -/
private def ofSymmCLM (n : Type*) [Fintype n] : Matrix n n ℝ →L[ℝ] (n → n → ℝ) :=
  LinearMap.toContinuousLinearMap (ofLinearEquiv ℝ).symm.toLinearMap

private theorem ofSymmCLM_apply (P : Matrix n n ℝ) : ofSymmCLM n P = of.symm P :=
  rfl

/-- The symmetric part maps the arrays with positive definite quadratic form into the positive
definite matrices. -/
private theorem mapsTo_symmPartCLM_strictlyAccretiveEntries :
    MapsTo (symmPartCLM n) (strictlyAccretiveEntries n) {P | P.PosDef} := fun p hp ↦ by
  rw [mem_ofPred_eq, symmPartCLM_apply]
  exact posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries hp

/-- The square root of the symmetric part is smooth, as a matrix with the operator norm, on the
arrays with positive definite quadratic form. -/
private theorem contDiffOn_sqrt_comp_symmPartCLM [DecidableEq n] {k : ℕ∞ω} :
    ContDiffOn ℝ k (CFC.sqrt ∘ symmPartCLM n) (strictlyAccretiveEntries n) :=
  (Matrix.contDiffOn_sqrt (n := n) (𝕜 := ℝ) (k := k)).comp
    (symmPartCLM n).contDiff.contDiffOn mapsTo_symmPartCLM_strictlyAccretiveEntries

open scoped Classical in
/-- The square root of the symmetric part is smooth, entrywise, on the arrays with positive
definite quadratic form. -/
theorem contDiffOn_sqrt_coefficientSymmetricPart {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : n → n → ℝ ↦ of.symm (CFC.sqrt (coefficientSymmetricPart (of p))))
      (strictlyAccretiveEntries n) := by
  refine ((ofSymmCLM n).contDiff.comp_contDiffOn contDiffOn_sqrt_comp_symmPartCLM).congr
    fun p _ ↦ ?_
  simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply]

/-- The inverse of the square root of the symmetric part is smooth, entrywise, on the arrays with
positive definite quadratic form. -/
theorem contDiffOn_inv_sqrt_coefficientSymmetricPart [DecidableEq n] {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun p : n → n → ℝ ↦ of.symm (CFC.sqrt (coefficientSymmetricPart (of p)))⁻¹)
      (strictlyAccretiveEntries n) := by
  refine ((ofSymmCLM n).contDiff.comp_contDiffOn
    (contDiffOn_sqrt_comp_symmPartCLM.inverse fun p hp ↦
      (mapsTo_symmPartCLM_strictlyAccretiveEntries hp).isStrictlyPositive.isUnit_cfcSqrt _)).congr
    fun p _ ↦ ?_
  simp only [Function.comp_apply, ofSymmCLM_apply, symmPartCLM_apply,
    nonsing_inv_eq_ringInverse]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped Classical in
/-- If a family `A` of positive definite real matrices is `C^k`, entrywise, so is its square root
`x ↦ CFC.sqrt (A x)`. -/
theorem contDiff_sqrt_comp {A : X → Matrix n n ℝ} {k : ℕ∞ω}
    (hA : ContDiff ℝ k fun x ↦ of.symm (A x)) (hpos : ∀ x, (A x).PosDef) :
    ContDiff ℝ k fun x ↦ of.symm (CFC.sqrt (A x)) := by
  convert contDiffOn_sqrt_coefficientSymmetricPart.comp_contDiff hA
    fun x ↦ (hpos x).mem_strictlyAccretiveEntries using 1
  funext x
  simp only [Function.comp_apply, Equiv.apply_symm_apply,
    coefficientSymmetricPart_eq_self_of_isSymm (hpos x).isHermitian.isSymm]

/-- If a family `A` of positive definite real matrices is `C^k`, entrywise, so is its inverse
square root `x ↦ (CFC.sqrt (A x))⁻¹`. -/
theorem contDiff_inv_sqrt_comp [DecidableEq n] {A : X → Matrix n n ℝ} {k : ℕ∞ω}
    (hA : ContDiff ℝ k fun x ↦ of.symm (A x)) (hpos : ∀ x, (A x).PosDef) :
    ContDiff ℝ k fun x ↦ of.symm (CFC.sqrt (A x))⁻¹ := by
  convert contDiffOn_inv_sqrt_coefficientSymmetricPart.comp_contDiff hA
    fun x ↦ (hpos x).mem_strictlyAccretiveEntries using 1
  funext x
  simp only [Function.comp_apply, Equiv.apply_symm_apply,
    coefficientSymmetricPart_eq_self_of_isSymm (hpos x).isHermitian.isSymm]

open scoped Classical in
/-- If a family `A` of positive definite real matrices is `C^k`, entrywise, so is each entry of
its square root. -/
theorem contDiff_sqrt_comp_apply {A : X → Matrix n n ℝ} {k : ℕ∞ω}
    (hA : ContDiff ℝ k fun x ↦ of.symm (A x)) (hpos : ∀ x, (A x).PosDef) (i j : n) :
    ContDiff ℝ k fun x ↦ CFC.sqrt (A x) i j := by
  simpa only [of_symm_apply] using
    contDiff_pi.1 (contDiff_pi.1 (contDiff_sqrt_comp hA hpos) i) j

/-- If a family `A` of positive definite real matrices is `C^k`, entrywise, so is each entry of
its inverse square root. -/
theorem contDiff_inv_sqrt_comp_apply [DecidableEq n] {A : X → Matrix n n ℝ} {k : ℕ∞ω}
    (hA : ContDiff ℝ k fun x ↦ of.symm (A x)) (hpos : ∀ x, (A x).PosDef) (i j : n) :
    ContDiff ℝ k fun x ↦ (CFC.sqrt (A x))⁻¹ i j := by
  simpa only [of_symm_apply] using
    contDiff_pi.1 (contDiff_pi.1 (contDiff_inv_sqrt_comp hA hpos) i) j

end Smooth

section Bound

open scoped MatrixOrder

/-- If `F y = g (of.symm (A y))` with `g` smooth on the arrays with positive definite quadratic
form and `A` a uniformly positive family with bounded derivatives, then `F` has bounded
derivatives. -/
private theorem exists_bound_iteratedFDeriv_of_eq_comp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Matrix n n ℝ} {m : ℕ}
    {g : (n → n → ℝ) → (n → n → ℝ)} {F : X → n → n → ℝ}
    (hg : ContDiffOn ℝ m g (strictlyAccretiveEntries n)) (hF : ∀ y, F y = g (of.symm (A y)))
    (hA : ContDiff ℝ m fun x ↦ of.symm (A x)) {c C : ℝ}
    (hc : 0 < c) (hpos : ∀ x (ξ : n → ℝ), c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A x *ᵥ ξ))
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ of.symm (A y)) x‖ ≤ C) :
    ∃ C', ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ C' := by
  rw [show F = g ∘ fun y ↦ of.symm (A y) from funext hF]
  refine exists_bound_iteratedFDeriv_comp_of_isCompact isOpen_strictlyAccretiveEntries
    (isCompact_setOf_le_dotProduct_inter_closedBall c C)
    (fun p hp ↦ mem_strictlyAccretiveEntries.2 fun ξ hξ ↦ ?_) hg hA (fun x ↦ ⟨hpos x, ?_⟩)
    fun i _ hi ↦ hC i hi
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

end TauCeti
