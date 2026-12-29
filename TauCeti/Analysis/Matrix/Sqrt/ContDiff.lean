/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Smoothness of the square root of a matrix-valued function

Let `A : X → Matrix n n ℝ` be a family of positive definite matrices whose entries are `C^k`. Then
the entries of `x ↦ CFC.sqrt (A x)` and of `x ↦ (CFC.sqrt (A x))⁻¹` are `C^k`. Matrices are
differentiated entrywise, as functions into `n → n → ℝ` through `Matrix.of.symm`.

The positive definite matrices are not open in the space of all matrices, so the square root is
read through the symmetric part, `p ↦ CFC.sqrt (TauCeti.PDE.coefficientSymmetricPart (of p))`,
which is smooth on the open set `TauCeti.strictlyAccretiveEntries n` of arrays with positive
definite quadratic form (`Matrix.contDiffOn_sqrt`), since the symmetric part of such an array is
positive definite (`TauCeti.posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries`).

Bounds on the derivatives of order at most `m` of the square root and of its inverse, uniform over
all `C^m` families with a given positive lower bound and a given bound on the values and the
derivatives of order at most `m`, are `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp`.

## Main results

* `TauCeti.posDef_coefficientSymmetricPart_of_mem_strictlyAccretiveEntries`: the symmetric part
  of an array with positive definite quadratic form is positive definite.
* `TauCeti.contDiffOn_sqrt_coefficientSymmetricPart`,
  `TauCeti.contDiffOn_inv_sqrt_coefficientSymmetricPart`: the square root of the symmetric part and
  its inverse are smooth, entrywise, on the arrays with positive definite quadratic form.
* `TauCeti.contDiff_sqrt_comp`, `TauCeti.contDiff_inv_sqrt_comp`: the square root and the inverse
  square root of a `C^k` family of positive definite matrices are `C^k`, entrywise, with the
  single-entry forms `TauCeti.contDiff_sqrt_comp_apply` and `TauCeti.contDiff_inv_sqrt_comp_apply`.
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

end TauCeti
