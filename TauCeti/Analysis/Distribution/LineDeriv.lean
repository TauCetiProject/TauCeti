/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Repeated distributional differentiation

Iterating directional derivatives transfers them to the test function in reverse order with
one minus sign per derivative. This evaluates repeated derivatives of distributions
without unfolding the continuous transpose defining the derivative. Directional derivatives of
a distribution commute (`Distribution.lineDerivOp_comm`), and they all vanish as soon as those
along a basis do (`Distribution.lineDerivOp_eq_zero_of_basis`). The transpose of the second-order
operator `φ ↦ ∂_w (a ∂_v φ)` with a smooth coefficient `a` is computed in
`Distribution.apply_lineDerivOp_smulLeftCLM_lineDerivOp`. The file also writes the
Laplacian `laplacianCLM` as a sum of second iterated derivatives along an orthonormal basis, and
the contraction of the second derivative with `(T ⊗ id)` of the canonical tensor as
`∑ᵢ ∂_{T bᵢ} ∂_{bᵢ}` for any orthonormal basis `b`
(`LineDeriv.tensorLineDerivTwo_map_canonicalCovariantTensor_eq_sum`).
-/

public section

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Repeated directional differentiation transfers to the test function in reverse order
with sign `(-1)^n`. -/
@[simp]
theorem iteratedLineDerivOp_apply_apply (T : 𝓓'(Ω, F)) {n : ℕ} (m : Fin n → E)
    (φ : 𝓓(Ω, ℝ)) :
    (∂^{m} T) φ = (-1 : ℝ) ^ n • T (∂^{m ∘ Fin.rev} φ) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, lineDerivOp_apply_apply, map_neg, ih,
      iteratedLineDerivOp_succ_right, pow_succ, mul_smul]
    simp [Fin.init_def, Fin.tail_def, Function.comp_def, Fin.rev_castSucc]

/-- Repeated differentiation in a fixed direction transfers to the test function with
sign `(-1)^n`. -/
@[simp]
theorem iterate_lineDerivOp_apply_apply (T : 𝓓'(Ω, F)) (v : E) (n : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ((lineDerivOp v)^[n] T) φ =
      (-1 : ℝ) ^ n • T ((lineDerivOp v)^[n] φ) := by
  simpa [Function.comp_def] using iteratedLineDerivOp_apply_apply T (fun _ : Fin n => v) φ

/-- Directional derivatives of a distribution commute. -/
theorem lineDerivOp_comm (T : 𝓓'(Ω, F)) (v w : E) : ∂_{v} (∂_{w} T) = ∂_{w} (∂_{v} T) := by
  ext φ
  simp only [lineDerivOp_apply_apply, map_neg, neg_neg, TestFunction.lineDerivOp_comm φ w v]

/-- A distribution whose derivatives along the vectors of a basis vanish has vanishing directional
derivatives. -/
theorem lineDerivOp_eq_zero_of_basis {ι : Type*} (b : Module.Basis ι ℝ E) {T : 𝓓'(Ω, F)}
    (h : ∀ i, ∂_{b i} T = 0) (v : E) : ∂_{v} T = 0 := by
  let D : E →ₗ[ℝ] 𝓓'(Ω, F) :=
    { toFun := fun v ↦ ∂_{v} T
      map_add' := fun v w ↦ lineDerivOp_left_add v w T
      map_smul' := fun c v ↦ lineDerivOp_left_smul c v T }
  exact LinearMap.congr_fun (b.ext (f₁ := D) (f₂ := 0) h) v

/-- For smooth `a`, the transpose of the operator `φ ↦ ∂_w (a ∂_v φ)` on test functions is
`T ↦ a ∂_v ∂_w T + (∂_v a) ∂_w T`. -/
theorem apply_lineDerivOp_smulLeftCLM_lineDerivOp {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (v w : E)
    (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    T (∂_{w} (TestFunction.smulLeftCLM Ω ℝ ⊤ a (∂_{v} φ))) =
      smulLeftCLM Ω F ⊤ a (∂_{v} (∂_{w} T)) φ +
        smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ a x v) (∂_{w} T) φ := by
  simp [smulLeftCLM_apply_apply, lineDerivOp_apply_apply, TestFunction.lineDerivOp_smulLeftCLM ha,
    lineDerivOp_add]

end Distribution

namespace LineDeriv

section Tensor

open InnerProductSpace
open scoped TensorProduct

variable {ι E V₁ V₂ V₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [LineDeriv E V₁ V₂] [LineDeriv E V₂ V₃] [AddCommGroup V₁]
  [AddCommGroup V₂] [AddCommGroup V₃] [Module ℝ V₂] [Module ℝ V₃]
  [LineDerivAdd E V₁ V₂] [LineDerivAdd E V₂ V₃]
  [LineDerivSMul ℝ E V₂ V₃] [LineDerivLeftSMul ℝ E V₁ V₂] [LineDerivLeftSMul ℝ E V₂ V₃]

/-- The contraction of the second derivative with the image of the canonical tensor under `T ⊗ id`
is `∑ᵢ ∂_{T bᵢ} ∂_{bᵢ}` for any orthonormal basis `b`. For `T = id` this is
`LineDeriv.tensorLineDerivTwo_canonicalCovariantTensor_eq_sum`. -/
theorem tensorLineDerivTwo_map_canonicalCovariantTensor_eq_sum [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E) (f : V₁) :
    tensorLineDerivTwo ℝ f (TensorProduct.map T LinearMap.id (canonicalCovariantTensor E)) =
      ∑ i, ∂_{T (b i)} (∂_{b i} f) := by
  simp [canonicalCovariantTensor_eq_sum E b, tensorLineDerivTwo_eq_lineDerivOp_lineDerivOp]

end Tensor

variable {ι E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LineDeriv E V V] [LineDerivAdd E V V] [LineDerivSMul ℝ E V V] [ContinuousLineDeriv E V V]
  [LineDerivLeftSMul ℝ E V V]

/-- The Laplacian `laplacianCLM ℝ E V` is the sum of the second iterated derivatives
`∂^{![b i, b i]}` along any orthonormal basis `b`. -/
theorem laplacianCLM_eq_sum_iteratedLineDerivOp [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : V) : laplacianCLM ℝ E V f = ∑ i, ∂^{![b i, b i]} f := by
  simp [laplacianCLM_eq_sum b, iteratedLineDerivOp_succ_left]

end LineDeriv
