/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# The row divergence of an operator field and the second-order part of a diffusion generator

Let `E` be a finite-dimensional real inner product space with orthonormal basis `e`. For an
operator `A` on `E` and a function `ψ : E → ℝ`, the second-order part of a diffusion generator with
diffusion matrix `A` is `∑ⱼ D²ψ(x)(A eⱼ, eⱼ)`, in coordinates `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼψ(x)`. For an operator
field `M` the row divergence is the vector `∑ⱼ ∂ⱼ (M eⱼ)`, with components `∑ⱼ ∂ⱼ Mᵢⱼ`. Neither
depends on the basis, and they are adjoint to each other up to a gradient: for `ψ` with compact
support, `∫ ∑ⱼ D²ψ(x)(M(x) eⱼ, eⱼ) dx = -∫ Dψ(x)(rowDivergence M x) dx`.

## Main definitions

* `TauCeti.diffusionTerm A ψ x = ∑ⱼ D²ψ(x)(A eⱼ, eⱼ)`.
* `TauCeti.rowDivergence M x = ∑ⱼ ∂ⱼ (M eⱼ)(x)`.

## Main results

* `TauCeti.diffusionTerm_eq_sum` and `TauCeti.rowDivergence_eq_sum`: the formulas in an arbitrary
  orthonormal basis.
* `TauCeti.diffusionTerm_smul_id`: for `A = c • id` the second-order part is `c Δψ`.
* `TauCeti.rowDivergence_smul`: `rowDivergence (p • M) = M ∇p + p • rowDivergence M`.
* `TauCeti.rowDivergence_smul_id`: the row divergence of `m • id` is the gradient of `m`.
* `TauCeti.integral_diffusionTerm_eq_neg_integral_fderiv_rowDivergence`: the integration by parts.

The file `TauCeti/Analysis/Calculus/FDeriv/RowDivergence.lean` treats measurability and bounds for
the row divergence of a field of matrices in coordinates.
-/

public section

open MeasureTheory InnerProductSpace Laplacian Gradient
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-! ### The second-order part of a diffusion generator -/

/-- The second-order part `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼψ(x)` of a diffusion generator with diffusion matrix `A`,
written as `∑ⱼ D²ψ(x)(A eⱼ, eⱼ)` in the standard orthonormal basis. -/
noncomputable def diffusionTerm (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) : ℝ :=
  ∑ j, fderiv ℝ (fderiv ℝ ψ) x (A (stdOrthonormalBasis ℝ E j)) (stdOrthonormalBasis ℝ E j)

/-- Unfolding lemma for `diffusionTerm`. -/
theorem diffusionTerm_def (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) : diffusionTerm A ψ x =
    ∑ j, fderiv ℝ (fderiv ℝ ψ) x (A (stdOrthonormalBasis ℝ E j)) (stdOrthonormalBasis ℝ E j) := by
  rw [diffusionTerm]

/-- The second-order part of a diffusion generator in an arbitrary orthonormal basis. -/
theorem diffusionTerm_eq_sum (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm A ψ x = ∑ j, fderiv ℝ (fderiv ℝ ψ) x (A (b j)) (b j) := by
  let B : LinearMap.BilinMap ℝ E ℝ :=
    ContinuousLinearMap.coeLM ℝ ∘ₗ (fderiv ℝ (fderiv ℝ ψ) x ∘L A : E →ₗ[ℝ] E →L[ℝ] ℝ)
  exact (B.metricTrace_eq_sum (stdOrthonormalBasis ℝ E)).symm.trans (B.metricTrace_eq_sum b)

/-- The second-order part is additive in the diffusion matrix. -/
theorem diffusionTerm_add (A B : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm (A + B) ψ x = diffusionTerm A ψ x + diffusionTerm B ψ x := by
  simp [diffusionTerm, Finset.sum_add_distrib]

/-- The second-order part is homogeneous in the diffusion matrix. -/
theorem diffusionTerm_smul (c : ℝ) (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm (c • A) ψ x = c * diffusionTerm A ψ x := by
  simp [diffusionTerm, Finset.mul_sum]

/-- For the diffusion matrix `c • id` the second-order part is `c Δψ`. -/
@[simp] theorem diffusionTerm_smul_id (c : ℝ) (ψ : E → ℝ) (x : E) :
    diffusionTerm (c • ContinuousLinearMap.id ℝ E) ψ x = c * Δ ψ x := by
  rw [diffusionTerm_smul, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [diffusionTerm, iteratedFDeriv_two_apply]

/-- For the identity matrix the second-order part is the Laplacian `Δψ`. -/
@[simp] theorem diffusionTerm_id (ψ : E → ℝ) (x : E) :
    diffusionTerm (ContinuousLinearMap.id ℝ E) ψ x = Δ ψ x := by
  simpa using diffusionTerm_smul_id 1 ψ x

/-! ### The row divergence -/

/-- The row divergence `∑ⱼ ∂ⱼ (M eⱼ)` of an operator field `M`, in the standard orthonormal
basis. -/
noncomputable def rowDivergence (M : E → E →L[ℝ] E) (x : E) : E :=
  ∑ j, fderiv ℝ (fun y ↦ M y (stdOrthonormalBasis ℝ E j)) x (stdOrthonormalBasis ℝ E j)

/-- Unfolding lemma for `rowDivergence`, without a differentiability hypothesis. -/
theorem rowDivergence_def (M : E → E →L[ℝ] E) (x : E) : rowDivergence M x =
    ∑ j, fderiv ℝ (fun y ↦ M y (stdOrthonormalBasis ℝ E j)) x (stdOrthonormalBasis ℝ E j) := by
  rw [rowDivergence]

variable {M : E → E →L[ℝ] E} {x : E}

/-- The row divergence of a differentiable operator field in an arbitrary orthonormal basis. -/
theorem rowDivergence_eq_sum (b : OrthonormalBasis ι ℝ E) (hM : DifferentiableAt ℝ M x) :
    rowDivergence M x = ∑ j, fderiv ℝ (fun y ↦ M y (b j)) x (b j) := by
  have h (v : E) : fderiv ℝ (fun y ↦ M y v) x v = fderiv ℝ M x v v := by
    simp [fderiv_clm_apply hM (differentiableAt_const v)]
  simp only [rowDivergence, h]
  let B : LinearMap.BilinMap ℝ E E :=
    ContinuousLinearMap.coeLM ℝ ∘ₗ (fderiv ℝ M x : E →ₗ[ℝ] E →L[ℝ] E)
  exact (B.metricTrace_eq_sum (stdOrthonormalBasis ℝ E)).symm.trans (B.metricTrace_eq_sum b)

/-- The product rule `rowDivergence (p • M) = M ∇p + p • rowDivergence M`. -/
theorem rowDivergence_smul {p : E → ℝ} (hp : DifferentiableAt ℝ p x)
    (hM : DifferentiableAt ℝ M x) :
    rowDivergence (fun y ↦ p y • M y) x = M x (∇ p x) + p x • rowDivergence M x := by
  have h (v : E) : fderiv ℝ (fun y ↦ (p y • M y) v) x v =
      ⟪v, ∇ p x⟫ • M x v + p x • fderiv ℝ (fun y ↦ M y v) x v := by
    have hMv : DifferentiableAt ℝ (fun y ↦ M y v) x := hM.clm_apply (differentiableAt_const v)
    simp only [_root_.smul_apply]
    rw [fderiv_fun_smul hp hMv, real_inner_comm, inner_gradient_left]
    simp [add_comm]
  simp only [rowDivergence, h, Finset.sum_add_distrib, Finset.smul_sum, ← map_smul, ← map_sum]
  rw [(stdOrthonormalBasis ℝ E).sum_repr']

/-- The row divergence of a constant operator field is zero. -/
@[simp] theorem rowDivergence_const (A : E →L[ℝ] E) : rowDivergence (fun _ ↦ A) x = 0 := by
  simp [rowDivergence]

/-- The row divergence of a scalar field `m • id` is the gradient of `m`. Where `m` is not
differentiable both sides are `0`. -/
@[simp] theorem rowDivergence_smul_id (m : E → ℝ) (x : E) :
    rowDivergence (fun y ↦ m y • ContinuousLinearMap.id ℝ E) x = ∇ m x := by
  by_cases hm : DifferentiableAt ℝ m x
  · rw [rowDivergence_smul hm (differentiableAt_const _), rowDivergence_const]
    simp
  · rw [gradient_eq_zero_of_not_differentiableAt hm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    set e := stdOrthonormalBasis ℝ E j with he
    have h : ¬ DifferentiableAt ℝ (fun y ↦ (m y • ContinuousLinearMap.id ℝ E) e) x := fun h ↦ by
      refine hm (((innerSL ℝ e).differentiableAt.comp x h).congr_of_eventuallyEq
        (.of_forall fun y ↦ ?_))
      simp [he, real_inner_smul_right]
    rw [fderiv_zero_of_not_differentiableAt h, _root_.zero_apply]

/-- The row divergence of a `C¹` operator field is continuous. -/
theorem continuous_rowDivergence (hM : ContDiff ℝ 1 M) : Continuous (rowDivergence M) :=
  continuous_finsetSum _ fun _ _ ↦
    ((hM.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### Integration by parts -/

section Integral

variable [MeasurableSpace E] [BorelSpace E] {ψ : E → ℝ}

/-- For a continuous operator field `M` and a `C²` function `ψ` with compact support, the function
`x ↦ ∑ᵢⱼ Mᵢⱼ(x) ∂ᵢ∂ⱼψ(x)` is integrable. -/
theorem integrable_diffusionTerm (hM : Continuous M) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) : Integrable fun x ↦ diffusionTerm (M x) ψ x := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact continuous_finsetSum _ fun _ _ ↦
      (hc.clm_apply (hM.clm_apply continuous_const)).clm_apply continuous_const
  · refine (hψc.fderiv ℝ).fderiv ℝ |>.mono fun x hx ↦ ?_
    contrapose hx
    simp [diffusionTerm, Function.notMem_support.1 hx]

/-- **Integration by parts for the second-order part of a diffusion generator.** For a `C¹`
operator field `M` and a `C²` function `ψ` with compact support,
`∫ ∑ᵢⱼ Mᵢⱼ ∂ᵢ∂ⱼψ = -∫ Dψ(rowDivergence M)`. The field `M` need not be symmetric. -/
theorem integral_diffusionTerm_eq_neg_integral_fderiv_rowDivergence (hM : ContDiff ℝ 1 M)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, diffusionTerm (M x) ψ x = -∫ x, fderiv ℝ ψ x (rowDivergence M x) := by
  set e := stdOrthonormalBasis ℝ E
  have hdψ : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) le_rfl
  have hMe (j) : ContDiff ℝ 1 fun y ↦ M y (e j) := hM.clm_apply contDiff_const
  -- By symmetry of the second derivative, the derivative of `Dψ` can be taken in the direction
  -- `e j`.
  have hsymm (x v w : E) : fderiv ℝ (fderiv ℝ ψ) x v w = fderiv ℝ (fderiv ℝ ψ) x w v :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hzero (x : E) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have hzero' (x : E) (hx : x ∉ tsupport ψ) : fderiv ℝ (fderiv ℝ ψ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_fderiv_subset ℝ h)
  have hint₁ (j) : Integrable fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (e j) (M x (e j)) :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.apply ℝ ℝ) hψc
      (hMe j).continuous ((hdψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [hzero' x hx]
  have hint₂ (j) : Integrable fun x ↦ fderiv ℝ ψ x (fderiv ℝ (fun y ↦ M y (e j)) x (e j)) :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.apply ℝ ℝ) hψc
      (((hMe j).continuous_fderiv one_ne_zero).clm_apply continuous_const) hdψ.continuous hzero
  have hparts (j) : ∫ x, fderiv ℝ (fderiv ℝ ψ) x (e j) (M x (e j)) =
      -∫ x, fderiv ℝ ψ x (fderiv ℝ (fun y ↦ M y (e j)) x (e j)) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
      (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x _ ↦ (hMe j).contDiffAt) hdψ (hψc.fderiv ℝ) (e j)
  calc ∫ x, diffusionTerm (M x) ψ x
      = ∑ j, ∫ x, fderiv ℝ (fderiv ℝ ψ) x (e j) (M x (e j)) := by
        rw [← integral_finsetSum _ fun j _ ↦ hint₁ j]
        exact integral_congr_ae (.of_forall fun x ↦ Finset.sum_congr rfl fun j _ ↦ hsymm x _ _)
    _ = -∫ x, fderiv ℝ ψ x (rowDivergence M x) := by
        simp only [hparts, Finset.sum_neg_distrib, rowDivergence, map_sum]
        rw [integral_finsetSum _ fun j _ ↦ hint₂ j]

end Integral

end TauCeti
