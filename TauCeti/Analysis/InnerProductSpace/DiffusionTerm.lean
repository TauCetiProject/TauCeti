/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.InnerProductSpace.Trace.FDeriv
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The contraction of a second derivative with a diffusion matrix

Let `E` be a finite-dimensional real inner product space with orthonormal basis `e`. For an
operator `A` on `E` and a function `ψ : E → ℝ`, `diffusionTerm A ψ x` is the contraction
`∑ⱼ D²ψ(x)(A eⱼ, eⱼ)`, in coordinates `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼψ(x)`. It never depends on the basis. The
generator of a diffusion `dX = f dt + G dB` with `A = G Gᵀ` has the second-order part
`(1 / 2) * diffusionTerm A ψ`.

Up to a gradient this expression is adjoint to the row divergence `TauCeti.rowDivergence` of an
operator field, defined in `TauCeti/Analysis/InnerProductSpace/Trace/FDeriv.lean`: for `ψ` with
compact support, `∫ ∑ⱼ D²ψ(x)(M(x) eⱼ, eⱼ) dx = -∫ Dψ(x)(rowDivergence M x) dx`.

## Main definitions

* `TauCeti.diffusionTerm A ψ x = ∑ⱼ D²ψ(x)(A eⱼ, eⱼ)`.

## Main results

* `TauCeti.diffusionTerm_eq_sum`: the formula in an arbitrary orthonormal basis.
* `TauCeti.diffusionTerm_smul_id`: for `A = c • id` it is `c Δψ`.
* `TauCeti.integrable_diffusionTerm`: integrability for `ψ` with compact support.
* `TauCeti.integral_diffusionTerm_eq_neg_integral_fderiv_rowDivergence`: the integration by parts.
-/

public section

open MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- The contraction `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼψ(x)` of the second derivative of `ψ` with a matrix `A`, written
without a basis as the trace of `(v, w) ↦ D²ψ(x)(A v, w)`. -/
noncomputable def diffusionTerm (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) : ℝ :=
  traceL (fderiv ℝ (fderiv ℝ ψ) x ∘L A)

/-- Unfolding lemma for `diffusionTerm`. -/
theorem diffusionTerm_def (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm A ψ x = traceL (fderiv ℝ (fderiv ℝ ψ) x ∘L A) := (rfl)

/-- The contraction in an arbitrary orthonormal basis: `∑ⱼ D²ψ(x)(A eⱼ, eⱼ)`. -/
theorem diffusionTerm_eq_sum (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm A ψ x = ∑ j, fderiv ℝ (fderiv ℝ ψ) x (A (b j)) (b j) := by
  simp [diffusionTerm_def, ContinuousLinearMap.traceL_apply_eq_sum _ b]

/-- For the zero matrix `diffusionTerm` is zero. -/
@[simp] theorem diffusionTerm_zero (ψ : E → ℝ) (x : E) :
    diffusionTerm (0 : E →L[ℝ] E) ψ x = 0 := by
  simp [diffusionTerm_def]

/-- `diffusionTerm` is additive in the matrix. -/
theorem diffusionTerm_add (A B : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm (A + B) ψ x = diffusionTerm A ψ x + diffusionTerm B ψ x := by
  simp only [diffusionTerm_def, ContinuousLinearMap.comp_add, map_add]

/-- `diffusionTerm` is homogeneous in the matrix. -/
theorem diffusionTerm_smul (c : ℝ) (A : E →L[ℝ] E) (ψ : E → ℝ) (x : E) :
    diffusionTerm (c • A) ψ x = c * diffusionTerm A ψ x := by
  simp only [diffusionTerm_def, ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul]

/-- `diffusionTerm` is additive in the function, for functions that are `C²` at the point. -/
theorem diffusionTerm_fun_add_right (A : E →L[ℝ] E) {ψ φ : E → ℝ} {x : E}
    (hψ : ContDiffAt ℝ 2 ψ x) (hφ : ContDiffAt ℝ 2 φ x) :
    diffusionTerm A (fun y ↦ ψ y + φ y) x = diffusionTerm A ψ x + diffusionTerm A φ x := by
  have h : fderiv ℝ (fun y ↦ ψ y + φ y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ ψ y + fderiv ℝ φ y := by
    filter_upwards [hψ.eventually (by simp), hφ.eventually (by simp)] with y hψy hφy
    exact fderiv_fun_add (hψy.differentiableAt two_ne_zero) (hφy.differentiableAt two_ne_zero)
  have hd {χ : E → ℝ} (hχ : ContDiffAt ℝ 2 χ x) : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  simp only [diffusionTerm_def, h.fderiv_eq, fderiv_fun_add (hd hψ) (hd hφ),
    ContinuousLinearMap.add_comp, map_add]

/-- `diffusionTerm` commutes with a constant factor of the function, for every function. -/
theorem diffusionTerm_const_smul_right (A : E →L[ℝ] E) (c : ℝ) (ψ : E → ℝ) (x : E) :
    diffusionTerm A (fun y ↦ c • ψ y) x = c * diffusionTerm A ψ x := by
  have h : fderiv ℝ (fun y ↦ c • ψ y) = c • fderiv ℝ ψ := fderiv_const_smul_field c
  rw [diffusionTerm_def, h, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_comp,
    map_smul, smul_eq_mul, diffusionTerm_def]

/-- For the identity matrix `diffusionTerm` is the Laplacian `Δψ`. -/
@[simp] theorem diffusionTerm_id (ψ : E → ℝ) (x : E) :
    diffusionTerm (ContinuousLinearMap.id ℝ E) ψ x = Δ ψ x := by
  rw [diffusionTerm_def, ContinuousLinearMap.comp_id, laplacian_eq_traceL]

/-- For the matrix `c • id` it is `c Δψ`. -/
@[simp] theorem diffusionTerm_smul_id (c : ℝ) (ψ : E → ℝ) (x : E) :
    diffusionTerm (c • ContinuousLinearMap.id ℝ E) ψ x = c * Δ ψ x := by
  rw [diffusionTerm_smul, diffusionTerm_id]

/-! ### Integration by parts -/

section Integral

variable [MeasurableSpace E] [BorelSpace E] {M : E → E →L[ℝ] E} {ψ : E → ℝ} {μ : Measure E}

/-- For a `C²` function `ψ` with compact support and an operator field `M` that is continuous on
this support, the function `x ↦ ∑ᵢⱼ Mᵢⱼ(x) ∂ᵢ∂ⱼψ(x)` is integrable. -/
theorem integrable_diffusionTerm [IsFiniteMeasureOnCompacts μ] (hM : ContinuousOn M (tsupport ψ))
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ diffusionTerm (M x) ψ x) μ := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)]
  · simp only [diffusionTerm_def]
    exact (traceL.continuous.comp_continuousOn (hc.continuousOn.clm_comp hM)).integrableOn_compact
      hψc.isCompact
  · refine Function.support_subset_iff'.2 fun x hx ↦ ?_
    simp [diffusionTerm_def,
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_fderiv_subset ℝ h)]

variable [μ.IsAddHaarMeasure]

/-- The integration by parts for an operator field that is `C¹` on the whole space. -/
private theorem integral_diffusionTerm_eq_of_contDiff (hM : ContDiff ℝ 1 M)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, diffusionTerm (M x) ψ x ∂μ = -∫ x, fderiv ℝ ψ x (rowDivergence M x) ∂μ := by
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
  have hint₁ (j) : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (e j) (M x (e j))) μ :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.apply ℝ ℝ) hψc
      (hMe j).continuous ((hdψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      fun x hx ↦ by simp [hzero' x hx]
  have hint₂ (j) :
      Integrable (fun x ↦ fderiv ℝ ψ x (fderiv ℝ (fun y ↦ M y (e j)) x (e j))) μ :=
    integrable_bilinear_of_forall_notMem_tsupport_eq_zero (ContinuousLinearMap.apply ℝ ℝ) hψc
      (((hMe j).continuous_fderiv one_ne_zero).clm_apply continuous_const) hdψ.continuous hzero
  have hparts (j) : ∫ x, fderiv ℝ (fderiv ℝ ψ) x (e j) (M x (e j)) ∂μ =
      -∫ x, fderiv ℝ ψ x (fderiv ℝ (fun y ↦ M y (e j)) x (e j)) ∂μ :=
    integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
      (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x _ ↦ (hMe j).contDiffAt) hdψ (hψc.fderiv ℝ) (e j)
  have hrow (x : E) := rowDivergence_eq_sum e (hM.differentiable one_ne_zero x)
  simp only [diffusionTerm_eq_sum e, hrow, map_sum, hsymm _ (M _ _)]
  rw [integral_finsetSum _ fun j _ ↦ hint₁ j, integral_finsetSum _ fun j _ ↦ hint₂ j]
  simp only [hparts, Finset.sum_neg_distrib]

/-- **Integration by parts for the contraction with a second derivative.** For a `C²` function `ψ`
with compact support and an operator field `M` that is `C¹` at every point of this support,
`∫ ∑ᵢⱼ Mᵢⱼ ∂ᵢ∂ⱼψ = -∫ Dψ(rowDivergence M)`. The field `M` need not be symmetric. -/
theorem integral_diffusionTerm_eq_neg_integral_fderiv_rowDivergence
    (hM : ∀ x ∈ tsupport ψ, ContDiffAt ℝ 1 M x) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, diffusionTerm (M x) ψ x ∂μ = -∫ x, fderiv ℝ ψ x (rowDivergence M x) ∂μ := by
  -- A globally `C¹` field `F` that agrees with `M` near the support of `ψ`.
  obtain ⟨F, hF, -, hFM⟩ := hψc.isCompact.exists_contDiff_eventuallyEq 1 hM
  have h₁ (x : E) : diffusionTerm (F x) ψ x = diffusionTerm (M x) ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · rw [(hFM x hx).eq_of_nhds]
    · simp [diffusionTerm_def,
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
  have h₂ (x : E) : fderiv ℝ ψ x (rowDivergence F x) = fderiv ℝ ψ x (rowDivergence M x) := by
    by_cases hx : x ∈ tsupport ψ
    · rw [rowDivergence_def, rowDivergence_def, (hFM x hx).fderiv_eq]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  simpa only [h₁, h₂] using integral_diffusionTerm_eq_of_contDiff (μ := μ) hF hψ hψc

end Integral

end TauCeti
