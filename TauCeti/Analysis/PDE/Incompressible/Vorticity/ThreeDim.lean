/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# The vorticity vector in three dimensions

In `ℝ³` the vorticity tensor `Ω = ∇u - (∇u)†` of a velocity field `u` is the cross product with
the *vorticity vector* `ω = curl u`: `Ω v = ω × v`. As in Cauchy's vorticity formula
(`TauCeti.IsFlowOn.eq_fderiv_apply_of_vorticity_eq`), the vorticity vector is given by this
identity rather than by a separate definition; it is `ω = ∑ⱼ eⱼ × ∂ⱼu` in the standard basis
(`TauCeti.eq_sum_euclideanCrossProduct_of_vorticity_eq`).

This file proves two integral identities for the curl.

* The curl is symmetric for the `L²` pairing: `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫` whenever the products
  of `U`, `V` and their derivatives are integrable. Each of the three terms of
  `⟪U, ∑ⱼ eⱼ × ∂ⱼV⟫` is integrated by parts in the direction `eⱼ`.
* The curl is weakly divergence-free. This is the symmetry above against a test gradient `∇φ`,
  whose curl vanishes because the Hessian of `φ` is symmetric (`TauCeti.vorticity_gradient`).

## Main results

* `TauCeti.eq_sum_euclideanCrossProduct_of_vorticity_eq`: `curl u = ∑ⱼ eⱼ × ∂ⱼu`.
* `TauCeti.integral_inner_eq_integral_inner_of_vorticity_eq`: `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫`.
* `TauCeti.isSolenoidalOn_of_vorticity_eq`: `div curl u = 0` weakly, for `u` of class `C¹`.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 1 (the vorticity vector).
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Gradient InnerProductSpace

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The vorticity vector is the curl.** If the vorticity tensor of `u` at `x` is the cross
product with `ω`, then `ω = ∑ⱼ eⱼ × ∂ⱼu(x)` in the standard basis `(eⱼ)` of `ℝ³`. -/
theorem eq_sum_euclideanCrossProduct_of_vorticity_eq {u : ℝ³ → ℝ³} {x ω : ℝ³}
    (hω : ∀ v, vorticity u x v = euclideanCrossProduct ω v) :
    ω = ∑ j, euclideanCrossProduct (EuclideanSpace.single j 1)
      (fderiv ℝ u x (EuclideanSpace.single j 1)) := by
  refine euclideanCrossProduct_injective (LinearMap.ext fun v ↦ ?_)
  rw [← hω, vorticity_eq_fderiv_sub_adjoint, sub_adjoint_apply_eq_euclideanCrossProduct_sum]

/-- The vorticity vector of a `C¹` field is continuous. -/
theorem continuous_of_vorticity_eq {u ω : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u)
    (hω : ∀ x v, vorticity u x v = euclideanCrossProduct (ω x) v) : Continuous ω := by
  rw [show ω = _ from funext fun x ↦ eq_sum_euclideanCrossProduct_of_vorticity_eq (hω x)]
  exact continuous_finsetSum _ fun j _ ↦ (LinearMap.continuous_of_finiteDimensional _).comp
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)

variable {μ : Measure ℝ³} [μ.IsAddHaarMeasure]

/-- **The curl is symmetric.** Let `U` and `V` be differentiable fields on `ℝ³` with vorticity
vectors `ωU = curl U` and `ωV = curl V`. If `‖U‖ ‖V‖`, `‖U‖ ‖∇V‖` and `‖∇U‖ ‖V‖` are integrable,
then `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫`. -/
theorem integral_inner_eq_integral_inner_of_vorticity_eq {U V ωU ωV : ℝ³ → ℝ³}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hωU : ∀ x v, vorticity U x v = euclideanCrossProduct (ωU x) v)
    (hωV : ∀ x v, vorticity V x v = euclideanCrossProduct (ωV x) v)
    (hUV : Integrable (fun x ↦ ‖U x‖ * ‖V x‖) μ)
    (hUV' : Integrable (fun x ↦ ‖U x‖ * ‖fderiv ℝ V x‖) μ)
    (hU'V : Integrable (fun x ↦ ‖fderiv ℝ U x‖ * ‖V x‖) μ) :
    ∫ x, ⟪U x, ωV x⟫_ℝ ∂μ = ∫ x, ⟪ωU x, V x⟫_ℝ ∂μ := by
  set e : Fin 3 → ℝ³ := fun j ↦ EuclideanSpace.single j 1
  -- The bilinear form `(f, g) ↦ ⟪f, eⱼ × g⟫`.
  let B (j : Fin 3) : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (.id ℝ ℝ³)
    (LinearMap.toContinuousLinearMap (euclideanCrossProduct (e j)))
  have hB (j : Fin 3) (f g : ℝ³) : B j f g = ⟪f, euclideanCrossProduct (e j) g⟫_ℝ := by
    simp [B]
  -- Each pairing is integrable: it is bounded by `‖B j‖` times one of the integrable products.
  have hbound {f g : ℝ³ → ℝ³} {h : ℝ³ → ℝ} (hf : AEStronglyMeasurable f μ)
      (hg : AEStronglyMeasurable g μ) (hh : Integrable h μ) (hle : ∀ x, ‖f x‖ * ‖g x‖ ≤ h x)
      (j : Fin 3) : Integrable (fun x ↦ B j (f x) (g x)) μ := by
    refine (hh.const_mul ‖B j‖).mono' ((B j).continuous₂.comp_aestronglyMeasurable₂ hf hg)
      (.of_forall fun x ↦ ?_)
    exact ((B j).le_opNorm₂ _ _).trans (by rw [mul_assoc]; gcongr; exact hle x)
  have hdir {W : ℝ³ → ℝ³} (j : Fin 3) (x : ℝ³) : ‖fderiv ℝ W x (e j)‖ ≤ ‖fderiv ℝ W x‖ :=
    ((fderiv ℝ W x).le_opNorm _).trans (by simp [e])
  have hdirm {W : ℝ³ → ℝ³} (j : Fin 3) : AEStronglyMeasurable (fun x ↦ fderiv ℝ W x (e j)) μ :=
    ((measurable_fderiv ℝ W).apply_continuousLinearMap _).aestronglyMeasurable
  have hUm : AEStronglyMeasurable U μ := hU.continuous.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V μ := hV.continuous.aestronglyMeasurable
  have h₀ (j : Fin 3) := hbound hUm hVm hUV (fun _ ↦ le_rfl) j
  have h₁ (j : Fin 3) := hbound hUm (hdirm (W := V) j) hUV'
    (fun x ↦ mul_le_mul_of_nonneg_left (hdir j x) (norm_nonneg _)) j
  have h₂ (j : Fin 3) := hbound (hdirm (W := U) j) hVm hU'V
    (fun x ↦ mul_le_mul_of_nonneg_right (hdir j x) (norm_nonneg _)) j
  -- Both integrands are sums of the pairings over the standard basis.
  have hpt₁ (x : ℝ³) : ⟪U x, ωV x⟫_ℝ = ∑ j, B j (U x) (fderiv ℝ V x (e j)) := by
    simp [eq_sum_euclideanCrossProduct_of_vorticity_eq (hωV x), inner_sum, hB, e]
  have hpt₂ (x : ℝ³) : ⟪ωU x, V x⟫_ℝ = ∑ j, -B j (fderiv ℝ U x (e j)) (V x) := by
    rw [eq_sum_euclideanCrossProduct_of_vorticity_eq (hωU x), sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB, inner_euclideanCrossProduct_left]
  simp_rw [hpt₁, hpt₂]
  rw [integral_finsetSum _ fun j _ ↦ h₁ j,
    integral_finsetSum (f := fun j x ↦ -B j (fderiv ℝ U x (e j)) (V x)) _ fun j _ ↦ (h₂ j).neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_neg]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (h₂ j) (h₁ j) (h₀ j)
    (fun x _ ↦ hU x) (fun x _ ↦ hV x)

/-- **The curl is divergence-free.** The vorticity vector `ω = curl u` of a `C¹` field `u` on `ℝ³`
is solenoidal: `∫ ⟪ω, ∇φ⟫ = 0` for every test function `φ`. -/
theorem isSolenoidalOn_of_vorticity_eq {u ω : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u)
    (hω : ∀ x v, vorticity u x v = euclideanCrossProduct (ω x) v) : IsSolenoidalOn μ ⊤ ω := by
  refine isSolenoidalOn_iff.2
    ⟨(continuous_of_vorticity_eq hu hω).locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  -- Pair `ω` with the curl-free field `∇φ`, which has compact support.
  have hg : ContDiff ℝ 1 (∇ (φ : ℝ³ → ℝ)) := φ.contDiff.gradient_right (by simp)
  have hcs : HasCompactSupport (∇ (φ : ℝ³ → ℝ)) := φ.hasCompactSupport.gradient
  have hD := (hg.continuous_fderiv one_ne_zero).norm
  have hDu := (hu.continuous_fderiv one_ne_zero).norm
  have h := integral_inner_eq_integral_inner_of_vorticity_eq (μ := μ) (ωU := 0)
    (hg.differentiable one_ne_zero) (hu.differentiable one_ne_zero)
    (fun x v ↦ by simp [vorticity_gradient (φ.contDiff.contDiffAt.of_le (by simp))]) hω
    ((hg.continuous.norm.mul hu.continuous.norm).integrable_of_hasCompactSupport
      hcs.norm.mul_right)
    ((hg.continuous.norm.mul hDu).integrable_of_hasCompactSupport hcs.norm.mul_right)
    ((hD.mul hu.continuous.norm).integrable_of_hasCompactSupport (hcs.fderiv ℝ).norm.mul_right)
  simpa [real_inner_comm] using h

end TauCeti
