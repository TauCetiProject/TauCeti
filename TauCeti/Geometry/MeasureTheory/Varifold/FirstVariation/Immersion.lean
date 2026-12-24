/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.OrthogonalLeftInverse

/-!
# The tangential divergence along an immersion

Let `ψ : U → E` be a map of class `C²` near `t` between Euclidean spaces with injective derivative
at `t`, let `S = dψ_t(U)` be its tangent plane, and let `w = normDet (dψ)` be the density of the
induced metric in the coordinates `U`, that is, `√det g`. If the vector field `X` on `E` is tangent
to the image with coordinates `Y`, so that `X (ψ s) = dψ_s (Y s)` for `s` near `t`, then

  `w(t) div_S X (ψ t) = div (w Y) (t)`,

where `div_S X` is the tangential divergence `Euclidean.tangentialDivergence`
(`Euclidean.normDet_mul_tangentialDivergence_eq_trace_fderiv`). This is the coordinate formula for
the divergence of the induced metric: the normal part of the derivative of `X` does not contribute,
since the trace is taken over `S`. For `Y = (φ / w) v` with a constant vector `v` it gives
`w div_S X = ∂_v φ` (`Euclidean.normDet_mul_tangentialDivergence_eq_fderiv`), the choice of test
field in the constancy theorem for stationary varifolds.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §41.
-/

public section

open Filter Function Module
open scoped Topology

namespace Euclidean

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ψ : U → E} {X : E → E} {t : U}

/-- **The tangential divergence of a tangent field in coordinates.** If `ψ` is of class `C²` near
`t` with injective derivative at `t`, and `X (ψ s) = dψ_s (Y s)` for `s` near `t`, then
`w(t) div_S X (ψ t) = div (w Y) (t)`, where `S` is the range of `dψ_t` and `w = normDet (dψ)`. -/
theorem normDet_mul_tangentialDivergence_eq_trace_fderiv {Y : U → U} (hψ : ContDiffAt ℝ 2 ψ t)
    (hi : Injective (fderiv ℝ ψ t)) (hX : DifferentiableAt ℝ X (ψ t))
    (hY : DifferentiableAt ℝ Y t) (h : ∀ᶠ s in 𝓝 t, X (ψ s) = fderiv ℝ ψ s (Y s)) :
    (fderiv ℝ ψ t).toLinearMap.normDet *
        tangentialDivergence X (ψ t) (fderiv ℝ ψ t).range.starProjection =
      LinearMap.trace ℝ U
        (fderiv ℝ (fun s ↦ (fderiv ℝ ψ s).toLinearMap.normDet • Y s) t : U →ₗ[ℝ] U) := by
  set A := fderiv ℝ ψ t
  have hA : A.HasLeftInverse := .of_injective_of_finiteDimensional hi
  set L := A.orthogonalLeftInverse
  have hL : L ∘L A = 1 := ContinuousLinearMap.orthogonalLeftInverse_comp_self hA
  have hLP : A ∘L L = A.range.starProjection :=
    ContinuousLinearMap.comp_orthogonalLeftInverse_eq_starProjection hA
  set B := fderiv ℝ (fderiv ℝ ψ) t
  have hB : HasFDerivAt (fderiv ℝ ψ) B t :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm (u v : U) : B u v = B v u :=
    (hψ.isSymmSndFDerivAt (by simp)).eq u v
  -- Differentiate `X ∘ ψ = dψ (Y)`.
  have hXA : fderiv ℝ X (ψ t) ∘L A = B (Y t) + A ∘L fderiv ℝ Y t := by
    have h₁ := hX.hasFDerivAt.comp t (hψ.differentiableAt two_ne_zero).hasFDerivAt
    have h₂ := (hB.clm_apply hY.hasFDerivAt).congr_of_eventuallyEq h
    rw [h₁.unique h₂]
    ext v
    simp [hsymm v (Y t), A, add_comm]
  have hdiv : tangentialDivergence X (ψ t) A.range.starProjection =
      TauCeti.traceCLM ℝ U (L ∘L B (Y t)) + TauCeti.traceCLM ℝ U (fderiv ℝ Y t) := by
    have h₁ : L ∘L fderiv ℝ X (ψ t) ∘L A = L ∘L B (Y t) + fderiv ℝ Y t := by
      rw [hXA, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hL,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    rw [← map_add, ← h₁, tangentialDivergence_def, ← hLP, TauCeti.traceCLM_apply]
    -- The trace of `A ∘ (L ∘ DX)` over `E` is that of `(L ∘ DX) ∘ A` over `U`.
    exact LinearMap.trace_comp_comm' (A : U →ₗ[ℝ] E) (L ∘L fderiv ℝ X (ψ t) : E →ₗ[ℝ] U) |>.symm
  have hw : HasFDerivAt (fun s ↦ (fderiv ℝ ψ s).toLinearMap.normDet)
      ((A.toLinearMap.normDet • (TauCeti.traceCLM ℝ U).comp
        (ContinuousLinearMap.compL ℝ U E U L)).comp B) t :=
    (ContinuousLinearMap.hasFDerivAt_normDet hL (hLP ▸ isSelfAdjoint_starProjection _)).comp t hB
  have hsmul (c : U →L[ℝ] ℝ) (u : U) :
      (c.smulRight u : U →ₗ[ℝ] U) = (c : U →ₗ[ℝ] ℝ).smulRight u := by
    ext
    simp
  rw [(hw.fun_smul hY.hasFDerivAt).fderiv, hdiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, hsmul, LinearMap.trace_smulRight,
    ← TauCeti.traceCLM_apply]
  simp [mul_add, add_comm, A]

/-- If `X` is tangent along the immersion `ψ` with coordinates `(φ / w) v`, where
`w = normDet (dψ)` and `v` is a constant vector, then `w div_S X = ∂_v φ`. -/
theorem normDet_mul_tangentialDivergence_eq_fderiv {φ : U → ℝ} {v : U} (hψ : ContDiffAt ℝ 2 ψ t)
    (hi : Injective (fderiv ℝ ψ t)) (hX : DifferentiableAt ℝ X (ψ t))
    (hφ : DifferentiableAt ℝ φ t)
    (h : ∀ᶠ s in 𝓝 t,
      X (ψ s) = fderiv ℝ ψ s ((φ s / (fderiv ℝ ψ s).toLinearMap.normDet) • v)) :
    (fderiv ℝ ψ t).toLinearMap.normDet *
        tangentialDivergence X (ψ t) (fderiv ℝ ψ t).range.starProjection = fderiv ℝ φ t v := by
  have hψ' : ContDiffAt ℝ 1 (fderiv ℝ ψ) t := hψ.fderiv_right (by norm_num)
  have hw : ContDiffAt ℝ 1 (fun s ↦ (fderiv ℝ ψ s).toLinearMap.normDet) t :=
    (ContinuousLinearMap.contDiffAt_normDet hi).comp t hψ'
  have hw0 : (fderiv ℝ ψ t).toLinearMap.normDet ≠ 0 :=
    ((fderiv ℝ ψ t).toLinearMap.normDet_ne_zero_tfae.out 1 5).2 hi
  have hφw : DifferentiableAt ℝ (fun s ↦ φ s / (fderiv ℝ ψ s).toLinearMap.normDet) t := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      hφ.fun_mul ((hw.inv hw0).differentiableAt one_ne_zero)
  rw [normDet_mul_tangentialDivergence_eq_trace_fderiv hψ hi hX (hφw.smul_const v) h]
  have heq : (fun s ↦ (fderiv ℝ ψ s).toLinearMap.normDet •
      (φ s / (fderiv ℝ ψ s).toLinearMap.normDet) • v) =ᶠ[𝓝 t] fun s ↦ φ s • v := by
    filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    rw [smul_smul, mul_div_cancel₀ _ hs]
  rw [heq.fderiv_eq, (hφ.hasFDerivAt.smul_const v).fderiv]
  simp

end Euclidean
