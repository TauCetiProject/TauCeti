/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Approximation

/-!
# Tangential derivatives on the reduced boundary

Let `F` be a finite-dimensional real inner product space of dimension `n`, and let `ν` be the
measure-theoretic outer normal (`TauCeti.outerNormal`) of a set `s ⊆ F`. For two vectors `v` and
`w`, the first-order operator

`M f = ⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f`

differentiates `f` in the direction `⟪v, ν⟫ w - ⟪w, ν⟫ v`, which is orthogonal to `ν`, so it is a
tangential derivative along the reduced boundary `∂*s`. For vectors `eⱼ`, `eₖ` of an orthonormal
basis it is the operator `νⱼ ∂ₖ - νₖ ∂ⱼ`. This file proves that `M f` has integral zero over
`∂*s` for the surface measure `Hⁿ⁻¹`, and the resulting formula of integration by parts, in which
there is no boundary term. The set `s` is arbitrary and the functions have values in real normed
spaces. The integral vanishes for `f` of class `C¹` with compact support, and, if `∂*s` is bounded,
for `f` of class `C¹` near the closure of `∂*s`. Integration by parts is stated in the second case.

The two statements over the frontier of a `C²` domain, with the outer unit normal, are in
`TauCeti.Analysis.BoundedVariation.LipschitzDomain.TangentialDerivative`.

## Main results

* `HasCompactSupport.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero`: the
  tangential derivative `M f` of a compactly supported function has integral zero over every reduced
  boundary, bounded or not.
* `Bornology.IsBounded.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero`: the
  tangential derivative `M f` has integral zero over a bounded reduced boundary.
* `Bornology.IsBounded.setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg`:
  integration by parts, `∫ B(f, M g) = -∫ B(M f, g)` for a continuous bilinear map `B`.

## References

* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, Wiley, 1983, Chapter 2.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapter 7.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Theorem 15.9 (the Gauss–Green formula on the reduced boundary).
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal RealInnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {s : Set F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace TauCeti

/-- The integrands of this file are integrable: `⟪v, ν⟫ g₁ - ⟪w, ν⟫ g₂` is integrable over a bounded
reduced boundary for `g₁` and `g₂` continuous on its closure. -/
private theorem integrableOn_reducedBoundary_smul_sub_smul
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {g₁ g₂ : F → G}
    (hg₁ : ContinuousOn g₁ (closure (reducedBoundary volume ⊤ s)))
    (hg₂ : ContinuousOn g₂ (closure (reducedBoundary volume ⊤ s))) (v w : F) :
    IntegrableOn (fun x ↦ ⟪v, outerNormal volume ⊤ s x⟫ • g₁ x -
      ⟪w, outerNormal volume ⊤ s x⟫ • g₂ x) (reducedBoundary volume ⊤ s) μHE[finrank ℝ F - 1] :=
  (hb.integrableOn_reducedBoundary_inner_outerNormal_smul (subset_univ _) hg₁ v).sub
    (hb.integrableOn_reducedBoundary_inner_outerNormal_smul (subset_univ _) hg₂ w)

/-- The case of a test function: the Gauss–Green formula for the divergence-free field
`Dφ w • v - Dφ v • w`. -/
private theorem setIntegral_reducedBoundary_testFunction_eq_zero (φ : 𝓓(⊤, ℝ)) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ φ x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ φ x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  -- The reduced boundary is empty unless `s` has locally finite perimeter.
  by_cases hs : LocallyIntegrableOn (s.indicator (1 : F → ℝ)) (⊤ : Opens F) volume ∧
      ∀ K, IsCompact K → K ⊆ (⊤ : Opens F) →
        ∃ U : Opens F, K ⊆ (U : Set F) ∧ totalVariationOn volume U (s.indicator 1) ≠ ∞
  swap
  · simp [reducedBoundary_eq_empty_of_not hs]
  have hφ : ContDiff ℝ 2 φ := φ.contDiff.of_le (by simp)
  have hc := φ.hasCompactSupport
  have hD : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal hs.1 hs.2
    (φ := fun x ↦ fderiv ℝ φ x w • v - fderiv ℝ φ x v • w) (by fun_prop)
    (((hc.fderiv_apply ℝ w).smul_right).sub ((hc.fderiv_apply ℝ v).smul_right)) (subset_univ _)
  simp only [(hφ.contDiffAt.isSymmSndFDerivAt (by simp)).trace_fderiv_smul_sub_smul_eq_zero
    (hD.differentiable one_ne_zero _), zero_mul, integral_zero, inner_sub_left,
    real_inner_smul_left] at h
  simpa only [smul_eq_mul, mul_comm] using h.symm

/-- The integrand of the vanishing integral is integrable over any reduced boundary, for a function
of class `C¹` with compact support. -/
private theorem integrableOn_reducedBoundary_smul_fderiv_sub_smul_fderiv {f : F → G}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v w : F) :
    IntegrableOn (fun x ↦ ⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) (reducedBoundary volume ⊤ s)
      μHE[finrank ℝ F - 1] := by
  have hD (u : F) : IntegrableOn (fun x ↦ fderiv ℝ f x u) (reducedBoundary volume ⊤ s)
      μHE[finrank ℝ F - 1] :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u)
  exact ((hD w).inner_outerNormal_smul v).sub ((hD v).inner_outerNormal_smul w)

/-- The scalar case, by approximation with test functions whose derivatives converge uniformly. -/
private theorem setIntegral_reducedBoundary_real_eq_zero {f : F → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  -- The approximations of `f` are supported in one compact set `K`.
  set K := cthickening 1 (tsupport f)
  have hK : IsCompact K := hc.isCompact.cthickening
  set C := 2 * ‖v‖ * ‖w‖ *
    (μHE[finrank ℝ F - 1] : Measure F).real (reducedBoundary volume ⊤ s ∩ K)
  -- It suffices to bound the integral by `C * ε` for every `ε > 0`.
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ C * ε)
    (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨φ, hφK, hφ⟩ := hf.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⊤) hc.isCompact
    subset_rfl one_pos (subset_univ _) hε
  rw [← sub_zero (∫ x in reducedBoundary volume ⊤ s, _ ∂_),
    ← setIntegral_reducedBoundary_testFunction_eq_zero (s := s) φ v w,
    ← integral_sub (integrableOn_reducedBoundary_smul_fderiv_sub_smul_fderiv hf hc v w)
      (integrableOn_reducedBoundary_smul_fderiv_sub_smul_fderiv (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport v w),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_reducedBoundary
      (inter_subset_left (t := K)) fun x hx ↦ by
        have hxK : x ∉ K := fun h ↦ hx.2 ⟨hx.1, h⟩
        simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hxK (self_subset_cthickening _ h),
          fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hxK (hφK h)]]
  refine (norm_setIntegral_le_of_norm_le_const
    (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top hK (subset_univ _))
    (C := 2 * ‖v‖ * ‖w‖ * ε) fun x hx ↦ ?_).trans_eq (by ring)
  have hbd (u z : F) : |⟪u, outerNormal volume ⊤ s x⟫ * (fderiv ℝ f x z - fderiv ℝ φ x z)| ≤
      ‖u‖ * (ε * ‖z‖) := by
    rw [abs_mul]
    gcongr
    · simpa [norm_outerNormal hx.1] using abs_real_inner_le_norm u (outerNormal volume ⊤ s x)
    · exact (fderiv ℝ f x - fderiv ℝ φ x).le_of_opNorm_le
        (by simpa only [dist_comm, dist_eq_norm] using (hφ x).2) z
  have h1 := abs_le.1 (hbd v w)
  have h2 := abs_le.1 (hbd w v)
  simp only [smul_eq_mul]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end TauCeti

/-- **Tangential derivatives of compactly supported functions integrate to zero over the reduced
boundary.** Let `s` be any set, with reduced boundary `∂*s` and outer normal `ν`. If `f` is of class
`C¹` with compact support, then for all vectors `v`, `w`,

`∫_{∂*s} (⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f) dHⁿ⁻¹ = 0`.

The reduced boundary need not be bounded; in particular this applies to test functions, and to a
half-space. For a bounded reduced boundary and `f` without compact support see
`Bornology.IsBounded.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero`. -/
theorem HasCompactSupport.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
    {f : F → G} (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  -- Continuous linear functionals reduce the statement to scalar functions.
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [← ℓ.integral_comp_comm (integrableOn_reducedBoundary_smul_fderiv_sub_smul_fderiv hf hc v w),
    ← setIntegral_reducedBoundary_real_eq_zero (s := s) (ℓ.contDiff.comp hf)
      (hc.comp_left (map_zero ℓ)) v w]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [ℓ.fderiv_comp_left (hf.differentiable one_ne_zero x)]

namespace Bornology.IsBounded

/-- **Tangential derivatives integrate to zero over the reduced boundary.** Let `s` be a set whose
reduced boundary `∂*s` is bounded, with outer normal `ν`. If `f` is of class `C¹` near every point
of the closure of `∂*s`, then for all vectors `v`, `w`,

`∫_{∂*s} (⟪v, ν⟫ ∂_w f - ⟪w, ν⟫ ∂_v f) dHⁿ⁻¹ = 0`.

If `s` does not have locally finite perimeter, the reduced boundary is empty. In dimension at most
one the integrand vanishes. -/
theorem setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
    (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s)) {f : F → G}
    (hf : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 f x) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
      ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) ∂μHE[finrank ℝ F - 1] = 0 := by
  -- Replace `f` by a compactly supported function of class `C¹`.
  obtain ⟨g, hg, hgc, hgf⟩ := hb.isCompact_closure.exists_contDiff_eventuallyEq 1 hf
  rw [← hgc.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero (s := s) hg v w]
  exact setIntegral_congr_fun measurableSet_reducedBoundary fun x hx ↦ by
    simp only [(hgf x (subset_closure hx)).fderiv_eq]

/-- **Integration by parts for tangential derivatives over the reduced boundary.** Let `s` be a set
whose reduced boundary `∂*s` is bounded, with outer normal `ν`, and let
`M h = ⟪v, ν⟫ ∂_w h - ⟪w, ν⟫ ∂_v h` for fixed vectors `v` and `w`. If `f` and `g` are of class `C¹`
near every point of the closure of `∂*s`, then for every continuous bilinear map `B`,

`∫_{∂*s} B(f, M g) dHⁿ⁻¹ = -∫_{∂*s} B(M f, g) dHⁿ⁻¹`. -/
theorem setIntegral_reducedBoundary_bilinear_smul_fderiv_sub_smul_fderiv_eq_neg
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (hb : Bornology.IsBounded (reducedBoundary volume ⊤ s))
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G) {f : F → G₁} {g : F → G₂}
    (hf : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 f x)
    (hg : ∀ x ∈ closure (reducedBoundary volume ⊤ s), ContDiffAt ℝ 1 g x) (v w : F) :
    ∫ x in reducedBoundary volume ⊤ s, B (f x) (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ g x w -
        ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ g x v) ∂μHE[finrank ℝ F - 1] =
      -∫ x in reducedBoundary volume ⊤ s, B (⟪v, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x w -
        ⟪w, outerNormal volume ⊤ s x⟫ • fderiv ℝ f x v) (g x) ∂μHE[finrank ℝ F - 1] := by
  set S := reducedBoundary volume ⊤ s
  have hf' : ContinuousOn f (closure S) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hg' : ContinuousOn g (closure S) := fun x hx ↦
    (hg x hx).continuousAt.continuousWithinAt
  have hDf (u : F) : ContinuousOn (fun x ↦ fderiv ℝ f x u) (closure S) := fun x hx ↦
    (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hDg (u : F) : ContinuousOn (fun x ↦ fderiv ℝ g x u) (closure S) := fun x hx ↦
    (((hg x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hi₁ := integrableOn_reducedBoundary_smul_sub_smul hb
    (g₁ := fun x ↦ B (f x) (fderiv ℝ g x w)) (g₂ := fun x ↦ B (f x) (fderiv ℝ g x v))
    ((B.continuous.comp_continuousOn hf').clm_apply (hDg w))
    ((B.continuous.comp_continuousOn hf').clm_apply (hDg v)) v w
  have hi₂ := integrableOn_reducedBoundary_smul_sub_smul hb
    (g₁ := fun x ↦ B (fderiv ℝ f x w) (g x)) (g₂ := fun x ↦ B (fderiv ℝ f x v) (g x))
    ((B.continuous.comp_continuousOn (hDf w)).clm_apply hg')
    ((B.continuous.comp_continuousOn (hDf v)).clm_apply hg') v w
  rw [eq_neg_iff_add_eq_zero]
  simp only [map_sub, map_smul, sub_apply, smul_apply]
  rw [← integral_add hi₁ hi₂,
    ← hb.setIntegral_reducedBoundary_smul_fderiv_sub_smul_fderiv_eq_zero
      (f := fun x ↦ B (f x) (g x)) (fun x hx ↦
        (B.contDiff.contDiffAt.comp x (hf x hx)).clm_apply (hg x hx)) v w]
  refine setIntegral_congr_fun measurableSet_reducedBoundary fun x hx ↦ ?_
  have hD := B.fderiv_of_bilinear ((hf x (subset_closure hx)).differentiableAt one_ne_zero)
    ((hg x (subset_closure hx)).differentiableAt one_ne_zero)
  simp only [hD, add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, smul_add]
  abel

end Bornology.IsBounded
