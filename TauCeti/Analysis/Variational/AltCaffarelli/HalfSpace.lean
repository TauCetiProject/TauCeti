/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Variational.AltCaffarelli.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.FDeriv.Clamp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Half-space solutions of the Alt–Caffarelli problem

Let `ν` be a unit vector of a finite-dimensional real inner product space `E` of dimension `n`. The
function `u(x) = λ ⟪x, ν⟫⁺`, `λ > 0`, is the one-dimensional profile with free boundary the
hyperplane `{⟪x, ν⟫ = 0}` and slope `λ` there. Along a compactly supported vector field `ξ`, the
first inner variation of its Alt–Caffarelli energy `∫ (|∇u|² + Q² 1_{u > 0})` is

`(Q² - λ²) ∫_{⟪x, ν⟫ = 0} ⟪ξ, ν⟫ dμHE[n - 1]`

(`TauCeti.hasFirstInnerVariation_altCaffarelliEnergy_halfSpace`): moving the positivity set,
on which the energy density is `λ² + Q²`, contributes `λ² + Q²` times the flux of `ξ` through the
free boundary, and the change of the gradient contributes `-2 λ²` times it. So, for `Q ≥ 0`, `u`
is stationary under inner variations exactly when `λ = Q`
(`TauCeti.isInnerVariationStationaryOn_altCaffarelliEnergy_halfSpace_iff`), which is the free
boundary condition `|∇u| = Q` of the one-phase Bernoulli problem. In coordinates this is the
statement for `λ xᵢ⁺` on Euclidean space (`TauCeti.altCaffarelli_halfSpace_stationary_iff`).

## References

* H. W. Alt, L. A. Caffarelli, *Existence and regularity for a minimum problem with free boundary*,
  J. Reine Angew. Math. 325 (1981), 105–144.
* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Module Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : E} {lam Q : ℝ}

/-- The half-space profile `x ↦ λ ⟪x, ν⟫⁺` is locally Lipschitz. -/
private theorem locallyLipschitz_halfSpace (lam : ℝ) (ν : E) :
    LocallyLipschitz fun x : E ↦ lam * max ⟪x, ν⟫ 0 := by
  have h : ContDiff ℝ 1 fun x : E ↦ ⟪x, ν⟫ := contDiff_id.inner ℝ contDiff_const
  exact (lipschitzWith_smul lam).locallyLipschitz.comp (h.locallyLipschitz.max_const 0)

private theorem gradient_halfSpace [CompleteSpace E] (lam : ℝ) (ν x : E) :
    ∇ (fun x : E ↦ lam * max ⟪x, ν⟫ 0) x = indicator {x | 0 < ⟪x, ν⟫} (fun _ ↦ lam • ν) x := by
  have h : ∇ (fun x : E ↦ max ⟪x, ν⟫ 0) x = indicator {x | 0 < ⟪x, ν⟫} (fun _ ↦ ν) x := by
    rw [gradient, fderiv_max_const_eq_indicator]
    by_cases hx : 0 < ⟪x, ν⟫
    · rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx), ← gradient]
      simpa only [real_inner_comm] using gradient_inner_const_left (𝕜 := ℝ) ν x
    · rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx), map_zero]
  rw [gradient_const_mul, h, conj_trivial, ← indicator_const_smul_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ξ : E → E} {D : Set E}

/-- The first inner variation of the half-space profile, as an integral over its positivity set,
is a flux through the free boundary. -/
private theorem integral_halfSpace (hν : ‖ν‖ = 1) (hlam : 0 < lam) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) :
    ∫ x, (2 * ⟪∇ (fun x : E ↦ lam * max ⟪x, ν⟫ 0) x,
          fderiv ℝ ξ x (∇ (fun x : E ↦ lam * max ⟪x, ν⟫ 0) x)⟫ -
        (‖∇ (fun x : E ↦ lam * max ⟪x, ν⟫ 0) x‖ ^ 2 +
            Q ^ 2 * indicator {y | 0 < lam * max ⟪y, ν⟫ 0} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) =
      (Q ^ 2 - lam ^ 2) * ∫ x in {x | ⟪x, ν⟫ = 0}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1] := by
  have hpos (x : E) : 0 < lam * max ⟪x, ν⟫ 0 ↔ 0 < ⟪x, ν⟫ := by
    rw [mul_pos_iff_of_pos_left hlam, lt_max_iff, or_iff_left (lt_irrefl _)]
  have hH : MeasurableSet {x : E | 0 < ⟪x, ν⟫} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hν' : ‖-ν‖ = 1 := by rwa [norm_neg]
  have hHν : {x : E | ⟪x, -ν⟫ < 0} = {x | 0 < ⟪x, ν⟫} := by ext; simp
  have hBν : {x : E | ⟪x, -ν⟫ = 0} = {x | ⟪x, ν⟫ = 0} := by ext; simp
  have hη : ContDiff ℝ 1 fun x ↦ ⟪ξ x, ν⟫ := hξ.inner ℝ contDiff_const
  have hηc : HasCompactSupport fun x ↦ ⟪ξ x, ν⟫ :=
    hξc.comp_left (g := fun y ↦ ⟪y, ν⟫) (inner_zero_left _)
  -- The two boundary terms, from the divergence theorem on the half-space `{0 < ⟪x, ν⟫}`.
  have h₁ := setIntegral_setOf_inner_lt_fderiv_apply hν' 0 hη hηc ν
  have h₂ := setIntegral_setOf_inner_lt_trace_fderiv hν' 0 hξ hξc
  rw [hHν, hBν] at h₁ h₂
  have hDν (x : E) : fderiv ℝ (fun x ↦ ⟪ξ x, ν⟫) x ν = ⟪ν, fderiv ℝ ξ x ν⟫ := by
    rw [fderiv_inner_apply ℝ (hξ.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp [real_inner_comm]
  simp only [hDν, inner_neg_right, integral_neg, real_inner_self_eq_norm_sq, hν] at h₁ h₂
  have hDξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  have hi₁ : Integrable fun x ↦ ⟪ν, fderiv ℝ ξ x ν⟫ := by
    simp only [← hDν]
    exact ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (hηc.fderiv_apply (𝕜 := ℝ) ν)
  have hi₂ : Integrable fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap := by
    have h : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap :=
      continuous_trace.comp hDξ
    exact h.integrable_of_hasCompactSupport ((hξc.fderiv ℝ).comp_left
      (g := fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) (by simp))
  calc _ = ∫ x, indicator {x | 0 < ⟪x, ν⟫} (fun x ↦ 2 * lam ^ 2 * ⟪ν, fderiv ℝ ξ x ν⟫ -
        (lam ^ 2 + Q ^ 2) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [gradient_halfSpace, hpos]
        by_cases hx : 0 < ⟪x, ν⟫
        · simp [hx, norm_smul, hν, inner_smul_left, inner_smul_right]
          ring
        · simp [hx]
    _ = _ := by
        rw [integral_indicator hH, integral_sub (hi₁.integrableOn.const_mul _)
          (hi₂.integrableOn.const_mul _), integral_const_mul, integral_const_mul, h₁, h₂]
        ring

/-- **The first inner variation of the half-space profile.** Let `ν` be a unit vector and `λ > 0`.
On an open set `D` with compact closure, the Alt–Caffarelli energy has at `u(x) = λ ⟪x, ν⟫⁺`, along
a `C¹` vector field `ξ` with compact support in `D`, first inner variation
`(Q² - λ²) ∫_{⟪x, ν⟫ = 0} ⟪ξ, ν⟫`, the integral being against `(n - 1)`-dimensional Hausdorff
measure on the free boundary. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy_halfSpace (hν : ‖ν‖ = 1) (hlam : 0 < lam)
    (hD : IsOpen D) (hDc : IsCompact (closure D)) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) (fun x : E ↦ lam * max ⟪x, ν⟫ 0) ξ D
      ((Q ^ 2 - lam ^ 2) * ∫ x in {x | ⟪x, ν⟫ = 0}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1]) := by
  have hu := (locallyLipschitz_halfSpace lam ν).locallyLipschitzOn (s := univ)
  rw [← integral_halfSpace hν hlam hξ hξc, ← setIntegral_univ,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero .univ (subset_univ D)]
  · exact hasFirstInnerVariation_altCaffarelliEnergy hD (hu.mono (subset_univ _))
      (ne_top_of_le_ne_top (altCaffarelliEnergy_ne_top_of_locallyLipschitzOn isOpen_univ hu hDc
        (subset_univ _)) (altCaffarelliEnergy_mono_set subset_closure))
      hξ hξc hξD
  · intro x hx
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx.2 (hξD h)]

/-- There is a smooth compactly supported vector field with positive flux through the hyperplane
orthogonal to a unit vector `ν`. -/
private theorem exists_flux_pos (hν : ‖ν‖ = 1) : ∃ ξ : E → E, ContDiff ℝ ∞ ξ ∧
    HasCompactSupport ξ ∧ 0 < ∫ x in {x | ⟪x, ν⟫ = 0}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1] := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ φ x • ν, φ.contDiff.smul contDiff_const, φ.hasCompactSupport.smul_right, ?_⟩
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  rw [setIntegral_setOf_inner_eq hν]
  simp only [zero_smul, zero_add]
  refine (φ.continuous.comp continuous_subtypeVal).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (φ.hasCompactSupport.comp_isClosedEmbedding
      (Submodule.isClosed_of_finiteDimensional _).isClosedEmbedding_subtypeVal)
    (fun _ ↦ φ.nonneg) (x := 0) ?_
  simpa using (φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)).ne'

/-- **Half-space solutions of the Alt–Caffarelli problem.** Let `ν` be a unit vector, `λ > 0` and
`Q ≥ 0`. The function `x ↦ λ ⟪x, ν⟫⁺` is stationary for the Alt–Caffarelli energy under inner
variations exactly when `λ = Q`. -/
theorem isInnerVariationStationaryOn_altCaffarelliEnergy_halfSpace_iff (hν : ‖ν‖ = 1)
    (hlam : 0 < lam) (hQ : 0 ≤ Q) :
    IsInnerVariationStationaryOn (altCaffarelliEnergy Q) (fun x : E ↦ lam * max ⟪x, ν⟫ 0) univ ↔
      lam = Q := by
  rw [isInnerVariationStationaryOn_altCaffarelliEnergy_iff isOpen_univ
    (locallyLipschitz_halfSpace lam ν).locallyLipschitzOn]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨ξ, hξ, hξc, hpos⟩ := exists_flux_pos hν
    have h0 := h ξ hξ hξc (subset_univ _)
    rw [setIntegral_univ, integral_halfSpace hν hlam (hξ.of_le (mod_cast le_top)) hξc, mul_eq_zero,
      or_iff_left hpos.ne', sub_eq_zero] at h0
    exact ((sq_eq_sq₀ hQ hlam.le).1 h0).symm
  · rintro rfl ξ hξ hξc -
    rw [setIntegral_univ, integral_halfSpace hν hlam (hξ.of_le (mod_cast le_top)) hξc, sub_self,
      zero_mul]

/-- **Half-space solutions of the Alt–Caffarelli problem, in coordinates.** For `λ > 0` and `Q ≥ 0`
the function `x ↦ λ xᵢ⁺` on Euclidean space is stationary for the Alt–Caffarelli energy under inner
variations exactly when `λ = Q`. -/
theorem altCaffarelli_halfSpace_stationary_iff {ι : Type*} [Fintype ι] (i : ι) (hlam : 0 < lam)
    (hQ : 0 ≤ Q) :
    IsInnerVariationStationaryOn (altCaffarelliEnergy Q)
      (fun x : EuclideanSpace ℝ ι ↦ lam * max (x i) 0) univ ↔ lam = Q := by
  classical
  simpa [EuclideanSpace.inner_single_right] using
    isInnerVariationStationaryOn_altCaffarelliEnergy_halfSpace_iff
    (ν := EuclideanSpace.single i (1 : ℝ)) (by simp) hlam hQ

end TauCeti
