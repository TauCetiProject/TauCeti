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

Let `ν` be a unit vector of a finite-dimensional real inner product space `E` of dimension `n`, and
`c` a real number. The function `u(x) = λ (⟪x, ν⟫ - c)⁺`, `λ > 0`, is the one-dimensional profile
with free boundary the hyperplane `{⟪x, ν⟫ = c}` and slope `λ` there. Along a compactly supported
vector field `ξ`, the first inner variation of its Alt–Caffarelli energy
`∫ (|∇u|² + Q² 1_{u > 0})` is

`(Q² - λ²) ∫_{⟪x, ν⟫ = c} ⟪ξ, ν⟫ dμHE[n - 1]`

(`TauCeti.hasFirstInnerVariation_altCaffarelliEnergy_halfSpace`): moving the positivity set,
on which the energy density is `λ² + Q²`, contributes `λ² + Q²` times the flux of `ξ` through the
free boundary, and the change of the gradient contributes `-2 λ²` times it. So, for `Q ≥ 0`, the
function `u` is stationary under inner variations exactly when `λ = Q`
(`TauCeti.isInnerVariationStationaryOn_altCaffarelliEnergy_halfSpace_iff`), which for this `u` is
the free boundary condition `|∇u| = Q` of the one-phase Bernoulli problem. In coordinates, with
`c = 0`, this is the statement for `λ xᵢ⁺` on Euclidean space
(`TauCeti.altCaffarelli_halfSpace_stationary_iff`).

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : E} {lam Q c : ℝ}

/-- The half-space profile `x ↦ λ (⟪x, ν⟫ - c)⁺` is Lipschitz with constant `|λ| ‖ν‖`. -/
theorem lipschitzWith_const_mul_max_inner_sub_const (lam c : ℝ) (ν : E) :
    LipschitzWith (‖lam‖₊ * ‖ν‖₊) fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0 := by
  have h : LipschitzWith ‖ν‖₊ fun x : E ↦ ⟪x, ν⟫ - c := by
    refine .of_dist_le_mul fun x y ↦ ?_
    rw [dist_sub_right, Real.dist_eq, ← inner_sub_left, dist_eq_norm, mul_comm]
    exact abs_real_inner_le_norm _ _
  exact (lipschitzWith_smul lam).comp (h.max_const 0)

/-- The gradient of the half-space profile `x ↦ λ (⟪x, ν⟫ - c)⁺` is `λ ν` on the open half-space
`{c < ⟪x, ν⟫}` and, by the convention for points of non-differentiability, zero elsewhere. -/
theorem gradient_const_mul_max_inner_sub_const [CompleteSpace E] (lam c : ℝ) (ν x : E) :
    ∇ (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) x =
      indicator {x | c < ⟪x, ν⟫} (fun _ ↦ lam • ν) x := by
  have hν : ∇ (fun x : E ↦ ⟪x, ν⟫ - c) = fun _ ↦ ν := by
    ext1 x
    simp only [sub_eq_add_neg, gradient_add_const, real_inner_comm ν]
    exact gradient_inner_const_left ν x
  have hS : (fun x : E ↦ ⟪x, ν⟫ - c) ⁻¹' Ioi 0 = {x | c < ⟪x, ν⟫} := by ext; simp
  rw [gradient_const_mul, gradient_max_const_eq_indicator, hν, hS, conj_trivial,
    ← indicator_const_smul_apply]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ξ : E → E} {D : Set E}

/-- The first inner variation of the half-space profile, as an integral over its positivity set,
is a flux through the free boundary. -/
private theorem integral_halfSpace (hν : ‖ν‖ = 1) (hlam : 0 < lam) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) :
    ∫ x, (2 * ⟪∇ (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) x,
          fderiv ℝ ξ x (∇ (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) x)⟫ -
        (‖∇ (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) x‖ ^ 2 +
            Q ^ 2 * indicator {y | 0 < lam * max (⟪y, ν⟫ - c) 0} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) =
      (Q ^ 2 - lam ^ 2) * ∫ x in {x | ⟪x, ν⟫ = c}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1] := by
  have hpos (x : E) : 0 < lam * max (⟪x, ν⟫ - c) 0 ↔ c < ⟪x, ν⟫ := by
    rw [mul_pos_iff_of_pos_left hlam, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos]
  have hH : MeasurableSet {x : E | c < ⟪x, ν⟫} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hν' : ‖-ν‖ = 1 := by rwa [norm_neg]
  have hHν : {x : E | ⟪x, -ν⟫ < -c} = {x | c < ⟪x, ν⟫} := by ext; simp
  have hBν : {x : E | ⟪x, -ν⟫ = -c} = {x | ⟪x, ν⟫ = c} := by ext; simp
  have hη : ContDiff ℝ 1 fun x ↦ ⟪ξ x, ν⟫ := hξ.inner ℝ contDiff_const
  have hηc : HasCompactSupport fun x ↦ ⟪ξ x, ν⟫ :=
    hξc.comp_left (g := fun y ↦ ⟪y, ν⟫) (inner_zero_left _)
  -- The two boundary terms, from the divergence theorem on the half-space `{c < ⟪x, ν⟫}`.
  have h₁ := setIntegral_setOf_inner_lt_fderiv_apply hν' (-c) hη hηc ν
  have h₂ := setIntegral_setOf_inner_lt_trace_fderiv hν' (-c) hξ hξc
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
    simpa only [traceCLM_apply] using (traceCLM ℝ E).integrable_comp
      (hDξ.integrable_of_hasCompactSupport (hξc.fderiv ℝ))
  calc _ = ∫ x, indicator {x | c < ⟪x, ν⟫} (fun x ↦ 2 * lam ^ 2 * ⟪ν, fderiv ℝ ξ x ν⟫ -
        (lam ^ 2 + Q ^ 2) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [gradient_const_mul_max_inner_sub_const, hpos]
        by_cases hx : c < ⟪x, ν⟫
        · simp only [mem_ofPred_eq, hx, indicator_of_mem, Pi.one_apply, map_smul, norm_smul, hν,
            mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
          ring
        · simp [hx]
    _ = _ := by
        rw [integral_indicator hH, integral_sub (hi₁.integrableOn.const_mul _)
          (hi₂.integrableOn.const_mul _), integral_const_mul, integral_const_mul, h₁, h₂]
        ring

/-- The half-space profile has finite Alt–Caffarelli energy on every set with compact closure. -/
private theorem altCaffarelliEnergy_halfSpace_ne_top (lam c : ℝ) (ν : E)
    (hD : IsCompact (closure D)) :
    altCaffarelliEnergy Q (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) D ≠ ⊤ :=
  ne_top_of_le_ne_top (altCaffarelliEnergy_ne_top_of_locallyLipschitzOn isOpen_univ
    (lipschitzWith_const_mul_max_inner_sub_const lam c ν).locallyLipschitz.locallyLipschitzOn hD
    (subset_univ _)) (altCaffarelliEnergy_mono_set subset_closure)

/-- **The first inner variation of the half-space profile.** Let `ν` be a unit vector, `c` a real
number and `λ > 0`. On a set `D` with compact closure, the Alt–Caffarelli energy has at
`u(x) = λ (⟪x, ν⟫ - c)⁺`, along a `C¹` vector field `ξ` with compact support in `D`, first inner
variation `(Q² - λ²) ∫_{⟪x, ν⟫ = c} ⟪ξ, ν⟫`, the integral being against `(n - 1)`-dimensional
Hausdorff measure on the free boundary. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy_halfSpace (hν : ‖ν‖ = 1) (c : ℝ)
    (hlam : 0 < lam) (hDc : IsCompact (closure D)) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) ξ D
      ((Q ^ 2 - lam ^ 2) * ∫ x in {x | ⟪x, ν⟫ = c}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1]) := by
  rw [← integral_halfSpace hν hlam hξ hξc]
  exact hasFirstInnerVariation_altCaffarelliEnergy_integral (by fun_prop)
    (altCaffarelliEnergy_halfSpace_ne_top lam c ν hDc) hξ hξc hξD

/-- There is a smooth compactly supported vector field with positive flux through a hyperplane
orthogonal to a unit vector `ν`. -/
private theorem exists_flux_pos (hν : ‖ν‖ = 1) (c : ℝ) : ∃ ξ : E → E, ContDiff ℝ ∞ ξ ∧
    HasCompactSupport ξ ∧ 0 < ∫ x in {x | ⟪x, ν⟫ = c}, ⟪ξ x, ν⟫ ∂μHE[finrank ℝ E - 1] := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ φ (x - c • ν) • ν,
    (φ.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const,
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (c • ν))).smul_right, ?_⟩
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  rw [setIntegral_setOf_inner_eq hν]
  simp only [add_sub_cancel_left]
  refine (φ.continuous.comp continuous_subtypeVal).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (φ.hasCompactSupport.comp_isClosedEmbedding
      (Submodule.isClosed_of_finiteDimensional _).isClosedEmbedding_subtypeVal)
    (fun _ ↦ φ.nonneg) (x := 0) ?_
  simpa using (φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)).ne'

/-- **Half-space solutions of the Alt–Caffarelli problem.** Let `ν` be a unit vector, `c` a
real number, `λ > 0` and `Q ≥ 0`. The function `x ↦ λ (⟪x, ν⟫ - c)⁺` is stationary for the
Alt–Caffarelli energy under inner variations exactly when `λ = Q`. -/
theorem isInnerVariationStationaryOn_altCaffarelliEnergy_halfSpace_iff (hν : ‖ν‖ = 1) (c : ℝ)
    (hlam : 0 < lam) (hQ : 0 ≤ Q) :
    IsInnerVariationStationaryOn (altCaffarelliEnergy Q)
      (fun x : E ↦ lam * max (⟪x, ν⟫ - c) 0) univ ↔ lam = Q := by
  rw [isInnerVariationStationaryOn_altCaffarelliEnergy_iff isOpen_univ (by fun_prop)
    fun D _ hDc _ ↦ altCaffarelliEnergy_halfSpace_ne_top lam c ν hDc]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨ξ, hξ, hξc, hpos⟩ := exists_flux_pos hν c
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
    (ν := EuclideanSpace.single i (1 : ℝ)) (by simp) 0 hlam hQ

end TauCeti
