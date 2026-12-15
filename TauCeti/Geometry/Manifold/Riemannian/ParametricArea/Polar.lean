/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Polar estimates for parametric area

The radius times the pointwise Riemannian Jacobian is bounded by the product of the
radial and angular speeds. A separable bound on that product bounds the parametric
area over `closedBall 0 R` by the product of radial and angular integrals. These
estimates give the parametric area bound for a normal cone.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 18.28.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Complex Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Real

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The polar area density is bounded by the product of the radial and angular speeds. -/
theorem mul_riemannianJacobian_circleMap_le (f : ℂ → M) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    r * riemannianJacobian (I := I) Complex.orthonormalBasisOneI.toBasis f
        (circleMap 0 r θ) ≤
      ‖curveVelocity I (fun s ↦ f (circleMap 0 s θ)) r‖ *
        ‖curveVelocity I (fun t ↦ f (circleMap 0 r t)) θ‖ := by
  let D : ℂ →L[ℝ] TangentSpace I (f (circleMap 0 r θ)) :=
    mfderiv 𝓘(ℝ, ℂ) I f (circleMap 0 r θ)
  have hJ : riemannianJacobian (I := I) Complex.orthonormalBasisOneI.toBasis f
      (circleMap 0 r θ) = D.toLinearMap.normDet :=
    riemannianJacobian_eq_normDet _ _ _
  rw [hJ]
  by_cases hf : MDifferentiableAt 𝓘(ℝ, ℂ) I f (circleMap 0 r θ)
  · let b := Complex.orthonormalBasisOneI.map (rotation (Circle.exp θ))
    have hb₀ : b 0 = Complex.exp (θ * Complex.I) := by
      simp [b, rotation_apply, Circle.coe_exp, Complex.coe_orthonormalBasisOneI]
    have hb₁ : r • b 1 = circleMap 0 r θ * Complex.I := by
      simp [b, rotation_apply, Circle.coe_exp, Complex.coe_orthonormalBasisOneI,
        circleMap, real_smul, mul_assoc]
    have hradial := hf.curveVelocity_comp_mfderiv
      (g := fun s ↦ circleMap 0 s θ) (hasDerivAt_circleMap_radius 0 r θ)
    have hangular := hf.curveVelocity_comp_mfderiv
      (g := circleMap 0 r) (hasDerivAt_circleMap 0 r θ)
    have hradial' : curveVelocity I (fun s ↦ f (circleMap 0 s θ)) r = D (b 0) :=
      hradial.trans (congrArg D hb₀.symm)
    have hangular' : curveVelocity I (fun t ↦ f (circleMap 0 r t)) θ = r • D (b 1) :=
      hangular.trans ((congrArg D hb₁.symm).trans (D.map_smul r (b 1)))
    rw [hradial', hangular', norm_smul, Real.norm_of_nonneg hr]
    calc
      _ ≤ r * ∏ i, ‖D (b i)‖ :=
        mul_le_mul_of_nonneg_left (LinearMap.normDet_le_prod_norm D.toLinearMap b) hr
      _ = _ := by rw [Fin.prod_univ_two]; ring
  · have hD : D = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
    rw [hD, ContinuousLinearMap.toLinearMap_zero]
    rw [LinearMap.normDet_zero, Complex.finrank_real_complex,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity

/-- A separable bound on the product of polar speeds bounds the disk's parametric area by
    the product of the radial and angular integrals. -/
theorem parametricAreaOn_closedBall_le_polar
    (f : ℂ → M) {R : ℝ} {A B : ℝ → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B)
    (h : ∀ r ∈ Ioc 0 R, ∀ θ ∈ Ioo (-π) π,
      ENNReal.ofReal (‖curveVelocity I (fun s ↦ f (circleMap 0 s θ)) r‖ *
        ‖curveVelocity I (fun t ↦ f (circleMap 0 r t)) θ‖) ≤ A r * B θ) :
    parametricAreaOn I f (closedBall 0 R) ≤
      (∫⁻ r in Ioc 0 R, A r) * ∫⁻ θ in Ioo (-π) π, B θ := by
  let S : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-π) π
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hSsub : S ⊆ _root_.polarCoord.target := by
    rw [_root_.polarCoord_target]
    exact prod_mono (fun _ hr ↦ hr.1) subset_rfl
  rw [parametricAreaOn_eq_lintegral Complex.orthonormalBasisOneI, ← lintegral_indicator
    isClosed_closedBall.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ ≤ ∫⁻ q in _root_.polarCoord.target,
          S.indicator (fun p ↦ A p.1 * B p.2) q := by
      refine setLIntegral_mono' _root_.polarCoord.open_target.measurableSet fun ⟨r, θ⟩ hq ↦ ?_
      have hq' : r ∈ Ioi (0 : ℝ) ∧ θ ∈ Ioo (-π) π := by
        simpa only [_root_.polarCoord_target, mem_prod] using hq
      have hz : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
        simpa only [zero_add] using add_polarCoord_symm_eq_circleMap 0 (r, θ)
      rw [hz, smul_eq_mul]
      by_cases hr : r ≤ R
      · have hmem : circleMap 0 r θ ∈ closedBall (0 : ℂ) R := by
          refine mem_closedBall_zero_iff.2 ?_
          simpa [norm_circleMap_zero, abs_of_pos hq'.1] using hr
        have hqS : (r, θ) ∈ S := ⟨⟨hq'.1, hr⟩, hq'.2⟩
        rw [indicator_of_mem hmem, indicator_of_mem hqS]
        rw [← ENNReal.ofReal_mul (le_of_lt hq'.1)]
        have hj := mul_riemannianJacobian_circleMap_le (I := I) f (le_of_lt hq'.1) θ
        rw [riemannianJacobian_eq_normDet] at hj
        -- The integral formula uses the classical DecidableEq on Fin 2, whereas
        -- the pointwise inequality was elaborated with the usual Fin instance.
        -- Rewriting both Jacobians to normDet removes this instance argument.
        let : DecidableEq (Fin 2) := Classical.decEq _
        rw [riemannianJacobian_eq_normDet]
        exact (ENNReal.ofReal_le_ofReal hj).trans (h r ⟨hq'.1, hr⟩ θ hq'.2)
      · have hmem : circleMap 0 r θ ∉ closedBall (0 : ℂ) R := by
          simpa [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hq'.1] using hr
        rw [indicator_of_notMem hmem, mul_zero]
        exact zero_le
    _ = _ := by
      rw [setLIntegral_indicator hS, inter_eq_left.2 hSsub, Measure.volume_eq_prod,
        ← Measure.prod_restrict, lintegral_prod_mul hA.aemeasurable hB.aemeasurable]

end TauCeti.Manifold
