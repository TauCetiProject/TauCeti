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
radial and angular speeds. Integrating a bound for this product gives an area
estimate on sets specified by their radii, including annuli. On a disk, a separable
bound gives the product of radial and angular integrals used for normal cones.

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

/-- On the region with radii in `S`, the area is at most the polar integral of any
bound on the product of radial and angular speeds. The origin and the cut at angle `π`
have zero planar measure. -/
theorem parametricAreaOn_norm_preimage_le_polar
    (f : ℂ → M) {S : Set ℝ} (hS : MeasurableSet S) (B : ℝ × ℝ → ℝ≥0∞)
    (h : ∀ r ∈ S ∩ Ioi 0, ∀ θ ∈ Ioo (-π) π,
      ENNReal.ofReal (‖curveVelocity I (fun s ↦ f (circleMap 0 s θ)) r‖ *
        ‖curveVelocity I (fun t ↦ f (circleMap 0 r t)) θ‖) ≤ B (r, θ)) :
    parametricAreaOn I f (norm ⁻¹' S) ≤
      ∫⁻ q in (S ∩ Ioi 0) ×ˢ Ioo (-π) π, B q := by
  let T : Set (ℝ × ℝ) := (S ∩ Ioi 0) ×ˢ Ioo (-π) π
  have hT : MeasurableSet T := (hS.inter measurableSet_Ioi).prod measurableSet_Ioo
  have hTsub : T ⊆ _root_.polarCoord.target := by
    rw [_root_.polarCoord_target]
    exact prod_mono inter_subset_right subset_rfl
  rw [parametricAreaOn_eq_lintegral Complex.orthonormalBasisOneI, ← lintegral_indicator
    (continuous_norm.measurable hS), ← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ ≤ ∫⁻ q in _root_.polarCoord.target, T.indicator B q := by
      refine setLIntegral_mono' _root_.polarCoord.open_target.measurableSet fun ⟨r, θ⟩ hq ↦ ?_
      have hq' : r ∈ Ioi (0 : ℝ) ∧ θ ∈ Ioo (-π) π := by
        simpa only [_root_.polarCoord_target, mem_prod] using hq
      have hz : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
        simpa only [zero_add] using add_polarCoord_symm_eq_circleMap 0 (r, θ)
      rw [hz, smul_eq_mul]
      have hm : circleMap 0 r θ ∈ norm ⁻¹' S ↔ r ∈ S := by
        rw [mem_preimage, norm_circleMap_zero, abs_of_pos hq'.1]
      by_cases hr : r ∈ S
      · have hqT : (r, θ) ∈ T := ⟨⟨hr, hq'.1⟩, hq'.2⟩
        rw [indicator_of_mem (hm.mpr hr), indicator_of_mem hqT]
        rw [← ENNReal.ofReal_mul (le_of_lt hq'.1)]
        have hj := mul_riemannianJacobian_circleMap_le (I := I) f (le_of_lt hq'.1) θ
        rw [riemannianJacobian_eq_normDet] at hj
        -- The integral formula uses the classical DecidableEq on Fin 2, whereas
        -- the pointwise inequality was elaborated with the usual Fin instance.
        -- Rewriting both Jacobians to normDet removes this instance argument.
        let : DecidableEq (Fin 2) := Classical.decEq _
        rw [riemannianJacobian_eq_normDet]
        exact (ENNReal.ofReal_le_ofReal hj).trans (h r ⟨hr, hq'.1⟩ θ hq'.2)
      · rw [indicator_of_notMem (mt hm.mp hr), mul_zero]
        exact zero_le
    _ = _ := by rw [setLIntegral_indicator hT, inter_eq_left.2 hTsub]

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
  have hball : (norm ⁻¹' Iic R : Set ℂ) = closedBall 0 R := by
    ext z
    simp
  have hh r (hr : r ∈ Iic R ∩ Ioi 0) θ (hθ : θ ∈ Ioo (-π) π) :=
    h r (by simpa only [Set.Iic_inter_Ioi] using hr) θ hθ
  have hle := parametricAreaOn_norm_preimage_le_polar (I := I) f measurableSet_Iic
    (fun p ↦ A p.1 * B p.2) hh
  rwa [hball, Set.Iic_inter_Ioi, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hA.aemeasurable hB.aemeasurable] at hle

end TauCeti.Manifold
