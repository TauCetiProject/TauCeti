/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Inner
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Real covectors annihilating a rough Cauchy–Riemann operator

The first-order Sobolev regularity of a local annihilator holds for covectors on any
finite-dimensional real normed fibre. The covector result uses the inner-product regularity
theorem in a Euclidean model. This file also proves the integration-by-parts identity for a
weakly differentiable covector and the almost-everywhere transpose equation for an annihilator
when the principal coefficient is constant.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4 and Section 3.1.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Complex Set Module
open ContinuousLinearMap (complexAntilinearPartL)
open scoped InnerProductSpace Distributions ENNReal ComplexConjugate

namespace TauCeti

/-- A local `L^q` annihilator of a constant real complex structure with zeroth-order coefficient
in local `L^p` belongs to `W^{1,r}_loc` for finite `1 < r ≤ p`, provided `p > 2` and
`1/p + 1/q < 1`. -/
theorem memWkpLoc_one_of_forall_integral_apply_cauchyRiemann_eq_zero_const
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J : V →L[ℝ] V} {S : ℂ → V →L[ℝ] V} {p q r : ℝ≥0∞}
    (hp : 2 < p) (hJ2 : J * J = -1) (hS : MemLpLoc p Ω S) (hpq : p⁻¹ + q⁻¹ < 1)
    {η : ℂ → V →L[ℝ] ℝ} (hη : MemLpLoc q Ω η)
    (h : ∀ φ : 𝓓(Ω, V), ∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 + J (fderiv ℝ (φ : ℂ → V) z I) +
      S z (φ z)) = 0) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p) :
    MemWkpLoc r Ω 1 η := by
  have hJ : HasWeakFDerivOn volume Ω (fun _ ↦ J) 0 :=
    hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const J
  exact memWkpLoc_one_of_forall_integral_apply_cauchyRiemann_eq_zero hJ (memLpLoc_const J)
    memLpLoc_zero hS hp (.of_forall fun _ ↦ hJ2) hpq hη h hr hr_top hrp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The real transpose of a planar Cauchy–Riemann operator with constant principal coefficient,
written in terms of the covector and its weak derivative. -/
def cauchyRiemannTranspose (J : F →L[ℝ] F) (S : ℂ → F →L[ℝ] F)
    (θ : ℂ → F →L[ℝ] ℝ) (Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ) (z : ℂ) : F →L[ℝ] ℝ :=
  -(Dθ z 1) - (Dθ z I).comp J + (θ z).comp (S z)

omit [FiniteDimensional ℝ F] in
/-- The transpose uses the two coordinate derivatives and the composition with the zeroth-order
coefficient. -/
theorem cauchyRiemannTranspose_apply (J : F →L[ℝ] F) (S : ℂ → F →L[ℝ] F)
    (θ : ℂ → F →L[ℝ] ℝ) (Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ) (z : ℂ) :
    cauchyRiemannTranspose J S θ Dθ z = -(Dθ z 1) - (Dθ z I).comp J + (θ z).comp (S z) := by
  unfold cauchyRiemannTranspose
  rfl

/-- Weak integration by parts pairs the covector against a Cauchy–Riemann derivative by pairing
its real transpose against the test. The principal coefficient is constant. -/
theorem integral_apply_cauchyRiemann_eq_integral_cauchyRiemannTranspose_apply
    {Q : Opens ℂ} (J : F →L[ℝ] F)
    {S : ℂ → F →L[ℝ] F} {θ : ℂ → F →L[ℝ] ℝ} {Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ}
    (hθ : HasWeakFDerivOn volume Q θ Dθ)
    (hSθ : LocallyIntegrableOn (fun z ↦ (θ z).comp (S z)) Q volume)
    (φ : 𝓓(Q, F)) :
    ∫ z, θ z (fderiv ℝ (φ : ℂ → F) z 1 + J (fderiv ℝ (φ : ℂ → F) z I) + S z (φ z)) =
      ∫ z, cauchyRiemannTranspose J S θ Dθ z (φ z) := by
  let ψ : 𝓓(Q, F) := TestFunction.postcompCLM J φ
  let B : F →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hφ₁ : ContDiff ℝ 1 (φ : ℂ → F) := φ.contDiff.of_le (by simp)
  have hψ₁ : ContDiff ℝ 1 (ψ : ℂ → F) := ψ.contDiff.of_le (by simp)
  have hψd (z : ℂ) :
      fderiv ℝ (ψ : ℂ → F) z = J.comp (fderiv ℝ (φ : ℂ → F) z) := by
    exact (J.hasFDerivAt.comp z (φ.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
  have h₁ := (hθ.hasWeakLineDerivOn 1).integral_bilin_fderiv_eq_neg B hφ₁ φ.hasCompactSupport
    φ.tsupport_subset
  have h₂ := (hθ.hasWeakLineDerivOn I).integral_bilin_fderiv_eq_neg B hψ₁ ψ.hasCompactSupport
    ψ.tsupport_subset
  simp only [B, ContinuousLinearMap.apply_apply] at h₁ h₂
  have hi₁ := hθ.locallyIntegrableOn.integrable_apply_fderiv_testFunction φ 1
  have hi₂ := hθ.locallyIntegrableOn.integrable_apply_fderiv_testFunction ψ I
  have hj₁ := (hθ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv.integrable_apply_testFunction φ
  have hj₂ := (hθ.hasWeakLineDerivOn I).locallyIntegrableOn_deriv.integrable_apply_testFunction ψ
  have hS := hSθ.integrable_apply_testFunction φ
  calc
    _ = ∫ z, (θ z (fderiv ℝ (φ : ℂ → F) z 1) +
        θ z (fderiv ℝ (ψ : ℂ → F) z I)) + ((θ z).comp (S z)) (φ z) := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [hψd, ContinuousLinearMap.comp_apply, map_add]
    _ = - (∫ z, Dθ z 1 (φ z)) - (∫ z, Dθ z I (ψ z)) +
        (∫ z, ((θ z).comp (S z)) (φ z)) := by
      have hadd := integral_add (hi₁.add hi₂) hS
      simp only [Pi.add_apply] at hadd
      rw [hadd, integral_add hi₁ hi₂, h₁, h₂]
      ring
    _ = _ := by
      symm
      calc
        _ = ∫ z, -Dθ z 1 (φ z) - Dθ z I (ψ z) + ((θ z).comp (S z)) (φ z) := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp [cauchyRiemannTranspose, ψ, ContinuousLinearMap.comp_apply]
        _ = _ := by
          have hadd := integral_add (hj₁.neg.sub hj₂) hS
          have hsub := integral_sub hj₁.neg hj₂
          simp only [Pi.neg_apply, Pi.sub_apply] at hadd hsub
          rw [hadd, hsub, integral_neg]

/-- The weak test equation implies the exact a.e. transpose equation of the covector. -/
theorem ae_cauchyRiemannTranspose_eq_zero_of_forall_integral_apply_cauchyRiemann_eq_zero
    {Q : Opens ℂ} (J : F →L[ℝ] F)
    {S : ℂ → F →L[ℝ] F} {θ : ℂ → F →L[ℝ] ℝ} {Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ}
    (hθ : HasWeakFDerivOn volume Q θ Dθ)
    (hSθ : LocallyIntegrableOn (fun z ↦ (θ z).comp (S z)) Q volume)
    (h : ∀ φ : 𝓓(Q, F), ∫ z, θ z
      (fderiv ℝ (φ : ℂ → F) z 1 + J (fderiv ℝ (φ : ℂ → F) z I) + S z (φ z)) = 0) :
    ∀ᵐ z ∂volume.restrict (Q : Set ℂ), cauchyRiemannTranspose J S θ Dθ z = 0 := by
  let G := cauchyRiemannTranspose J S θ Dθ
  let T : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ F F ℝ).flip J
  have hJθ : LocallyIntegrableOn (fun z ↦ (Dθ z I).comp J) Q volume :=
    (hθ.hasWeakLineDerivOn I).locallyIntegrableOn_deriv.continuousOn_clm_apply
      Q.isOpen.isLocallyClosed (A := fun _ ↦ T) continuousOn_const
  have hG : LocallyIntegrableOn G Q volume :=
    ((hθ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv.neg.sub hJθ).add hSθ
  have hzero (φ : 𝓓(Q, F)) : ∫ z, G z (φ z) = 0 :=
    (integral_apply_cauchyRiemann_eq_integral_cauchyRiemannTranspose_apply J hθ hSθ φ).symm.trans
      (h φ)
  let b := Module.finBasis ℝ F
  have hcoord (i : Fin (Module.finrank ℝ F)) :
      ∀ᵐ z ∂volume.restrict (Q : Set ℂ), G z (b i) = 0 := by
    let ev : (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
    have hgi : LocallyIntegrableOn (fun z ↦ G z (b i)) Q volume :=
      hG.continuousOn_clm_apply Q.isOpen.isLocallyClosed (A := fun _ ↦ ev) continuousOn_const
    apply (ae_restrict_iff' Q.isOpen.measurableSet).2
    refine Q.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hgi fun φ hφ hφc hφQ ↦ ?_
    let ξ : 𝓓(Q, F) := ⟨fun z ↦ φ z • b i, hφ.smul contDiff_const, hφc.smul_right,
      (tsupport_smul_subset_left φ fun _ ↦ b i).trans hφQ⟩
    refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (hzero ξ)
    simp [ξ, map_smul, smul_eq_mul]
  filter_upwards [ae_all_iff.2 hcoord] with z hGz
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [← b.sum_repr v, map_sum]
  simp [map_smul, show ∀ i, cauchyRiemannTranspose J S θ Dθ z (b i) = 0 from hGz]

section ComplexFibre

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

omit [FiniteDimensional ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- Twice the evaluation of a form-valued zeroth-order coefficient at `1`, normalizing twice the
complex antilinear derivative to a real planar Cauchy–Riemann operator. -/
def evalTwiceAtOneL : (F →L[ℝ] ℂ →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
  (2 : ℝ) • (ContinuousLinearMap.compL ℝ F (ℂ →L[ℝ] F) F
    (ContinuousLinearMap.apply ℝ F (1 : ℂ)))

omit [FiniteDimensional ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- The normalized endomorphism is twice the form-valued coefficient followed by evaluation at
`1`. -/
@[simp]
theorem evalTwiceAtOneL_apply (Z : F →L[ℝ] ℂ →L[ℝ] F) :
    evalTwiceAtOneL Z = (2 : ℝ) • (ContinuousLinearMap.apply ℝ F (1 : ℂ)).comp Z := by
  simp only [evalTwiceAtOneL, smul_apply, ContinuousLinearMap.compL_apply]

/-- A covector annihilator of a complex antilinear derivative plus a form-valued perturbation
satisfies the planar first-order Sobolev regularity theorem. -/
theorem memWkpLoc_one_of_forall_integral_apply_complexAntilinearPartL_eq_zero
    {p q r : ℝ≥0∞} (hp : 2 < p) (hpq : p⁻¹ + q⁻¹ < 1) {Q : Opens ℂ}
    {θ : ℂ → F →L[ℝ] ℝ} (hθ : MemLpLoc q Q θ) {Z : ℂ → F →L[ℝ] ℂ →L[ℝ] F}
    (hZ : MemLpLoc p Q Z)
    (hweak : ∀ φ : 𝓓(Q, F), ∫ z,
      θ z ((complexAntilinearPartL (fderiv ℝ (φ : ℂ → F) z) + Z z (φ z)) 1) = 0)
    (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p) : MemWkpLoc r Q 1 θ := by
  let J : F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hJ : J * J = -1 := by
    ext1 v
    simp [J, smul_smul, Complex.I_mul_I]
  refine memWkpLoc_one_of_forall_integral_apply_cauchyRiemann_eq_zero_const hp hJ
    (hZ.clm_comp evalTwiceAtOneL) hpq hθ (fun φ ↦ ?_) hr hr_top hrp
  simpa only [evalTwiceAtOneL_apply] using
    integral_apply_cauchyRiemann_eq_zero_of_integral_eq_zero (hweak φ)

end ComplexFibre

end TauCeti
