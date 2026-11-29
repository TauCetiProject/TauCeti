/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Real covectors annihilating a rough Cauchy–Riemann operator

For a constant real complex structure `J` on a finite-dimensional model fibre, the
local Sobolev regularity of a range annihilator also holds with values in the real
continuous dual of the fibre. Transport to a Euclidean model gives the inner-product
form of the regularity theorem.

Once the covector has a weak derivative, weak integration by parts in the two real
directions gives the transpose equation, including the locally integrable zeroth-order
product. The equation holds almost everywhere, as follows by testing each coordinate
of a real fibre basis.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Complex Set Module
open scoped InnerProductSpace Distributions ENNReal ComplexConjugate

namespace TauCeti

/-- The local first-order estimate for an annihilator is valid in the model's real dual even when
its norm does not come from an inner product. The principal coefficient is constant and the
zeroth-order coefficient is locally in the given finite (L^p). -/
theorem memWkpLoc_one_of_forall_integral_apply_cauchyRiemann_eq_zero_const
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J : V →L[ℝ] V} {S : ℂ → V →L[ℝ] V} {p q r : ℝ≥0∞}
    (hp : 2 < p) (hJ2 : J * J = -1) (hS : MemLpLoc p Ω S) (hpq : p⁻¹ + q⁻¹ < 1)
    {η : ℂ → V →L[ℝ] ℝ} (hη : MemLpLoc q Ω η)
    (h : ∀ φ : 𝓓(Ω, V), ∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 + J (fderiv ℝ (φ : ℂ → V) z I) +
      S z (φ z)) = 0) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p) :
    MemWkpLoc r Ω 1 η := by
  let W := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let L : V ≃L[ℝ] W := toEuclidean
  let P := L.arrowCongr L
  let Q := L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let T : StrongDual ℝ W ≃L[ℝ] W := (InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv
  have hT (f : StrongDual ℝ W) (x : W) : ⟪x, T f⟫_ℝ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hP2 : P J * P J = -1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simpa [P] using congrArg L (congrArg (fun A : V →L[ℝ] V ↦ A (L.symm x)) hJ2)
  have hJ : ContDiffOn ℝ 1 (fun _ : ℂ ↦ P J) Ω := contDiffOn_const
  have hc₀ := IsSobolevCRCoefficients.of_contDiffOn hJ
    (S := fun _ : ℂ ↦ (0 : W →L[ℝ] W)) continuousOn_const p
  have hc : IsSobolevCRCoefficients p Ω (fun _ ↦ P J)
      (fderiv ℝ (fun _ : ℂ ↦ P J)) (fun z ↦ P (S z)) :=
    ⟨hc₀.hasWeakFDerivOn, hc₀.memLpLoc_coeff, hc₀.memLpLoc_deriv,
      hS.clm_comp P.toContinuousLinearMap⟩
  have hv := hc.memWkpLoc_one_of_forall_integral_inner_eq_zero hp (.of_forall fun _ ↦ hP2)
    hpq ((hη.clm_comp Q.toContinuousLinearMap).clm_comp T.toContinuousLinearMap)
    (fun φ ↦ ?_) hr hr_top hrp
  · simpa using (hv.clm_comp T.symm.toContinuousLinearMap).clm_comp Q.symm.toContinuousLinearMap
  · rw [← h (TestFunction.postcompCLM (L.symm : W →L[ℝ] V) φ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [hT, P, Q, L.symm.comp_fderiv]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem integrable_eval_test {Q : Opens ℂ} (φ : 𝓓(Q, F)) {θ : ℂ → F →L[ℝ] ℝ}
    (hθ : LocallyIntegrableOn θ Q volume) : Integrable (fun z ↦ θ z (φ z)) := by
  let B : F →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  exact hθ.integrable_clm_apply_of_hasCompactSupport
    (B.continuous.comp φ.contDiff.continuous).continuousOn
    (φ.hasCompactSupport.comp_left B.map_zero)
    ((tsupport_comp_subset B.map_zero _).trans φ.tsupport_subset)

omit [FiniteDimensional ℝ F] in
private theorem integrable_eval_fderiv {Q : Opens ℂ} (φ : 𝓓(Q, F)) {θ : ℂ → F →L[ℝ] ℝ}
    (hθ : LocallyIntegrableOn θ Q volume) (v : ℂ) :
    Integrable (fun z ↦ θ z (fderiv ℝ (φ : ℂ → F) z v)) := by
  let B : F →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have hφ : ContDiff ℝ 1 (φ : ℂ → F) := φ.contDiff.of_le (by simp)
  exact hθ.integrable_clm_apply_of_hasCompactSupport
    (B.continuous.comp ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn
    ((φ.hasCompactSupport.fderiv_apply ℝ v).comp_left B.map_zero)
    ((tsupport_comp_subset B.map_zero _).trans
      ((tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset))

/-- A weak first-order covector has the expected real transpose equation against all chart tests.
The constant leading coefficient needs no derivative and the zeroth-order product is locally
integrable. -/
theorem integral_weakCovectorTranspose {Q : Opens ℂ} (J : F →L[ℝ] F)
    {S : ℂ → F →L[ℝ] F} {θ : ℂ → F →L[ℝ] ℝ} {Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ}
    (hθ : HasWeakFDerivOn volume Q θ Dθ)
    (hSθ : LocallyIntegrableOn (fun z ↦ (θ z).comp (S z)) Q volume)
    (φ : 𝓓(Q, F)) :
    ∫ z, θ z (fderiv ℝ (φ : ℂ → F) z 1 + J (fderiv ℝ (φ : ℂ → F) z I) + S z (φ z)) =
      ∫ z, (-(Dθ z 1) - (Dθ z I).comp J + (θ z).comp (S z)) (φ z) := by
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
  have hi₁ := integrable_eval_fderiv φ hθ.locallyIntegrableOn 1
  have hi₂ := integrable_eval_fderiv ψ hθ.locallyIntegrableOn I
  have hj₁ := integrable_eval_test φ (hθ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv
  have hj₂ := integrable_eval_test ψ (hθ.hasWeakLineDerivOn I).locallyIntegrableOn_deriv
  have hS := integrable_eval_test φ hSθ
  calc
    _ = ∫ z, (B (fderiv ℝ (φ : ℂ → F) z 1) (θ z) +
        B (fderiv ℝ (ψ : ℂ → F) z I) (θ z)) + B (φ z) ((θ z).comp (S z)) := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [B, ContinuousLinearMap.apply_apply, hψd, ContinuousLinearMap.comp_apply, map_add]
    _ = - (∫ z, B (φ z) (Dθ z 1)) - (∫ z, B (ψ z) (Dθ z I)) +
        (∫ z, B (φ z) ((θ z).comp (S z))) := by
      have hsum :
          (∫ z, B (fderiv ℝ (φ : ℂ → F) z 1) (θ z) +
            B (fderiv ℝ (ψ : ℂ → F) z I) (θ z) + B (φ z) ((θ z).comp (S z))) =
          ((∫ z, B (fderiv ℝ (φ : ℂ → F) z 1) (θ z)) +
            (∫ z, B (fderiv ℝ (ψ : ℂ → F) z I) (θ z))) +
              (∫ z, B (φ z) ((θ z).comp (S z))) :=
        (integral_add (hi₁.add hi₂) hS).trans
          (congrArg (· + ∫ z, B (φ z) ((θ z).comp (S z))) (integral_add hi₁ hi₂))
      rw [hsum, h₁, h₂]
      ring
    _ = _ := by
      have hneg := integral_neg (fun z ↦ B (φ z) (Dθ z 1)) (μ := volume)
      have hsum :
          (∫ z, -B (φ z) (Dθ z 1) - B (ψ z) (Dθ z I) + B (φ z) ((θ z).comp (S z))) =
          - (∫ z, B (φ z) (Dθ z 1)) - (∫ z, B (ψ z) (Dθ z I)) +
            (∫ z, B (φ z) ((θ z).comp (S z))) :=
        (integral_add (hj₁.neg.sub hj₂) hS).trans
          (congrArg (· + ∫ z, B (φ z) ((θ z).comp (S z)))
            ((integral_sub hj₁.neg hj₂).trans (congrArg (· - ∫ z, B (ψ z) (Dθ z I)) hneg)))
      rw [← hsum]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      rfl

/-- The weak test equation implies the exact a.e. transpose equation of the covector. -/
theorem ae_weakCovectorTranspose_eq_zero {Q : Opens ℂ} (J : F →L[ℝ] F)
    {S : ℂ → F →L[ℝ] F} {θ : ℂ → F →L[ℝ] ℝ} {Dθ : ℂ → ℂ →L[ℝ] F →L[ℝ] ℝ}
    (hθ : HasWeakFDerivOn volume Q θ Dθ)
    (hSθ : LocallyIntegrableOn (fun z ↦ (θ z).comp (S z)) Q volume)
    (h : ∀ φ : 𝓓(Q, F), ∫ z, θ z
      (fderiv ℝ (φ : ℂ → F) z 1 + J (fderiv ℝ (φ : ℂ → F) z I) + S z (φ z)) = 0) :
    ∀ᵐ z ∂volume.restrict (Q : Set ℂ), -(Dθ z 1) - (Dθ z I).comp J + (θ z).comp (S z) = 0 := by
  let G (z : ℂ) : F →L[ℝ] ℝ := -(Dθ z 1) - (Dθ z I).comp J + (θ z).comp (S z)
  let T : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ F F ℝ).flip J
  have hJθ : LocallyIntegrableOn (fun z ↦ (Dθ z I).comp J) Q volume :=
    (hθ.hasWeakLineDerivOn I).locallyIntegrableOn_deriv.continuousOn_clm_apply
      Q.isOpen.isLocallyClosed (A := fun _ ↦ T) continuousOn_const
  have hG : LocallyIntegrableOn G Q volume :=
    ((hθ.hasWeakLineDerivOn 1).locallyIntegrableOn_deriv.neg.sub hJθ).add hSθ
  have hzero (φ : 𝓓(Q, F)) : ∫ z, G z (φ z) = 0 :=
    (integral_weakCovectorTranspose J hθ hSθ φ).symm.trans (h φ)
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
    change φ z * G z (b i) = G z (φ z • b i)
    rw [map_smul, smul_eq_mul]
  filter_upwards [ae_all_iff.2 hcoord] with z hGz
  change G z = 0
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [← b.sum_repr v, map_sum]
  simp [map_smul, hGz]

end TauCeti
