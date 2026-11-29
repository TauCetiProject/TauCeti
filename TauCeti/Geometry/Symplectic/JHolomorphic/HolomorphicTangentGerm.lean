/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.TangentialLinearization
public import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.CauchyRiemann.HolomorphicGauge.Kernel
import TauCeti.Analysis.Complex.CauchyRiemann.StandardFrame
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Holomorphic coordinates for the derivative of a pseudoholomorphic curve

The tangential identity makes both coordinate derivatives solve the map
linearization. In a complex frame, this puts the derivative in the kernel
of the complex-linear part, to which the smooth integrating factor applies.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Metric Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

omit [FiniteDimensional ℂ E] in
private theorem normalizedLinearization_apply_one
    {J : E → E →L[ℝ] E} {u ξ : ℂ → E} {z : ℂ}
    (hJ : ∀ v, J (u z) (J (u z) v) = -v) :
    normalizedCauchyRiemannLinearization j J u ξ z 1 =
      (2⁻¹ : ℝ) • (fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z I) +
        (-J (u z) ∘L (fderiv ℝ J (u z)).flip (fderiv ℝ u z 1)) (ξ z)) := by
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    lsmul_apply, smul_eq_mul, mul_one, map_sub, hJ, neg_apply,
    ContinuousLinearMap.comp_apply, flip_apply]
  abel_nf

private theorem contDiffOn_ring_inverse_of_isUnit {S : ℂ → E →L[ℝ] E} {U : Set ℂ}
    (hU : IsOpen U) (hS : ContDiffOn ℝ ∞ S U) (hSu : ∀ z ∈ U, IsUnit (S z)) :
    ContDiffOn ℝ ∞ (fun z ↦ Ring.inverse (S z)) U := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  intro z hz
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (S z) :=
    (hSu z hz).unit_spec ▸ contDiffAt_ringInverse ℝ (hSu z hz).unit
  exact (hinv.comp z (hS.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt

omit [FiniteDimensional ℂ E] in
private theorem derivativeColumn_frameEquation {Ω : Opens ℂ} {W : Set E} {u : ℂ → E}
    {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    (v : ℂ) (z : ℂ) (hz : z ∈ Ω) :
    let ξ (v : ℂ) (z : ℂ) := fderiv ℝ u z v
    let C (z : ℂ) := -J (u z) ∘L (fderiv ℝ J (u z)).flip (ξ 1 z)
    fderiv ℝ (ξ v) z 1 + J (u z) (fderiv ℝ (ξ v) z I) + C z (ξ v z) = 0 := by
  have h_hol : ∀ᶠ w in 𝓝 z, cauchyRiemannOperator j J u w = 0 := by
    filter_upwards [Ω.isOpen.mem_nhds hz] with w hw using hhol w hw
  have h := normalizedCauchyRiemannLinearization_fderiv_apply
    (u := u) (x := z) (a := fun _ ↦ v)
    ((hu.contDiffAt (Ω.isOpen.mem_nhds hz)).of_le (by simp))
    (differentiableAt_const v)
    ((hJ.differentiableOn (by simp) _ (huW hz)).differentiableAt (hW.mem_nhds (huW hz)))
    h_hol 1
  have hc : conjWirtingerDeriv (fun _ : ℂ ↦ v) z = 0 :=
    (differentiableAt_const (𝕜 := ℂ) v).conjWirtingerDeriv_eq_zero
  rw [hc, zero_apply, map_zero, normalizedLinearization_apply_one (hJ₂ z hz)] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

omit [FiniteDimensional ℂ E] in
private theorem frameEquation_conjWirtingerDeriv {Ω : Opens ℂ} {z : ℂ} {ξ α : ℂ → E}
    {S J C : ℂ → E →L[ℝ] E}
    (hS : ContDiffOn ℝ ∞ S Ω) (hSu : IsUnit (S z))
    (hSJ : J z ∘L S z = S z ∘L (I • ContinuousLinearMap.id ℝ E))
    (hα : ContDiffOn ℝ ∞ α Ω) (hrep : ∀ w ∈ Ω, ξ w = S w (α w))
    (hz : z ∈ Ω)
    (hξ : fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0) :
    conjWirtingerDeriv α z 1 + (2⁻¹ : ℝ) • frameCoeff J C S (fderiv ℝ S) z (α z) = 0 := by
  have hEq : ξ =ᶠ[𝓝 z] fun w ↦ S w (α w) := by
    filter_upwards [Ω.isOpen.mem_nhds hz] with w hw using hrep w hw
  have hQ := fderiv_add_apply_fderiv_add_apply_eq_apply_frameCoeff (J := J) hEq
    ((hS.differentiableOn (by simp) z hz).differentiableAt (Ω.isOpen.mem_nhds hz))
    ((hα.differentiableOn (by simp) z hz).differentiableAt (Ω.isOpen.mem_nhds hz))
    hSu hSJ (C := C)
  have hQ' : fderiv ℝ α z 1 + I • fderiv ℝ α z I +
      frameCoeff J C S (fderiv ℝ S) z (α z) = 0 := by
    apply (ContinuousLinearEquiv.unitsEquiv ℝ E hSu.unit).injective
    simpa only [ContinuousLinearEquiv.unitsEquiv_apply, IsUnit.unit_spec, map_zero]
      using hQ.symm.trans hξ
  simp only [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul, ← smul_add, hQ', smul_zero]

/-- Inverting a local complex frame and then applying an integrating factor gives a
holomorphic coordinate expression for the first derivative of a pseudoholomorphic curve.
The statement includes critical points, where the derivative can vanish. -/
theorem exists_holomorphicCoordinates_fderiv_of_cauchyRiemann
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    {S : ℂ → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    (hS : ContDiffOn ℝ ∞ S Ω) (hSu : ∀ z ∈ Ω, IsUnit (S z))
    (hSJ : ∀ z ∈ Ω, J (u z) ∘L S z = S z ∘L (I • ContinuousLinearMap.id ℝ E))
    {a : ℂ} (ha : a ∈ Ω) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ ψ : ℂ → E →L[ℂ] E,
      ContDiffOn ℝ ∞ ψ (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (ψ z)) ∧
      DifferentiableOn ℂ (fun z ↦ ψ z (Ring.inverse (S z) (fderiv ℝ u z 1))) (ball a r) := by
  let ξ (v : ℂ) (z : ℂ) := fderiv ℝ u z v
  let η (z : ℂ) := Ring.inverse (S z) (ξ 1 z)
  let C (z : ℂ) := -J (u z) ∘L (fderiv ℝ J (u z)).flip (ξ 1 z)
  let Z := frameCoeff (J ∘ u) C S (fderiv ℝ S)
  have hdu := hu.fderiv_of_isOpen Ω.isOpen (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hξ (v : ℂ) : ContDiffOn ℝ ∞ (ξ v) Ω := hdu.clm_apply contDiffOn_const
  have hSinv := contDiffOn_ring_inverse_of_isUnit Ω.isOpen hS hSu
  have hη : ContDiffOn ℝ ∞ η Ω := hSinv.clm_apply (hξ 1)
  have hηI : ContDiffOn ℝ ∞ (I • η) Ω := contDiffOn_const.smul hη
  have hj' : ContDiffOn ℝ ∞ (J ∘ u) Ω := hJ.comp hu huW
  have hdJ := (hJ.fderiv_of_isOpen hW (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).comp hu huW
  have hC : ContDiffOn ℝ ∞ C Ω := by
    have hFlip : ContDiffOn ℝ ∞ (fun z ↦ (fderiv ℝ J (u z)).flip) Ω :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.contDiff.comp_contDiffOn hdJ
    exact hj'.neg.clm_comp (hFlip.clm_apply (hξ 1))
  have hdS := hS.fderiv_of_isOpen Ω.isOpen (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hZ : ContDiffOn ℝ ∞ Z Ω := by
    have h := hSinv.clm_comp (((hdS.clm_apply (contDiffOn_const (c := (1 : ℂ)))).add
      (hj'.clm_comp (hdS.clm_apply (contDiffOn_const (c := I))))).add (hC.clm_comp hS))
    refine h.congr fun z _ ↦ ?_
    change frameCoeff (J ∘ u) C S (fderiv ℝ S) z = _
    rw [frameCoeff_def]
  have hframe (z : ℂ) (hz : z ∈ Ω) (v : E) : S z (Ring.inverse (S z) v) = v := by
    simpa only [mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] using
      congrArg (fun f : E →L[ℝ] E ↦ f v) (Ring.mul_inverse_cancel _ (hSu z hz))
  have hrep (z : ℂ) (hz : z ∈ Ω) : ξ 1 z = S z (η z) :=
    (hframe z hz _).symm
  have hrepI (z : ℂ) (hz : z ∈ Ω) : ξ I z = S z ((I • η) z) := by
    have hfirst := fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero (hhol z hz) 1
    have hcomm := congrArg (fun f : E →L[ℝ] E ↦ f (η z)) (hSJ z hz)
    simpa only [ξ, lsmul_apply, smul_eq_mul, mul_one, hrep z hz] using
      hfirst.trans (by simpa only [ContinuousLinearMap.comp_apply, Pi.smul_apply,
        smul_apply, id_apply, ← hrep z hz] using hcomm)
  have hbar (z : ℂ) (hz : z ∈ Ω) (v : ℂ) {α : ℂ → E}
      (hα : ContDiffOn ℝ ∞ α Ω) (hrep' : ∀ w ∈ Ω, ξ v w = S w (α w)) :
      conjWirtingerDeriv α z 1 + (2⁻¹ : ℝ) • Z z (α z) = 0 :=
    frameEquation_conjWirtingerDeriv hS (hSu z hz) (hSJ z hz) hα hrep' hz
      (derivativeColumn_frameEquation hu hW huW hJ hJ₂ hhol v z hz)
  let P : (E →L[ℝ] E) →L[ℝ] E →L[ℂ] E :=
    { toLinearMap :=
        { toFun := ContinuousLinearMap.complexLinearPart
          map_add' := ContinuousLinearMap.complexLinearPart_add
          map_smul' := ContinuousLinearMap.complexLinearPart_smul }
      cont := continuous_complexLinearPart }
  have hB := P.contDiff.comp_contDiffOn (hZ.const_smul (2⁻¹ : ℝ))
  refine exists_holomorphicCoordinates_of_conjWirtingerDeriv_add_eq_zero hB
    (hη.differentiableOn (by simp)) (fun z hz ↦ ?_) ha
  exact conjWirtingerDeriv_add_complexLinearPart_eq_zero
    (C := fun w ↦ (2⁻¹ : ℝ) • Z w)
    (by simpa only [smul_apply] using hbar z hz 1 hη hrep)
    (by simpa only [smul_apply, Pi.smul_apply] using hbar z hz I hηI hrepI)

/-- The first derivative of a smooth pseudoholomorphic curve has a holomorphic
coordinate expression in a smooth local complex frame. -/
theorem exists_smoothFrame_holomorphic_fderiv_of_cauchyRiemann
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ (T : ℂ → E →L[ℝ] E) (σ : ℂ → E),
      ContDiffOn ℝ ∞ T (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (T z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L T z = T z ∘L (I • ContinuousLinearMap.id ℝ E)) ∧
      DifferentiableOn ℂ σ (ball a r) ∧
      EqOn (fun z ↦ fderiv ℝ u z 1) (fun z ↦ T z (σ z)) (ball a r) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let J₀ := J ∘ u
  have hJ₀ : ContDiffOn ℝ ∞ J₀ Ω := hJ.comp hu huW
  have hs (z : ℂ) (hz : z ∈ Ω) : J₀ z ∘L J₀ z = -ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (hJ₂ z hz)
  obtain ⟨S₀, hS₀⟩ := (J₀ a).exists_continuousLinearEquiv_comp_eq_comp_I_smul (hs a ha)
  let S := standardFrame J₀ a S₀
  obtain ⟨R, hR, hRΩ, hSu⟩ := exists_ball_isUnit_standardFrame (Φ₁ := S₀)
    Ω.isOpen ha hJ₀.continuousOn (hs a ha)
  let U : Opens ℂ := ⟨ball a R, isOpen_ball⟩
  have hS : ContDiffOn ℝ ∞ S U := contDiffOn_standardFrame (hJ₀.mono hRΩ)
  have hSJ z (hz : z ∈ U) :
      J (u z) ∘L S z = S z ∘L (I • ContinuousLinearMap.id ℝ E) :=
    comp_standardFrame (hs z (hRΩ hz)) (hs a ha) hS₀
  obtain ⟨r, hr, hrU, ψ, hψ, hψu, hσ⟩ :=
    exists_holomorphicCoordinates_fderiv_of_cauchyRiemann (Ω := U)
      (hu.mono hRΩ) hW (huW.mono hRΩ subset_rfl) hJ (fun z hz ↦ hJ₂ z (hRΩ hz))
      (fun z hz ↦ hhol z (hRΩ hz)) hS hSu hSJ (mem_ball_self hR)
  let σ (z : ℂ) := ψ z (Ring.inverse (S z) (fderiv ℝ u z 1))
  let P (z : ℂ) := (Ring.inverse (ψ z)).restrictScalars ℝ
  let T (z : ℂ) := S z ∘L P z
  have hP : ContDiffOn ℝ ∞ P (ball a r) := by
    have h_inv : ContDiffOn ℝ ∞ (fun z ↦ Ring.inverse (ψ z)) (ball a r) := by
      intro z hz
      have h := (hψu z hz).unit_spec ▸ contDiffAt_ringInverse ℝ (n := ∞) (hψu z hz).unit
      exact (h.comp z (hψ.contDiffAt (isOpen_ball.mem_nhds hz))).contDiffWithinAt
    exact ((restrictScalarsL ℂ E E ℝ ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn h_inv
  refine ⟨r, hr, hrU.trans hRΩ, T, σ, (hS.mono hrU).clm_comp hP, ?_, ?_, hσ, ?_⟩
  · intro z hz
    exact (hSu z (hrU hz)).mul
      (ContinuousLinearMap.isUnit_restrictScalars (hψu z hz).ringInverse)
  · intro z hz
    have h := hSJ z (hrU hz)
    ext v
    have hv := congrArg (fun f : E →L[ℝ] E ↦ f (P z v)) h
    simpa only [T, ContinuousLinearMap.comp_apply, smul_apply, id_apply, P,
      coe_restrictScalars', map_smul] using hv
  · intro z hz
    have hrψ := congrArg (fun f : E →L[ℂ] E ↦ f (Ring.inverse (S z) (fderiv ℝ u z 1)))
      (Ring.inverse_mul_cancel _ (hψu z hz))
    have hrS := congrArg (fun f : E →L[ℝ] E ↦ f (fderiv ℝ u z 1))
      (Ring.mul_inverse_cancel _ (hSu z (hrU hz)))
    simp only [mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hrψ hrS
    simp only [T, ContinuousLinearMap.comp_apply, P, σ, coe_restrictScalars', hrψ]
    exact hrS.symm

/-- At a critical point where the derivative germ is nonzero, its holomorphic coordinate
expression has a positive-order power factorization with nonvanishing residual vector.
Transporting the residual vector back through the frame gives the leading direction. -/
theorem exists_positiveOrder_holomorphicFactor_fderiv_of_cauchyRiemann
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (hcrit : fderiv ℝ u a = 0)
    (h_nonzero : ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 = 0) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ (T : ℂ → E →L[ℝ] E) (σ : ℂ → E),
      ContDiffOn ℝ ∞ T (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (T z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L T z = T z ∘L (I • ContinuousLinearMap.id ℝ E)) ∧
      DifferentiableOn ℂ σ (ball a r) ∧
      EqOn (fun z ↦ fderiv ℝ u z 1) (fun z ↦ T z (σ z)) (ball a r) ∧
      0 < analyticOrderNatAt σ a ∧ ∃ G : ℂ → E, AnalyticAt ℂ G a ∧ G a ≠ 0 ∧
        σ =ᶠ[𝓝 a] fun z ↦ (z - a) ^ analyticOrderNatAt σ a • G z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨r, hr, hsub, T, σ, hT, hTu, hTJ, hσ, he⟩ :=
    exists_smoothFrame_holomorphic_fderiv_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha
  have hana := hσ.analyticAt (ball_mem_nhds a hr)
  have htop : analyticOrderAt σ a ≠ ⊤ := by
    intro h
    apply h_nonzero
    filter_upwards [analyticOrderAt_eq_top.mp h, ball_mem_nhds a hr] with z hz hzB
    have hd : fderiv ℝ u z 1 = T z (σ z) := he hzB
    rw [hd, hz, map_zero]
  obtain ⟨G, hG, hG₀, hfact⟩ := hana.analyticOrderAt_ne_top.mp htop
  refine ⟨r, hr, hsub, T, σ, hT, hTu, hTJ, hσ, he, ?_, G, hG, hG₀, hfact⟩
  by_contra! hzero
  have hn : analyticOrderNatAt σ a = 0 := Nat.eq_zero_of_le_zero hzero
  have hcenter : σ a = G a := by
    simpa only [hn, pow_zero, one_smul] using hfact.eq_of_nhds
  have hA : fderiv ℝ u a 1 = T a (σ a) := he (mem_ball_self hr)
  rw [hcrit, zero_apply, hcenter] at hA
  apply hG₀
  apply (ContinuousLinearEquiv.unitsEquiv ℝ E (hTu a (mem_ball_self hr)).unit).injective
  simpa only [ContinuousLinearEquiv.unitsEquiv_apply, IsUnit.unit_spec, map_zero] using hA.symm

/-- The derivative of a nonconstant smooth pseudoholomorphic curve on a connected open set
has a positive-order holomorphic factor at every critical point. -/
theorem exists_positiveOrder_holomorphicFactor_fderiv_of_nonconstant_cauchyRiemann
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (hcrit : fderiv ℝ u a = 0)
    (hΩc : IsPreconnected (Ω : Set ℂ))
    (hne : ∃ z ∈ Ω, ∃ w ∈ Ω, u z ≠ u w) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ (T : ℂ → E →L[ℝ] E) (σ : ℂ → E),
      ContDiffOn ℝ ∞ T (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (T z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L T z = T z ∘L (I • ContinuousLinearMap.id ℝ E)) ∧
      DifferentiableOn ℂ σ (ball a r) ∧
      EqOn (fun z ↦ fderiv ℝ u z 1) (fun z ↦ T z (σ z)) (ball a r) ∧
      0 < analyticOrderNatAt σ a ∧ ∃ G : ℂ → E, AnalyticAt ℂ G a ∧ G a ≠ 0 ∧
        σ =ᶠ[𝓝 a] fun z ↦ (z - a) ^ analyticOrderNatAt σ a • G z := by
  refine exists_positiveOrder_holomorphicFactor_fderiv_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha
    hcrit ?_
  intro hzero
  have hCR (z : ℂ) (hz : z ∈ Ω) : fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    simpa only [lsmul_apply, smul_eq_mul, mul_one] using
      fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero (hhol z hz) (1 : ℂ)
  have hdf : ∀ᶠ z in 𝓝 a, fderiv ℝ u z = 0 := by
    filter_upwards [Ω.isOpen.mem_nhds ha, hzero] with z hz h
    exact (ContinuousLinearMap.eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (K := ℂ) (hCR z hz)).2 h
  have hA : ContDiffOn ℝ 1 (fun z ↦ J (u z)) Ω := (hJ.of_le (by simp)).comp
    (hu.of_le (by simp)) huW
  have hAA (z : ℂ) (hz : z ∈ Ω) : J (u z) ∘L J (u z) = -ContinuousLinearMap.id ℝ E := by
    ext v
    exact hJ₂ z hz v
  have hconst := eqOn_const_of_cauchyRiemann_of_eventually_fderiv_eq_zero Ω.isOpen hΩc hA hAA
    (hu.of_le (by simp)) hCR ha hdf
  obtain ⟨z, hz, w, hw, hzw⟩ := hne
  exact hzw ((hconst hz).trans (hconst hw).symm)

end TauCeti
