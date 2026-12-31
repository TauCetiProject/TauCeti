/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.TangentialLinearization
public import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.CauchyRiemann.HolomorphicGauge.Kernel
import TauCeti.Analysis.Complex.CauchyRiemann.StandardFrame
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Holomorphic coordinates for the derivative of a pseudoholomorphic curve

The tangential identity makes both coordinate derivatives solve the map
linearization. In a complex frame, this puts the derivative in the kernel
of the complex-linear part, to which the smooth integrating factor applies.

Factoring the resulting holomorphic coordinate expression at its zero gives the leading factor
of the derivative: near every point `a` at which the derivative germ of a smooth pseudoholomorphic
curve `u` is nonzero, the derivative is `du_z = F z ∘ (z - a) ^ k`, with `F` a smooth family of
injective real-linear maps `ℂ → E`, each complex linear for `J (u z)`
(`TauCeti.exists_fderiv_eq_comp_lsmul_sub_pow_of_cauchyRiemann`). By unique continuation, the
derivative germ of a nonconstant smooth pseudoholomorphic curve on a connected open set is
nonzero at every point
(`TauCeti.not_eventually_fderiv_apply_one_eq_zero_of_nonconstant_cauchyRiemann`), so the
factorization exists near every point of such a curve
(`TauCeti.exists_fderiv_eq_comp_lsmul_sub_pow_of_nonconstant_cauchyRiemann`). The exponent `k` is
the order of `a` as a critical point, zero at regular points, and the range of `F z` is the
tangent line of the curve at `z`, defined also at critical points. Both are determined by `du`
and independent of the holomorphic coordinate, by the uniqueness statements of
`TauCeti.Analysis.Normed.Operator.LeadingFactor` and `TauCeti.Analysis.Complex.LeadingFactor`.

The holomorphic coordinates live in a complex normed space. The leading factor and the unique
continuation statement hold for a curve in any finite-dimensional real normed space `V`, such as
the model space of an almost complex manifold: a real-linear isomorphism `ℂⁿ → V` carries the
equation to one on `ℂⁿ`, and the factor back.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3.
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

omit [FiniteDimensional ℂ E] in
/-- The Cauchy--Riemann equation `∂ₜu = J(u) ∂ₛu` of a pseudoholomorphic curve. -/
private theorem fderiv_apply_I_eq_of_cauchyRiemannOperator_eq_zero {J : E → E →L[ℝ] E}
    {u : ℂ → E} {z : ℂ} (h : cauchyRiemannOperator j J u z = 0) :
    fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
  simpa only [lsmul_apply, smul_eq_mul, mul_one] using
    fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero h (1 : ℂ)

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
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hSinv := hS.inverse hSu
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
    simp only [Z, frameCoeff_def]
  have hrep (z : ℂ) (hz : z ∈ Ω) : ξ 1 z = S z (η z) :=
    (apply_ringInverse_apply (hSu z hz) _).symm
  have hrepI (z : ℂ) (hz : z ∈ Ω) : ξ I z = S z ((I • η) z) := by
    have hfirst := fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero (hhol z hz) 1
    have hcomm := congrArg (fun f : E →L[ℝ] E ↦ f (η z)) (hSJ z hz)
    simpa only [ξ, lsmul_apply, smul_eq_mul, mul_one, hrep z hz] using
      hfirst.trans (by simpa only [ContinuousLinearMap.comp_apply, Pi.smul_apply,
        smul_apply, id_apply, ← hrep z hz] using hcomm)
  have hbar (z : ℂ) (hz : z ∈ Ω) (v : ℂ) {α : ℂ → E}
      (hα : ContDiffOn ℝ ∞ α Ω) (hrep' : ∀ w ∈ Ω, ξ v w = S w (α w)) :
      conjWirtingerDeriv α z 1 + (2⁻¹ : ℝ) • Z z (α z) = 0 :=
    frameEquation_conjWirtingerDeriv
      (Filter.mem_of_superset (Ω.isOpen.mem_nhds hz) fun w hw ↦ hrep' w hw)
      ((hS.differentiableOn (by simp) z hz).differentiableAt (Ω.isOpen.mem_nhds hz))
      ((hα.differentiableOn (by simp) z hz).differentiableAt (Ω.isOpen.mem_nhds hz))
      (hSu z hz) (hSJ z hz)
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
  obtain ⟨R, hR, hRΩ, hSu⟩ := (hJ₀.continuousOn.continuousAt
    (Ω.isOpen.mem_nhds ha)).exists_ball_isUnit_standardFrame (Φ₁ := S₀) (hs a ha)
      (Ω.isOpen.mem_nhds ha)
  let U : Opens ℂ := ⟨ball a R, isOpen_ball⟩
  have hS : ContDiffOn ℝ ∞ S U := (hJ₀.mono hRΩ).standardFrame
  have hSJ z (hz : z ∈ U) :
      J (u z) ∘L S z = S z ∘L (I • ContinuousLinearMap.id ℝ E) :=
    comp_standardFrame (hs z (hRΩ hz)) hS₀
  obtain ⟨r, hr, hrU, ψ, hψ, hψu, hσ⟩ :=
    exists_holomorphicCoordinates_fderiv_of_cauchyRiemann (Ω := U)
      (hu.mono hRΩ) hW (huW.mono hRΩ subset_rfl) hJ (fun z hz ↦ hJ₂ z (hRΩ hz))
      (fun z hz ↦ hhol z (hRΩ hz)) hS hSu hSJ (mem_ball_self hR)
  let σ (z : ℂ) := ψ z (Ring.inverse (S z) (fderiv ℝ u z 1))
  let P (z : ℂ) := (Ring.inverse (ψ z)).restrictScalars ℝ
  let T (z : ℂ) := S z ∘L P z
  have hP : ContDiffOn ℝ ∞ P (ball a r) := by
    exact ((restrictScalarsL ℂ E E ℝ ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
      (hψ.inverse hψu)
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
    have hrψ := ringInverse_apply_apply (hψu z hz) (Ring.inverse (S z) (fderiv ℝ u z 1))
    have hrS := apply_ringInverse_apply (hSu z (hrU hz)) (fderiv ℝ u z 1)
    simp only [T, ContinuousLinearMap.comp_apply, P, σ, coe_restrictScalars', hrψ]
    exact hrS.symm

/-- Where the derivative germ is nonzero, the holomorphic coordinate expression of the derivative
in a smooth local complex frame has a power factorization with nonvanishing residual vector. -/
private theorem exists_smoothFrame_holomorphicFactor_fderiv_of_cauchyRiemann
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (h_nonzero : ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 = 0) :
    ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ (T : ℂ → E →L[ℝ] E) (σ : ℂ → E),
      ContDiffOn ℝ ∞ T (ball a r) ∧ (∀ z ∈ ball a r, IsUnit (T z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L T z = T z ∘L (I • ContinuousLinearMap.id ℝ E)) ∧
      DifferentiableOn ℂ σ (ball a r) ∧
      EqOn (fun z ↦ fderiv ℝ u z 1) (fun z ↦ T z (σ z)) (ball a r) ∧
      ∃ G : ℂ → E, AnalyticAt ℂ G a ∧ G a ≠ 0 ∧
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
  exact ⟨r, hr, hsub, T, σ, hT, hTu, hTJ, hσ, he, hana.analyticOrderAt_ne_top.mp htop⟩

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
  obtain ⟨r, hr, hsub, T, σ, hT, hTu, hTJ, hσ, he, G, hG, hG₀, hfact⟩ :=
    exists_smoothFrame_holomorphicFactor_fderiv_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha
      h_nonzero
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

/-- On a connected open set, the derivative germ of a nonconstant `C^1` pseudoholomorphic curve
in a finite-dimensional real normed space does not vanish at any point, by unique continuation. -/
theorem not_eventually_fderiv_apply_one_eq_zero_of_nonconstant_cauchyRiemann
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {W : Set V} {u : ℂ → V} {J : V → V →L[ℝ] V}
    (hu : ContDiffOn ℝ 1 u Ω) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ 1 J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (hΩc : IsPreconnected (Ω : Set ℂ))
    (hne : ∃ z ∈ Ω, ∃ w ∈ Ω, u z ≠ u w) :
    ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 = 0 := by
  intro hzero
  have hCR (z : ℂ) (hz : z ∈ Ω) : fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    simpa only [lsmul_apply, smul_eq_mul, mul_one] using
      fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero (hhol z hz) (1 : ℂ)
  have hdf : ∀ᶠ z in 𝓝 a, fderiv ℝ u z = 0 := by
    filter_upwards [Ω.isOpen.mem_nhds ha, hzero] with z hz h
    exact (ContinuousLinearMap.eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (K := ℂ) (hCR z hz)).2 h
  have hA : ContDiffOn ℝ 1 (fun z ↦ J (u z)) Ω := hJ.comp hu huW
  have hAA (z : ℂ) (hz : z ∈ Ω) : J (u z) ∘L J (u z) = -ContinuousLinearMap.id ℝ V := by
    ext v
    exact hJ₂ z hz v
  have hconst := eqOn_const_of_cauchyRiemann_of_eventually_fderiv_eq_zero Ω.isOpen hΩc hA hAA
    hu hCR ha hdf
  obtain ⟨z, hz, w, hw, hzw⟩ := hne
  exact hzw ((hconst hz).trans (hconst hw).symm)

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
        σ =ᶠ[𝓝 a] fun z ↦ (z - a) ^ analyticOrderNatAt σ a • G z :=
  exists_positiveOrder_holomorphicFactor_fderiv_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha hcrit
    (not_eventually_fderiv_apply_one_eq_zero_of_nonconstant_cauchyRiemann (hu.of_le (by simp))
      huW (hJ.of_le (by simp)) hJ₂ hhol ha hΩc hne)

/-- The leading factor of the derivative of a pseudoholomorphic curve in a complex normed space,
from the holomorphic factorization in a smooth complex frame. -/
private theorem exists_fderiv_eq_comp_lsmul_sub_pow_of_cauchyRiemann_complex
    {Ω : Opens ℂ} {W : Set E} {u : ℂ → E} {J : E → E →L[ℝ] E}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (h_nonzero : ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 = 0) :
    ∃ k : ℕ, ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ F : ℂ → ℂ →L[ℝ] E,
      ContDiffOn ℝ ∞ F (ball a r) ∧ (∀ z ∈ ball a r, Injective (F z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L F z = F z ∘L j) ∧
      ∀ z ∈ ball a r, fderiv ℝ u z = F z ∘L lsmul ℝ ℂ ((z - a) ^ k) := by
  obtain ⟨r, hr, hsub, T, σ, hT, hTu, hTJ, -, he, G, hG, hG₀, hfact⟩ :=
    exists_smoothFrame_holomorphicFactor_fderiv_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha
      h_nonzero
  set k := analyticOrderNatAt σ a
  -- Shrink the ball so that the factorization `σ = (z - a) ^ k • G` holds on it, with `G`
  -- holomorphic and nonvanishing there.
  have hB : ∀ᶠ z in 𝓝 a, z ∈ ball a r := ball_mem_nhds a hr
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hB.and
    (hfact.and (hG.eventually_analyticAt.and (hG.continuousAt.eventually_ne hG₀))))
  have hεr : ball a ε ⊆ ball a r := fun z hz ↦ (hball z hz).1
  let P : E →L[ℝ] ℂ →L[ℝ] E := (lsmul ℝ ℂ).flip
  have hP (v : E) (w : ℂ) : P v w = w • v := by simp [P]
  let F (z : ℂ) : ℂ →L[ℝ] E := T z ∘L P (G z)
  have hFJ (z : ℂ) (hz : z ∈ ball a ε) : J (u z) ∘L F z = F z ∘L j := by
    ext w
    have h := congrArg (fun L : E →L[ℝ] E ↦ L (w • G z)) (hTJ z (hεr hz))
    simpa only [F, ContinuousLinearMap.comp_apply, hP, lsmul_apply, smul_apply, id_apply,
      smul_smul, smul_eq_mul] using h
  refine ⟨k, ε, hε, hεr.trans hsub, F, ?_, fun z hz ↦ ?_, hFJ, fun z hz ↦ ?_⟩
  · have hGs : ContDiffOn ℝ ∞ G (ball a ε) := fun z hz ↦
      ((hball z hz).2.2.1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    exact (hT.mono hεr).clm_comp (P.contDiff.comp_contDiffOn hGs)
  · exact (ContinuousLinearEquiv.unitsEquiv ℝ E (hTu z (hεr hz)).unit).injective.comp
      (smul_left_injective ℂ (hball z hz).2.2.2)
  · -- Both sides are complex linear for `J (u z)`, so it suffices to compare them at `1`.
    have hCR : fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) :=
      fderiv_apply_I_eq_of_cauchyRiemannOperator_eq_zero (hhol z (hsub (hεr hz)))
    have hFI : (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) I =
        J (u z) ((F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) 1) := by
      have h := congrArg (fun L : ℂ →L[ℝ] E ↦ L ((z - a) ^ k)) (hFJ z hz)
      simp only [ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul, mul_one] at h ⊢
      rw [h, mul_comm]
    have h1 : fderiv ℝ u z 1 = (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) 1 := by
      simp only [F, ContinuousLinearMap.comp_apply, lsmul_apply, smul_eq_mul, mul_one, hP]
      have hd : fderiv ℝ u z 1 = T z (σ z) := he (hεr hz)
      rw [hd, (hball z hz).2.1]
    exact ContinuousLinearMap.eq_of_apply_one_eq_of_apply_I_eq (K := ℂ) hCR hFI h1

/-- **The leading factor of the derivative of a pseudoholomorphic curve.** Near a point `a` at
which the derivative germ of a smooth pseudoholomorphic curve `u` in a finite-dimensional real
normed space `V` is nonzero, the derivative factors as `du_z = F z ∘ (z - a) ^ k`: multiplication
by `(z - a) ^ k` followed by a smooth family `F` of injective real-linear maps `ℂ → V`, each complex
linear for `J (u z)`. Thus `F z` spans the `J`-complex line `im du_z` off `a`, and also at `a`,
where `du_a` may vanish; the exponent `k` is zero exactly when `a` is a regular point, and is the
order of `a` as a critical point otherwise. Off `a`, the exponent and the leading value `F a` are
determined by `du` (`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`). -/
theorem exists_fderiv_eq_comp_lsmul_sub_pow_of_cauchyRiemann
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {W : Set V} {u : ℂ → V} {J : V → V →L[ℝ] V}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (h_nonzero : ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 = 0) :
    ∃ k : ℕ, ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ F : ℂ → ℂ →L[ℝ] V,
      ContDiffOn ℝ ∞ F (ball a r) ∧ (∀ z ∈ ball a r, Injective (F z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L F z = F z ∘L j) ∧
      ∀ z ∈ ball a r, fderiv ℝ u z = F z ∘L lsmul ℝ ℂ ((z - a) ^ k) := by
  -- Read `u` through a real-linear isomorphism `Φ : ℂⁿ → V`: the curve `u' = Φ⁻¹ ∘ u` solves the
  -- equation for the structure `J' = Φ⁻¹ J Φ`, so the holomorphic factorization applies to it.
  obtain ⟨n, Φ, -⟩ := (J (u a)).exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul
    (ContinuousLinearMap.ext (hJ₂ a ha))
  let Ψ : V →L[ℝ] EuclideanSpace ℂ (Fin n) := Φ.symm
  let Φ' : EuclideanSpace ℂ (Fin n) →L[ℝ] V := Φ
  let u' := Ψ ∘ u
  let J' := fun w ↦ Ψ ∘L J (Φ' w) ∘L Φ'
  have hΦΨ (v : V) : Φ' (Ψ v) = v := Φ.apply_symm_apply v
  have hΨΦ (w : EuclideanSpace ℂ (Fin n)) : Ψ (Φ' w) = w := Φ.symm_apply_apply w
  have hJ'u (z : ℂ) (w : EuclideanSpace ℂ (Fin n)) : J' (u' z) w = Ψ (J (u z) (Φ' w)) := by
    simp only [J', u', ContinuousLinearMap.comp_apply, Function.comp_apply, hΦΨ]
  have hfd (z : ℂ) : fderiv ℝ u' z = Ψ ∘L fderiv ℝ u z := Φ.symm.comp_fderiv
  have hu' : ContDiffOn ℝ ∞ u' Ω := Ψ.contDiff.comp_contDiffOn hu
  have huW' : MapsTo u' Ω (Φ' ⁻¹' W) := fun z hz ↦ by
    simpa only [mem_preimage, u', Function.comp_apply, hΦΨ] using huW hz
  have hJ' : ContDiffOn ℝ ∞ J' (Φ' ⁻¹' W) :=
    contDiffOn_const.clm_comp ((hJ.comp Φ'.contDiff.contDiffOn fun _ h ↦ h).clm_comp
      contDiffOn_const)
  have hJ₂' (z : ℂ) (hz : z ∈ Ω) (v : EuclideanSpace ℂ (Fin n)) :
      J' (u' z) (J' (u' z) v) = -v := by
    rw [hJ'u, hJ'u, hΦΨ, hJ₂ z hz, map_neg, hΨΦ]
  have hhol' (z : ℂ) (hz : z ∈ Ω) : cauchyRiemannOperator j J' u' z = 0 := by
    have hJK : (fderiv ℝ Ψ (u z)).comp (J (u z)) = (J' (Ψ (u z))).comp (fderiv ℝ Ψ (u z)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [Ψ.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact (congrArg Ψ (congrArg (J (u z)) (hΦΨ v))).symm.trans (hJ'u z (Ψ v)).symm
    rw [cauchyRiemannOperator_comp j J J' u Ψ z
      ((hu.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hz))
      Ψ.differentiableAt hJK, hhol z hz, comp_zero]
  have h_nonzero' : ¬ ∀ᶠ z in 𝓝 a, fderiv ℝ u' z 1 = 0 := fun h ↦ h_nonzero <| by
    filter_upwards [h] with z hz
    rw [hfd, ContinuousLinearMap.comp_apply] at hz
    rw [← hΦΨ (fderiv ℝ u z 1), hz, map_zero]
  obtain ⟨k, r, hr, hsub, F', hF', hinj', hJF', hfac'⟩ :=
    exists_fderiv_eq_comp_lsmul_sub_pow_of_cauchyRiemann_complex hu'
      (hW.preimage Φ'.continuous) huW' hJ' hJ₂' hhol' ha h_nonzero'
  refine ⟨k, r, hr, hsub, fun z ↦ Φ' ∘L F' z, contDiffOn_const.clm_comp hF',
    fun z hz ↦ Φ.injective.comp (hinj' z hz), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have h := congr(Φ' ($(hJF' z hz) w))
    rw [ContinuousLinearMap.comp_apply, hJ'u, hΦΨ] at h
    simpa only [ContinuousLinearMap.comp_apply] using h
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have h := congr(Φ' ($(hfac' z hz) w))
    rw [hfd, ContinuousLinearMap.comp_apply, hΦΨ] at h
    simpa only [ContinuousLinearMap.comp_apply] using h

/-- The derivative of a nonconstant smooth pseudoholomorphic curve on a connected open set, in a
finite-dimensional real normed space `V`, factors near every point `a` as
`du_z = F z ∘ (z - a) ^ k`, with `F` a smooth family of injective real-linear maps `ℂ → V`, each
complex linear for `J (u z)`. The exponent `k` is zero at regular points and is the order of `a`
as a critical point otherwise. -/
theorem exists_fderiv_eq_comp_lsmul_sub_pow_of_nonconstant_cauchyRiemann
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {W : Set V} {u : ℂ → V} {J : V → V →L[ℝ] V}
    (hu : ContDiffOn ℝ ∞ u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ ∞ J W) (hJ₂ : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    {a : ℂ} (ha : a ∈ Ω) (hΩc : IsPreconnected (Ω : Set ℂ))
    (hne : ∃ z ∈ Ω, ∃ w ∈ Ω, u z ≠ u w) :
    ∃ k : ℕ, ∃ r, 0 < r ∧ ball a r ⊆ Ω ∧ ∃ F : ℂ → ℂ →L[ℝ] V,
      ContDiffOn ℝ ∞ F (ball a r) ∧ (∀ z ∈ ball a r, Injective (F z)) ∧
      (∀ z ∈ ball a r, J (u z) ∘L F z = F z ∘L j) ∧
      ∀ z ∈ ball a r, fderiv ℝ u z = F z ∘L lsmul ℝ ℂ ((z - a) ^ k) :=
  exists_fderiv_eq_comp_lsmul_sub_pow_of_cauchyRiemann hu hW huW hJ hJ₂ hhol ha
    (not_eventually_fderiv_apply_one_eq_zero_of_nonconstant_cauchyRiemann (hu.of_le (by simp))
      huW (hJ.of_le (by simp)) hJ₂ hhol ha hΩc hne)

end TauCeti
