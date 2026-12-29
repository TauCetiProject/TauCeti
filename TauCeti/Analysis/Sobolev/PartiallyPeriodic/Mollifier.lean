/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Friedrichs mollifiers on partially periodic Sobolev spaces

Averaging translations against an integrable kernel defines a bounded operator on
`Hᵏ_Λ` for every discrete period group `Λ`. For positive scales this is convolution with
the dilated kernel on the covering space. A nonnegative kernel of mass one gives contractions
that converge strongly to the identity. A finite first absolute moment gives a linear rate
when losing one derivative. An even kernel gives a symmetric operator, and a smooth compactly
supported kernel gains Sobolev derivatives. These properties are used in Friedrichs regularisation
of symmetric hyperbolic systems (see Majda, *Compressible Fluid Flow and Systems of Conservation
Laws in Several Space Variables*, Ch. 2, §2.1).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}

private theorem integrable_translate_smul (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    Integrable (fun z ↦ φ z • translate (-(ε • z)) x) := by
  have ht : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ translate (-(ε • z)) x :=
    (continuous_translate x).comp (by fun_prop)
  exact (hφ.norm.mul_const ‖x‖).mono' (hφ.aestronglyMeasurable.smul ht.aestronglyMeasurable)
    (.of_forall fun z ↦ by
      rw [norm_smul, LinearIsometryEquiv.norm_map])

private theorem norm_integral_translate_smul_le (ε : ℝ) (x : sobolevSpace Λ k) :
    ‖∫ z, φ z • translate (-(ε • z)) x‖ ≤ (∫ z, ‖φ z‖) * ‖x‖ := by
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const] using
    (norm_integral_le_integral_norm (f := fun z ↦ φ z • translate (-(ε • z)) x))

/-- The translation average against `φ` at scale `ε`, acting on the mixed Sobolev space. -/
noncomputable def mollifier (hφ : Integrable φ) (ε : ℝ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ z, φ z • translate (-(ε • z)) x
      map_add' := fun x y ↦ by
        simpa only [map_add, smul_add] using
          integral_add (integrable_translate_smul hφ ε x) (integrable_translate_smul hφ ε y)
      map_smul' := fun c x ↦ by
        simpa only [RingHom.id_apply, map_smul, smul_comm (φ _) c] using
          integral_smul c (fun z ↦ φ z • translate (-(ε • z)) x) }
    (∫ z, ‖φ z‖) (norm_integral_translate_smul_le ε)

/-- The mollifier is the Bochner integral of weighted translations. -/
theorem mollifier_apply (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    mollifier hφ ε x = ∫ z, φ z • translate (-(ε • z)) x := (rfl)

/-- The operator norm of the mollifier is bounded by the kernel's `L¹` norm. -/
theorem norm_mollifier_le (hφ : Integrable φ) (ε : ℝ) :
    ‖mollifier (Λ := Λ) (k := k) hφ ε‖ ≤ ∫ z, ‖φ z‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- A nonnegative kernel of mass one defines a contraction on `Hᵏ_Λ`. -/
theorem norm_mollifier_le_one (hφ : Integrable φ) (hφ₀ : 0 ≤ᵐ[volume] φ)
    (hφ₁ : ∫ z, φ z = 1) (ε : ℝ) :
    ‖mollifier (Λ := Λ) (k := k) hφ ε‖ ≤ 1 := by
  refine (norm_mollifier_le hφ ε).trans_eq ?_
  rw [integral_congr_ae (hφ₀.mono fun _ hz ↦ Real.norm_of_nonneg hz), hφ₁]

/-- At scale zero the translation average acts by the mass of its kernel. -/
@[simp]
theorem mollifier_zero_apply (hφ : Integrable φ) (x : sobolevSpace Λ k) :
    mollifier hφ 0 x = (∫ z, φ z) • x := by
  simp only [mollifier_apply, zero_smul, neg_zero, translate_zero, integral_smul_const]

private theorem integral_translate_eq_convolution (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ z, φ z * u (x + -(ε • z))) =
      ((fun z ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • z)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u) x := by
  have hd := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun z ↦ φ z * u (x - ε • z)) hε.le
  simp only [smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
    finrank_euclideanSpace_fin, smul_eq_mul] at hd
  simp only [convolution_lsmul, smul_eq_mul, ← sub_eq_add_neg, mul_assoc,
    integral_const_mul, hd, inv_mul_cancel_left₀ (pow_ne_zero _ hε.ne')]

/-- At positive scales the mixed Sobolev mollifier is represented by convolution with the
usual mass-preserving dilation of the kernel on the covering space. -/
theorem mollifier_ae_eq_convolution (hφ : Integrable φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    (mollifier hφ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      (fun z ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • z)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  let u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • z)
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  let R := toLpRestrict (k := k) hF
  have hi := integrable_translate_smul hφ ε x
  -- Identify the average on a fundamental domain, then use periodicity to lift the equality.
  have hrep := (R.integrable_comp hi).coeFn_integral_Lp
    (X := fun z w ↦ φ z * u (w + -(ε • z))) (by
      refine (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving ?_).mul ?_
      · exact Measure.quasiMeasurePreserving_fst
      · exact (u.measurable.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z ↦ (toLpRestrict_ae_eq hF _).trans <| ae_restrict_of_ae <|
      (AEEqFun.coeFn_smul (φ z) (translate (-(ε • z)) x).val).trans <|
        (translate_ae_eq (-(ε • z)) x).const_smul (φ z))
  rw [R.integral_comp_comm hi, ← mollifier_apply hφ ε x] at hrep
  have hrestrict : (mollifier hφ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume.restrict F]
      ψ ⋆[L] u :=
    (toLpRestrict_ae_eq hF _).symm.trans <| hrep.trans <|
      .of_forall (integral_translate_eq_convolution hε u)
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine hF.ae_eq_of_ae_eq_restrict
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic (mollifier hφ ε x) ha)
    (Λ.forall_vadd_ae_eq_iff.2 fun a ha ↦ .of_forall fun w ↦ ?_) hrestrict
  have hf := convolution_congr L (EventuallyEq.rfl (f := ψ)) (ae_periodic x ha)
  simpa only [L, ψ, convolution_lsmul, add_sub_right_comm] using congrFun hf w

/-- Mollification commutes with the inclusion into a lower Sobolev order. -/
@[simp]
theorem inclusion_mollifier (hφ : Integrable φ) (h : l ≤ k) (x : sobolevSpace Λ k) :
    inclusion h (mollifier hφ ε x) = mollifier hφ ε (inclusion h x) := by
  rw [mollifier_apply, ← (inclusion h).integral_comp_comm (integrable_translate_smul hφ ε x),
    mollifier_apply]
  simp only [map_smul, inclusion_translate]

/-- Mollification commutes with weak partial derivatives. -/
@[simp]
theorem weakDeriv_mollifier (hφ : Integrable φ) (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    weakDeriv i (mollifier hφ ε x) = mollifier hφ ε (weakDeriv i x) := by
  rw [mollifier_apply, ← (weakDeriv i).integral_comp_comm (integrable_translate_smul hφ ε x),
    mollifier_apply]
  simp only [map_smul, weakDeriv_translate]

/-- An even kernel defines a symmetric mollifier for the mixed Sobolev inner product. -/
theorem isSymmetric_mollifier (hφ : Integrable φ) (heven : Function.Even φ) (ε : ℝ) :
    (mollifier (Λ := Λ) (k := k) hφ ε).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, mollifier_apply]
  rw [real_inner_comm y (∫ z, φ z • translate (-(ε • z)) x),
    ← innerSL_apply_apply, ← (innerSL ℝ y).integral_comp_comm (integrable_translate_smul hφ ε x),
    ← innerSL_apply_apply, ← (innerSL ℝ x).integral_comp_comm (integrable_translate_smul hφ ε y)]
  rw [← integral_neg_eq_self (f := fun z ↦ innerSL ℝ y (φ z • translate (-(ε • z)) x))]
  congr 1
  funext z
  simp only [map_smul, innerSL_apply_apply, heven z, smul_neg, neg_neg]
  rw [real_inner_comm _ y, LinearIsometryEquiv.inner_map_eq_flip, translate_symm]

private theorem mollifier_sub_eq_integral (hφ : Integrable φ) (hφ₁ : ∫ z, φ z = 1) (ε : ℝ)
    (x : sobolevSpace Λ k) :
    mollifier hφ ε x - x = ∫ z, φ z • (translate (-(ε • z)) x - x) := by
  simp only [smul_sub, integral_sub (integrable_translate_smul hφ ε x) (hφ.smul_const x),
    integral_smul_const, hφ₁, one_smul, mollifier_apply]

/-- As the scale tends to zero, mollification with a mass-one kernel converges strongly to the
identity on every `Hᵏ_Λ`. -/
theorem tendsto_mollifier (hφ : Integrable φ) (hφ₁ : ∫ z, φ z = 1) (x : sobolevSpace Λ k) :
    Tendsto (fun ε : ℝ ↦ mollifier hφ ε x) (𝓝 0) (𝓝 x) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [mollifier_sub_eq_integral hφ hφ₁]
  have hcont (z : EuclideanSpace ℝ (Fin n)) :
      Continuous fun ε : ℝ ↦ φ z • (translate (-(ε • z)) x - x) := by
    have ht : Continuous fun ε : ℝ ↦ translate (-(ε • z)) x :=
      (continuous_translate x).comp (by fun_prop)
    exact (ht.sub continuous_const).const_smul (φ z)
  have hlim (z : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun ε : ℝ ↦ φ z • (translate (-(ε • z)) x - x)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul, neg_zero, translate_zero, sub_self, smul_zero] using
      (hcont z).continuousAt (x := 0) |>.tendsto
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (f := fun _ ↦ (0 : sobolevSpace Λ k)) (fun z ↦ ‖φ z‖ * (2 * ‖x‖))
    (.of_forall fun ε ↦ ((integrable_translate_smul hφ ε x).sub (hφ.smul_const x)
      |>.congr (.of_forall fun z ↦ (smul_sub _ _ _).symm)).aestronglyMeasurable)
    (.of_forall fun ε ↦ .of_forall fun z ↦ ?_) (hφ.norm.mul_const _) (.of_forall hlim)
  · simpa only [integral_zero] using h
  · rw [norm_smul, two_mul]
    gcongr
    simpa only [LinearIsometryEquiv.norm_map] using norm_sub_le (translate (-(ε • z)) x) x

/-- For kernels with a finite first absolute moment, mollification of an `Hᵏ⁺¹_Λ` function
changes it in `Hᵏ_Λ` by at most a constant times the scale and its `Hᵏ⁺¹_Λ` norm. -/
theorem exists_norm_mollifier_sub_le (hφ : Integrable φ) (hφ₁ : ∫ z, φ z = 1)
    (hmoment : Integrable (fun z ↦ ‖φ z‖ * ‖z‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (x : sobolevSpace Λ (k + 1)),
      ‖mollifier hφ ε (inclusion k.le_succ x) - inclusion k.le_succ x‖ ≤ C * |ε| * ‖x‖ := by
  obtain ⟨C, hC, htrans⟩ := exists_norm_translate_sub_le k Λ
  refine ⟨(∫ z, ‖φ z‖ * ‖z‖) * C, by positivity, fun ε x ↦ ?_⟩
  let y := inclusion k.le_succ x
  rw [mollifier_sub_eq_integral hφ hφ₁]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_translate_smul hφ ε y).sub (hφ.smul_const y)
  calc
    _ ≤ ∫ z, (‖φ z‖ * ‖z‖) * (C * |ε| * ‖x‖) := by
      refine integral_mono (hi.norm.congr (.of_forall fun z ↦ ?_))
        (hmoment.mul_const _) fun z ↦ ?_
      · simp only [Pi.sub_apply, smul_sub, y]
      · rw [norm_smul]
        calc
          _ ≤ ‖φ z‖ * (C * ‖-(ε • z)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (htrans _ x) (norm_nonneg _)
          _ = _ := by
            simp only [norm_neg, norm_smul, Real.norm_eq_abs]
            ring
    _ = _ := by rw [integral_mul_const]; ring

private theorem fderiv_dilatedKernel_apply (hφ : Differentiable ℝ φ)
    (z v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • w)) z v =
      ε⁻¹ * ((ε ^ n)⁻¹ * fderiv ℝ φ (ε⁻¹ • z) v) := by
  have H := ((hφ _).hasFDerivAt.comp z
    (ContinuousLinearMap.lsmul ℝ ℝ (ε⁻¹) : EuclideanSpace ℝ (Fin n) →L[ℝ] _).hasFDerivAt
    ).const_mul (ε ^ n)⁻¹
  have H' := H.fderiv
  simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply] at H'
  rw [H']
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
    map_smul, smul_eq_mul]
  ring

private theorem hasWeakLineDerivOn_mollifier {v : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    let h₀ := hφ.continuous.integrable_of_hasCompactSupport hc
    let h₁ := ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous (fun z ↦ fderiv ℝ φ z v)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
    HasWeakLineDerivOn volume ⊤
      (mollifier h₀ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      ((ε⁻¹ • mollifier h₁ ε x : sobolevSpace Λ k) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) v := by
  dsimp only
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • z)
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (ε ^ n)⁻¹ * fderiv ℝ φ (ε⁻¹ • z) v
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hu : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp <|
    (hF.memLpLoc u.aestronglyMeasurable (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic x ha)
      two_ne_zero ENNReal.ofNat_ne_top (memLp_two_restrict hF x)).locallyIntegrableOn
      (by norm_num) isOpen_univ.isLocallyClosed
  have hcψ : HasCompactSupport ψ :=
    (hc.comp_smul (inv_ne_zero hε.ne')).comp_left (g := fun r : ℝ ↦ (ε ^ n)⁻¹ * r) (mul_zero _)
  have hcχ : HasCompactSupport χ :=
    ((hc.fderiv_apply ℝ v).comp_smul (inv_ne_zero hε.ne')).comp_left
      (g := fun r : ℝ ↦ (ε ^ n)⁻¹ * r) (mul_zero _)
  have hψ₀ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_const.mul (hψ₀.comp (contDiff_const_smul _))
  have hχ : Continuous χ := by
    exact continuous_const.mul (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (by fun_prop))
  have hline (z : EuclideanSpace ℝ (Fin n)) :
      HasLineDerivAt ℝ (ψ ⋆[L] u) (ε⁻¹ * (χ ⋆[L] u) z) z v := by
    have hd := (hcψ.hasFDerivAt_convolution_left L hψ hu z).hasLineDerivAt (v := v)
    rw [convolution_def, ContinuousLinearMap.integral_apply
      ((hcψ.fderiv ℝ).convolutionExists_left (L.precompL _) (hψ.continuous_fderiv one_ne_zero)
        hu z).integrable] at hd
    simpa only [L, convolution_lsmul, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.lsmul_apply, ψ, χ,
      fderiv_dilatedKernel_apply (hφ.differentiable (by simp)), smul_eq_mul, mul_assoc,
      integral_const_mul] using hd
  have hloc : LocallyIntegrable (ψ ⋆[L] u) volume :=
    (hcψ.continuous_convolution_left L hψ.continuous hu).locallyIntegrable
  have hloc' : LocallyIntegrable (fun z ↦ ε⁻¹ * (χ ⋆[L] u) z) volume :=
    (continuous_const.mul (hcχ.continuous_convolution_left L hχ hu)).locallyIntegrable
  have hweak := hasWeakLineDerivOn_of_hasLineDerivAt (Ω := ⊤)
    (hloc.locallyIntegrableOn univ) (hloc'.locallyIntegrableOn univ) (fun z _ ↦ hline z)
  refine (hweak.congr_ae (ae_restrict_of_ae (mollifier_ae_eq_convolution _ hε x).symm)
    ).congr_ae_deriv (ae_restrict_of_ae ?_)
  have h₁ : Integrable (fun z ↦ fderiv ℝ φ z v) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  filter_upwards [mollifier_ae_eq_convolution h₁ hε x,
    AEEqFun.coeFn_smul ε⁻¹ (mollifier h₁ ε x).val] with z h1 h2
  exact (h2.trans (congrArg (ε⁻¹ * ·) h1)).symm

/-- A smooth compactly supported kernel gains one Sobolev derivative at positive scales.
The weak derivatives of the lift are determined by differentiating the kernel. -/
theorem exists_inclusion_eq_mollifier (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hε : 0 < ε) (x : sobolevSpace Λ k) :
    let h₀ := hφ.continuous.integrable_of_hasCompactSupport hc
    ∃ y : sobolevSpace Λ (k + 1), inclusion k.le_succ y = mollifier h₀ ε x ∧
      ∀ i : Fin n,
        let v := EuclideanSpace.single i (1 : ℝ)
        let h₁ := ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const :
          Continuous (fun z ↦ fderiv ℝ φ z v)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
        weakDeriv i y = ε⁻¹ • mollifier h₁ ε x := by
  dsimp only
  obtain ⟨y, hy, hd⟩ := exists_inclusion_eq_and_weakDeriv_eq
    (mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε (inclusion (Nat.zero_le k) x))
    (fun i ↦ ε⁻¹ • mollifier
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const :
        Continuous (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1))
        ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))) ε x)
    (fun i ↦ by
      rw [← inclusion_mollifier, coe_inclusion]
      exact hasWeakLineDerivOn_mollifier hφ hc hε x)
  exact ⟨y, inclusion_injective (Nat.zero_le k) (by rwa [inclusion_inclusion, inclusion_mollifier]),
    hd⟩

/-- A smooth compactly supported kernel maps `L²_Λ` into every mixed Sobolev order. -/
theorem exists_inclusion_zero_eq_mollifier (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hε : 0 < ε) (x : sobolevSpace Λ 0) (l : ℕ) :
    ∃ y : sobolevSpace Λ l, inclusion (Nat.zero_le l) y =
      mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε x := by
  induction l generalizing φ with
  | zero => exact ⟨_, inclusion_self _⟩
  | succ l ih =>
    let d (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) := fderiv ℝ φ z (EuclideanSpace.single i 1)
    have hd (i : Fin n) : ContDiff ℝ ∞ (d i) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc (i : Fin n) : HasCompactSupport (d i) := hc.fderiv_apply ℝ _
    choose y hy using fun i ↦ ih (hd i) (hdc i)
    refine exists_inclusion_eq_and_weakDeriv_eq _ (fun i ↦ ε⁻¹ • y i) (fun i ↦ ?_) |>.imp
      (fun z hz ↦ hz.1)
    have h₁ := hasWeakLineDerivOn_mollifier (v := EuclideanSpace.single i 1) hφ hc hε x
    have hcoe := AEEqFun.coeFn_smul ε⁻¹ (y i).val
    have hy' := congrArg Subtype.val (hy i)
    rw [coe_inclusion] at hy'
    refine h₁.congr_ae_deriv (ae_restrict_of_ae ?_)
    refine (AEEqFun.coeFn_smul ε⁻¹ _).trans ?_
    exact (EventuallyEq.of_eq (congrArg
      (fun u : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ ↦ ε⁻¹ • (u : EuclideanSpace ℝ (Fin n) → ℝ))
      hy'.symm)).trans hcoe.symm

/-- A smooth compactly supported kernel gains one derivative with a bound of order
`1 + ε⁻¹`, uniformly over positive scales. -/
theorem exists_norm_le_inclusion_eq_mollifier (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (_ : 0 < ε) (x : sobolevSpace Λ k),
      ∃ y : sobolevSpace Λ (k + 1),
        inclusion k.le_succ y = mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε x ∧
        ‖y‖ ≤ C * (1 + ε⁻¹) * ‖x‖ := by
  let A := ∫ z, ‖φ z‖
  let B i := ∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hB (i : Fin n) : 0 ≤ B i := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨A + ∑ i, B i, by positivity, fun ε hε x ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := exists_inclusion_eq_mollifier hφ hc hε x
  have hbase : ‖inclusion (Nat.zero_le _) y‖ ≤ A * ‖x‖ := by
    rw [← inclusion_inclusion (Nat.zero_le k) k.le_succ, hy]
    exact (norm_inclusion_le _ _).trans <|
      (ContinuousLinearMap.le_opNorm _ x).trans <|
        mul_le_mul_of_nonneg_right (norm_mollifier_le _ ε) (norm_nonneg _)
  have hpartial (i : Fin n) : ‖weakDeriv i y‖ ≤ ε⁻¹ * (B i * ‖x‖) := by
    rw [hd i, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ x).trans <|
      mul_le_mul_of_nonneg_right (norm_mollifier_le _ ε) (norm_nonneg _)
  let S := ∑ i : Fin n, ‖weakDeriv i y‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnorm : ‖y‖ ≤ ‖inclusion (Nat.zero_le _) y‖ + S := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc
      _ ≤ ‖inclusion (Nat.zero_le _) y‖ ^ 2 + ∑ i, ‖weakDeriv i y‖ ^ 2 :=
        norm_sq_le_norm_inclusion_sq_add_sum_norm_weakDeriv_sq y
      _ ≤ ‖inclusion (Nat.zero_le _) y‖ ^ 2 + S ^ 2 :=
        add_le_add (le_refl _) (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (inclusion (Nat.zero_le _) y)) hS]
  refine ⟨y, hy, hnorm.trans ?_⟩
  calc
    _ ≤ A * ‖x‖ + ∑ i, ε⁻¹ * (B i * ‖x‖) :=
      add_le_add hbase (Finset.sum_le_sum fun i _ ↦ hpartial i)
    _ = (A + ε⁻¹ * ∑ i, B i) * ‖x‖ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := by
      gcongr
      have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ ↦ hB i
      nlinarith [mul_nonneg hA (inv_nonneg.mpr hε.le)]

end TauCeti.PartiallyPeriodicSobolev
