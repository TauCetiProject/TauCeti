/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.RepresentationTheory.Continuous.Integrated.Basic

/-!
# Friedrichs mollifiers on partially periodic Sobolev spaces

Averaging translations against an integrable kernel defines a bounded operator on
`Hᵏ_Λ` for every discrete period group `Λ`. For positive scales this is convolution with
the dilated kernel on the covering space. A nonnegative kernel of mass one gives contractions
that converge strongly to the identity. A finite first absolute moment gives a linear rate
when losing one derivative. An almost everywhere even kernel gives a symmetric operator, and a
smooth compactly supported kernel gains Sobolev derivatives. These properties are used in
Friedrichs regularisation of symmetric hyperbolic systems (see Majda, *Compressible Fluid Flow
and Systems of Conservation Laws in Several Space Variables*, Ch. 2, §2.1).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}

/-- The additive translation action with its parameter rescaled by `-ε`. -/
private noncomputable def scaledTranslation (ε : ℝ) :
    ContRepresentation ℝ (Multiplicative (EuclideanSpace ℝ (Fin n))) (sobolevSpace Λ k) :=
  .ofMonoidHom
    { toFun := fun z ↦ (translate (-(ε • z.toAdd))).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun x ↦ by
        simpa only [toAdd_one, smul_zero, neg_zero, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, one_apply_eq_self] using translate_zero x
      map_mul' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ by
        simpa only [toAdd_mul, smul_add, neg_add, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
          translate_add (-(ε • a.toAdd)) (-(ε • b.toAdd)) x }

private theorem scaledTranslation_apply (ε : ℝ) (z : Multiplicative (EuclideanSpace ℝ (Fin n)))
    (x : sobolevSpace Λ k) : scaledTranslation ε z x = translate (-(ε • z.toAdd)) x :=
  rfl

private theorem continuous_scaledTranslation (ε : ℝ) (x : sobolevSpace Λ k) :
    Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ scaledTranslation ε (.ofAdd z) x := by
  simp only [scaledTranslation_apply, toAdd_ofAdd]
  exact (continuous_translate x).comp (by fun_prop)

private theorem isUnitary_scaledTranslation (ε : ℝ) :
    (scaledTranslation (Λ := Λ) (k := k) ε).IsUnitary := by
  refine (ContRepresentation.isUnitary_iff_norm_map _).2 fun z x ↦ ?_
  rw [scaledTranslation_apply, LinearIsometryEquiv.norm_map]

/-- The weighted translates in the Bochner formula for mollification are integrable. -/
theorem integrable_smul_translate (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    Integrable (fun z ↦ φ z • translate (-(ε • z)) x) := by
  simpa only [scaledTranslation_apply, toAdd_ofAdd] using
    hφ.smul_bdd_of_continuous ‖x‖ (continuous_scaledTranslation ε x)
      (.of_forall fun z ↦ ((isUnitary_scaledTranslation ε).norm_map (.ofAdd z) x).le)

/-- The translation average against `φ` at scale `ε`, acting on the mixed Sobolev space. -/
noncomputable def mollifier (hφ : Integrable φ) (ε : ℝ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k :=
  (scaledTranslation ε).integratedOperatorL1 (continuous_scaledTranslation ε)
    (isUnitary_scaledTranslation ε).exists_norm_le volume (hφ.toL1 φ)

/-- The mollifier is the Bochner integral of weighted translations. -/
theorem mollifier_apply (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    mollifier hφ ε x = ∫ z, φ z • translate (-(ε • z)) x := by
  rw [mollifier, ContRepresentation.integratedOperatorL1_toL1]
  simp only [scaledTranslation_apply, toAdd_ofAdd]

/-- The operator norm of the mollifier is bounded by the kernel's `L¹` norm. -/
theorem norm_mollifier_le (hφ : Integrable φ) (ε : ℝ) :
    ‖mollifier (Λ := Λ) (k := k) hφ ε‖ ≤ ∫ z, ‖φ z‖ := by
  rw [mollifier]
  calc
    _ ≤ 1 * ‖hφ.toL1 φ‖ :=
      (scaledTranslation ε).norm_integratedOperatorL1_le
        (isUnitary_scaledTranslation ε).norm_le_one _
    _ = _ := by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact integral_congr_ae (hφ.coeFn_toL1.mono fun z hz ↦ congrArg norm hz)

/-- A nonnegative kernel of mass one defines a contraction on `Hᵏ_Λ`. -/
theorem norm_mollifier_le_one (hφ₀ : 0 ≤ᵐ[volume] φ) (hφ₁ : ∫ z, φ z = 1) (ε : ℝ) :
    ‖mollifier (Λ := Λ) (k := k) (integrable_of_integral_eq_one hφ₁) ε‖ ≤ 1 := by
  refine (norm_mollifier_le (integrable_of_integral_eq_one hφ₁) ε).trans_eq ?_
  rw [integral_congr_ae (hφ₀.mono fun _ hz ↦ Real.norm_of_nonneg hz), hφ₁]

/-- At scale zero the translation average acts by the mass of its kernel. -/
@[simp]
theorem mollifier_zero_apply (hφ : Integrable φ) (x : sobolevSpace Λ k) :
    mollifier hφ 0 x = (∫ z, φ z) • x := by
  simp only [mollifier_apply, zero_smul, neg_zero, translate_zero, integral_smul_const]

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
  have hi := integrable_smul_translate hφ ε x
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
      .of_forall (fun w ↦ by
        simpa only [ψ, L, finrank_euclideanSpace_fin, smul_eq_mul, sub_eq_add_neg] using
          (convolution_dilation_eq_integral (μ := volume) hε φ u w).symm)
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine hF.ae_eq_of_ae_eq_restrict
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic (mollifier hφ ε x) ha)
    (Λ.forall_vadd_ae_eq_iff.2 fun a ha ↦ .of_forall fun w ↦ ?_) hrestrict
  have hf := convolution_congr L (EventuallyEq.rfl (f := ψ)) (ae_periodic x ha)
  simpa only [L, ψ, convolution_lsmul, add_sub_right_comm] using congrFun hf w

/-- A continuous linear map between mixed Sobolev spaces that commutes with translations
also commutes with mollification. -/
theorem continuousLinearMap_mollifier (hφ : Integrable φ)
    (A : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ l)
    (hcomm : ∀ a y, A (translate a y) = translate a (A y)) (x : sobolevSpace Λ k) :
    A (mollifier hφ ε x) = mollifier hφ ε (A x) := by
  rw [mollifier_apply, ← A.integral_comp_comm (integrable_smul_translate hφ ε x),
    mollifier_apply]
  simp only [map_smul, hcomm]

/-- Mollification commutes with the inclusion into a lower Sobolev order. -/
@[simp]
theorem inclusion_mollifier (hφ : Integrable φ) (h : l ≤ k) (x : sobolevSpace Λ k) :
    inclusion h (mollifier hφ ε x) = mollifier hφ ε (inclusion h x) :=
  continuousLinearMap_mollifier hφ (inclusion h) (inclusion_translate h) x

/-- Mollification commutes with weak partial derivatives. -/
@[simp]
theorem weakDeriv_mollifier (hφ : Integrable φ) (i : Fin n) (x : sobolevSpace Λ (k + 1)) :
    weakDeriv i (mollifier hφ ε x) = mollifier hφ ε (weakDeriv i x) :=
  continuousLinearMap_mollifier hφ (weakDeriv i) (weakDeriv_translate i) x

/-- Mollification commutes with translation in the mixed Sobolev space. -/
@[simp]
theorem translate_mollifier (hφ : Integrable φ) (a : EuclideanSpace ℝ (Fin n))
    (x : sobolevSpace Λ k) : translate a (mollifier hφ ε x) = mollifier hφ ε (translate a x) := by
  refine continuousLinearMap_mollifier hφ
    (translate a).toContinuousLinearEquiv.toContinuousLinearMap (fun b y ↦ ?_) x
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← translate_add, add_comm a b]

/-- An almost everywhere even kernel defines a symmetric mollifier for the mixed Sobolev
inner product. -/
theorem isSymmetric_mollifier (hφ : Integrable φ) (heven : ∀ᵐ z ∂volume, φ (-z) = φ z)
    (ε : ℝ) : (mollifier (Λ := Λ) (k := k) hφ ε).toLinearMap.IsSymmetric := by
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, IsSelfAdjoint,
    ContinuousLinearMap.star_eq_adjoint, mollifier,
    ContRepresentation.adjoint_integratedOperatorL1 (isUnitary_scaledTranslation ε)]
  congr 1
  let neg := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg neg (hφ.toL1 φ)),
    Lp.coeFn_compMeasurePreserving (hφ.toL1 φ) neg,
    neg.quasiMeasurePreserving.ae (hφ.coeFn_toL1), hφ.coeFn_toL1, heven]
    with z hstar hcomp hneg hz he
  rw [hstar, Pi.star_apply, star_trivial, hcomp, Function.comp_apply, hneg, he, hz]

/-- As the scale tends to zero, mollification converges strongly to multiplication by the
kernel's mass. For a mass-one kernel the limit is the original function. -/
theorem tendsto_mollifier (hφ : Integrable φ) (x : sobolevSpace Λ k) :
    Tendsto (fun ε : ℝ ↦ mollifier hφ ε x) (𝓝 0) (𝓝 ((∫ z, φ z) • x)) := by
  have hcont : Continuous fun ε : ℝ ↦ mollifier hφ ε x := by
    simp only [mollifier_apply]
    refine continuous_of_dominated
      (fun ε ↦ (integrable_smul_translate hφ ε x).aestronglyMeasurable)
      (fun ε ↦ .of_forall fun z ↦ ?_) (hφ.norm.mul_const ‖x‖) (.of_forall fun z ↦ ?_)
    · simp only [norm_smul, LinearIsometryEquiv.norm_map, le_rfl]
    · exact ((continuous_translate x).comp (by fun_prop)).const_smul (φ z)
  simpa only [mollifier_zero_apply] using hcont.continuousAt (x := 0) |>.tendsto

/-- For kernels with a finite first absolute moment, the difference between mollification
and its value at scale zero in `Hᵏ_Λ` is bounded by a constant times the absolute scale and
the `Hᵏ⁺¹_Λ` norm of the input. -/
theorem exists_norm_mollifier_sub_le (hφ : Integrable φ)
    (hmoment : Integrable (fun z ↦ ‖φ z‖ * ‖z‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (x : sobolevSpace Λ (k + 1)),
      ‖mollifier hφ ε (inclusion k.le_succ x) - (∫ z, φ z) • inclusion k.le_succ x‖ ≤
        C * |ε| * ‖x‖ := by
  obtain ⟨C, hC, htrans⟩ := exists_norm_translate_sub_le k Λ
  refine ⟨(∫ z, ‖φ z‖ * ‖z‖) * C, by positivity, fun ε x ↦ ?_⟩
  rw [mollifier_apply, ← integral_smul_const,
    ← integral_sub (integrable_smul_translate hφ ε _) (hφ.smul_const _)]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∫ z, (‖φ z‖ * ‖z‖) * (C * |ε| * ‖x‖) := by
      refine norm_integral_le_of_norm_le (hmoment.mul_const (C * |ε| * ‖x‖))
        (.of_forall fun z ↦ ?_)
      rw [norm_smul]
      calc
        _ ≤ ‖φ z‖ * (C * ‖-(ε • z)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (htrans _ x) (norm_nonneg _)
        _ = _ := by
          simp only [norm_neg, norm_smul, Real.norm_eq_abs]
          ring
    _ = _ := by rw [integral_mul_const]; ring

private theorem hasWeakLineDerivOn_mollifier {v : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    let h₀ := hφ.continuous.integrable_of_hasCompactSupport hc
    let h₁ := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hφ hc v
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
  have hψ : ContDiff ℝ 1 ψ :=
    contDiff_const.mul (hφ.comp (contDiff_const_smul _))
  have hkernel : (fun w ↦ fderiv ℝ ψ w v) = ε⁻¹ • χ := by
    have hscale : Differentiable ℝ (fun y ↦ φ (ε⁻¹ • y)) :=
      (hφ.differentiable one_ne_zero).comp (by fun_prop)
    funext w
    dsimp only [ψ]
    rw [fderiv_const_mul (hscale w), fderiv_comp_smul]
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, χ]
    ring
  have hweak := ((hcψ.contDiff_convolution_left L hψ hu).contDiffOn
    |>.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⊤)).hasWeakLineDerivOn v
  refine (hweak.congr_ae (ae_restrict_of_ae (mollifier_ae_eq_convolution _ hε x).symm)
    ).congr_ae_deriv (ae_restrict_of_ae ?_)
  have h₁ := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hφ hc v
  filter_upwards [mollifier_ae_eq_convolution h₁ hε x,
    AEEqFun.coeFn_smul ε⁻¹ (mollifier h₁ ε x).val] with z h1 h2
  rw [hcψ.fderiv_convolution_left_apply L hψ hu z v, hkernel, smul_convolution,
    Submodule.coe_smul, h2]
  simp only [Pi.smul_apply, h1, χ, L, u]

/-- A compactly supported `C¹` kernel gains one Sobolev derivative at positive scales.
The weak derivatives of the lift are determined by differentiating the kernel. -/
theorem exists_inclusion_eq_mollifier_and_weakDeriv_eq (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    let h₀ := hφ.continuous.integrable_of_hasCompactSupport hc
    ∃ y : sobolevSpace Λ (k + 1), inclusion k.le_succ y = mollifier h₀ ε x ∧
      ∀ i : Fin n,
        let v := EuclideanSpace.single i (1 : ℝ)
        let h₁ := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hφ hc v
        weakDeriv i y = ε⁻¹ • mollifier h₁ ε x := by
  dsimp only
  obtain ⟨y, hy, hd⟩ := exists_inclusion_eq_and_weakDeriv_eq
    (mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε (inclusion (Nat.zero_le k) x))
    (fun i ↦ ε⁻¹ • mollifier
      (integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hφ hc
        (EuclideanSpace.single i 1)) ε x)
    (fun i ↦ by
      rw [← inclusion_mollifier, coe_inclusion]
      exact hasWeakLineDerivOn_mollifier hφ hc hε x)
  exact ⟨y, inclusion_injective (Nat.zero_le k) (by rwa [inclusion_inclusion, inclusion_mollifier]),
    hd⟩

/-- At positive scales, a compactly supported `C^l` kernel gains `l` derivatives
from any mixed Sobolev order `k`. -/
theorem exists_inclusion_eq_mollifier (l : ℕ) (hφ : ContDiff ℝ l φ) (hc : HasCompactSupport φ)
    (hε : 0 < ε) (x : sobolevSpace Λ k) :
    ∃ y : sobolevSpace Λ (k + l), inclusion (Nat.le_add_right k l) y =
      mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε x := by
  induction l generalizing φ with
  | zero => exact ⟨_, inclusion_self _⟩
  | succ l ih =>
    let d (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) := fderiv ℝ φ z (EuclideanSpace.single i 1)
    have hd (i : Fin n) : ContDiff ℝ l (d i) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc (i : Fin n) : HasCompactSupport (d i) := hc.fderiv_apply ℝ _
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast Nat.succ_pos l)
    choose y hy using fun i ↦ ih (hd i) (hdc i)
    obtain ⟨w, hw, _⟩ := exists_inclusion_eq_and_weakDeriv_eq
      (inclusion (Nat.zero_le k) (mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε x))
      (fun i ↦ ε⁻¹ • y i) (fun i ↦ by
        rw [coe_inclusion, ← coe_inclusion (Nat.le_add_right k l) (ε⁻¹ • y i), map_smul, hy i]
        exact hasWeakLineDerivOn_mollifier hφ₁ hc hε x)
    exact ⟨w, inclusion_injective (Nat.zero_le k) (by rwa [inclusion_inclusion])⟩

/-- A compactly supported `C¹` kernel gains one derivative with a bound of order
`1 + ε⁻¹`, uniformly over positive scales. -/
theorem exists_inclusion_eq_mollifier_and_norm_le (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (_ : 0 < ε) (x : sobolevSpace Λ k),
      ∃ y : sobolevSpace Λ (k + 1),
        inclusion k.le_succ y = mollifier (hφ.continuous.integrable_of_hasCompactSupport hc) ε x ∧
        ‖y‖ ≤ C * (1 + ε⁻¹) * ‖x‖ := by
  let A := ∫ z, ‖φ z‖
  let B i := ∫ z, ‖fderiv ℝ φ z (EuclideanSpace.single i 1)‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hB (i : Fin n) : 0 ≤ B i := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨A + ∑ i, B i, by positivity, fun ε hε x ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := exists_inclusion_eq_mollifier_and_weakDeriv_eq hφ hc hε x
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
