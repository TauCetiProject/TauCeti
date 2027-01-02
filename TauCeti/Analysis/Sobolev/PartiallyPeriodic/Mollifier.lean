/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
public import TauCeti.MeasureTheory.Integral.KernelAverage
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Friedrichs mollifiers on partially periodic Sobolev spaces

Let `Λ` be a discrete subgroup of `E = ℝⁿ`, of any rank, and `φ : E → ℝ` an integrable kernel. For
`ε : ℝ` the **Friedrichs mollifier** `J_ε` on `Hᵏ_Λ` is the Bochner integral of translates

`J_ε u = ∫ φ(y) τ_{-εy} u dy`, where `(τ_a u)(z) = u(z + a)`.

It is the kernel average `TauCeti.kernelAverageL` of the translations `y ↦ τ_{-εy}` against `φ`,
and the convolution `z ↦ ∫ φ(y) u(z - εy) dy`, which for `ε > 0` is `φ_ε ⋆ u` with
`φ_ε = ε⁻ⁿ φ(·/ε)` on the covering space. Since every translation is an isometry of `Hᵏ_Λ` that
commutes with the partial derivatives, `J_ε` is a bounded operator on every `Hᵏ_Λ` commuting with
them. The bounds and the convergence below follow from the continuity of the translations and the
bound on their increments, with no convolution inequality. A smooth compactly supported kernel
gains Sobolev derivatives.

Mollifiers are the regularization of the energy method for symmetric hyperbolic systems: energy
identities are proved for `J_ε u` and passed to the limit `ε → 0`.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.mollifier φ ε`: the mollifier `J_ε` with kernel `φ`, a
  continuous linear operator on `Hᵏ_Λ`. It vanishes when `φ` is not integrable.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.mollifier_add`,
  `TauCeti.PartiallyPeriodicSobolev.mollifier_smul`: `J_ε` is linear in the integrable kernel.
* `TauCeti.PartiallyPeriodicSobolev.mollifier_ae_eq`: `J_ε u` is the convolution
  `z ↦ ∫ φ(y) u(z - εy) dy`, and
  `TauCeti.PartiallyPeriodicSobolev.mollifier_ae_eq_convolution`: for `ε > 0` it is the
  convolution `φ_ε ⋆ u` of Mathlib.
* `TauCeti.PartiallyPeriodicSobolev.norm_mollifier_le`: `‖J_ε‖ ≤ ∫ |φ|`, and
  `TauCeti.PartiallyPeriodicSobolev.norm_mollifier_le_one`: for `φ ≥ 0` with `∫ φ = 1`, `J_ε` is a
  contraction of `Hᵏ_Λ`.
* `TauCeti.PartiallyPeriodicSobolev.weakDeriv_mollifier`,
  `TauCeti.PartiallyPeriodicSobolev.inclusion_mollifier`,
  `TauCeti.PartiallyPeriodicSobolev.translate_mollifier`: `J_ε` commutes with the partial
  derivatives, the inclusions `Hᵏ_Λ ⊆ Hˡ_Λ` and the translations.
* `TauCeti.PartiallyPeriodicSobolev.isSymmetric_mollifier`,
  `TauCeti.PartiallyPeriodicSobolev.isSelfAdjoint_mollifier`: for an almost everywhere even kernel,
  `J_ε` is self-adjoint on `Hᵏ_Λ`; for `k = 0` this is its symmetry for the `L²` pairing over a
  fundamental domain.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_mollifier`: `J_ε u → (∫ φ) • u` in `Hᵏ_Λ` as `ε → 0`.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_mollifier_sub_le`: for a kernel with finite first
  moment and `u ∈ Hᵏ⁺¹_Λ`,
  `‖J_ε u - (∫ φ) • u‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖u‖_{Hᵏ⁺¹_Λ}`, with `C` depending on `Λ`
  and `k` only.
* `TauCeti.PartiallyPeriodicSobolev.exists_inclusion_eq_mollifier`: for `ε > 0` a compactly
  supported `Cˡ` kernel gains `l` derivatives, and
  `TauCeti.PartiallyPeriodicSobolev.exists_inclusion_eq_mollifier_and_norm_le`: one derivative is
  gained with a bound of order `1 + ε⁻¹`.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132–151.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Applied Mathematical Sciences 53, Springer, 1984, Ch. 2, §2.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}

/-! ### The mollifier -/

/-- The **Friedrichs mollifier** `J_ε` with kernel `φ` on `Hᵏ_Λ`: the Bochner integral
`J_ε x = ∫ φ(y) τ_{-εy} x dy` of the translates `(τ_a x)(z) = x(z + a)`, that is, the kernel
average `TauCeti.kernelAverageL` of the translations `y ↦ τ_{-εy}` against `φ`. It is the
convolution `z ↦ ∫ φ(y) x(z - εy) dy` (`mollifier_ae_eq`), which for `ε > 0` is `φ_ε ⋆ x` with
`φ_ε = ε⁻ⁿ φ(·/ε)` (`mollifier_ae_eq_convolution`). For a kernel that is not integrable it is `0`
(`mollifier_of_not_integrable`). -/
noncomputable def mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k :=
  kernelAverageL φ volume (fun y ↦ translate (-(ε • y)))
    fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg

/-- The mollifier is the kernel average of the translations `y ↦ τ_{-εy}` against `φ`. -/
theorem mollifier_eq_kernelAverageL (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) =
      kernelAverageL φ volume (fun y ↦ translate (-(ε • y)))
        fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg :=
  (rfl)

/-- The integrand `y ↦ φ(y) τ_{-εy} x` of the mollifier is integrable for an integrable kernel: the
case of `TauCeti.integrable_kernelAverageL_integrand` for the translations `y ↦ τ_{-εy}`. -/
theorem integrable_smul_translate (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    Integrable fun y ↦ φ y • translate (-(ε • y)) x :=
  integrable_kernelAverageL_integrand ℝ hφ _
    (fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg) x

/-- For an integrable kernel the mollifier is the integral of the translates weighted by the
kernel. -/
theorem mollifier_apply (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    mollifier φ ε x = ∫ y, φ y • translate (-(ε • y)) x :=
  kernelAverageL_apply hφ _ _ x

/-- The mollifier with a kernel that is not integrable is `0`. -/
theorem mollifier_of_not_integrable (hφ : ¬Integrable φ) (ε : ℝ) :
    (mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = 0 :=
  kernelAverageL_of_not_integrable hφ _ _

/-! ### Linearity in the kernel -/

/-- The mollifier with the zero kernel is `0`. -/
@[simp]
theorem mollifier_zero_left (ε : ℝ) :
    (mollifier 0 ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = 0 :=
  kernelAverageL_zero _ _ _

/-- The mollifier is additive in the integrable kernel. -/
theorem mollifier_add {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (ε : ℝ) :
    (mollifier (φ + ψ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) =
      mollifier φ ε + mollifier ψ ε :=
  kernelAverageL_add hφ hψ _ _

/-- The mollifier is homogeneous in the kernel. -/
@[simp]
theorem mollifier_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollifier (c • φ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = c • mollifier φ ε :=
  ContinuousLinearMap.ext fun x ↦ kernelAverageL_smul_apply c φ _ _ _ x

/-- The mollifier with the negated kernel is the negated mollifier. -/
@[simp]
theorem mollifier_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollifier (-φ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = -mollifier φ ε :=
  kernelAverageL_neg φ _ _ _

/-- The mollifier turns differences of integrable kernels into differences of operators. -/
theorem mollifier_sub {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (ε : ℝ) :
    (mollifier (φ - ψ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) =
      mollifier φ ε - mollifier ψ ε :=
  kernelAverageL_sub hφ hψ _ _

/-- At scale zero the mollifier acts by the mass of its kernel. -/
@[simp]
theorem mollifier_zero_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : sobolevSpace Λ k) :
    mollifier φ 0 x = (∫ z, φ z) • x := by
  by_cases hφ : Integrable φ
  · simp only [mollifier_apply hφ, zero_smul, neg_zero, translate_zero, integral_smul_const]
  · rw [mollifier_of_not_integrable hφ, integral_undef hφ, zero_smul, zero_apply]

/-! ### The mollifier as a convolution -/

/-- **The mollifier as a convolution**: `J_ε x` is the class of `z ↦ ∫ φ(y) x(z - εy) dy`. -/
theorem mollifier_ae_eq (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    (mollifier φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun z ↦ ∫ y, φ y * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - ε • y) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  set u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  have hint := integrable_smul_translate hφ ε x
  -- On a fundamental domain, restrict to `L²` there and integrate the representatives.
  have hrestrict : (mollifier φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume.restrict F] fun z ↦ ∫ y, φ y * u (z - ε • y) := by
    rw [mollifier_apply hφ]
    have h := toLpRestrict_ae_eq hF (∫ y, φ y • translate (-(ε • y)) x)
    rw [← (toLpRestrict hF).integral_comp_comm hint] at h
    refine h.symm.trans (((toLpRestrict hF).integrable_comp hint).coeFn_integral_Lp ?_ ?_)
    · exact hφ.aestronglyMeasurable.comp_fst.mul (u.stronglyMeasurable.comp_measurable
        (measurable_snd.sub (measurable_fst.const_smul ε))).aestronglyMeasurable
    · refine .of_forall fun y ↦ ?_
      filter_upwards [toLpRestrict_ae_eq hF (φ y • translate (-(ε • y)) x),
        ae_restrict_of_ae (AEEqFun.coeFn_smul (φ y)
          (translate (-(ε • y)) x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)),
        ae_restrict_of_ae (translate_ae_eq (-(ε • y)) x)] with z h₁ h₂ h₃
      rw [h₁, Submodule.coe_smul, h₂, Pi.smul_apply, h₃, smul_eq_mul, ← sub_eq_add_neg]
  -- Both sides are almost everywhere periodic, so they agree almost everywhere.
  refine hF.ae_eq_of_ae_eq_restrict (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic _ ha)
    (Λ.forall_vadd_ae_eq_iff (f := fun z ↦ ∫ y, φ y * u (z - ε • y)) |>.2 fun a ha ↦ ?_)
    hrestrict
  have hu := u.stronglyMeasurable.measurable
  have hS : MeasurableSet {w | u (w + a) = u w} :=
    measurableSet_eq_fun (hu.comp (measurable_add_const a)) hu
  have h : ∀ᵐ z, ∀ᵐ y, u (z - ε • y + a) = u (z - ε • y) := by
    rw [Measure.ae_ae_comm (hS.preimage (measurable_fst.sub (measurable_snd.const_smul ε)))]
    exact .of_forall fun y ↦
      (measurePreserving_sub_right volume (ε • y)).quasiMeasurePreserving.ae (ae_periodic x ha)
  filter_upwards [h] with z hz
  refine integral_congr_ae ?_
  filter_upwards [hz] with y hy
  rw [add_sub_right_comm, hy]

/-- **The mollifier as a convolution with the rescaled kernel**: for `ε > 0`, `J_ε x` is the
Mathlib convolution `φ_ε ⋆ x` with the mass-preserving dilation `φ_ε = ε⁻ⁿ φ(·/ε)`. -/
theorem mollifier_ae_eq_convolution (hφ : Integrable φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    (mollifier φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      (fun z ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • z)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) :=
  (mollifier_ae_eq hφ ε x).trans <| .of_forall fun z ↦ by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      (convolution_dilation_eq_integral (μ := volume) hε φ
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z).symm

/-! ### Norm bounds -/

/-- The operator norm of the mollifier is bounded by the kernel's `L¹` norm. -/
theorem norm_mollifier_le (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    ‖(mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)‖ ≤ ∫ z, ‖φ z‖ :=
  norm_kernelAverageL_le _ _ _ _

/-- A nonnegative kernel of mass one defines a contraction on `Hᵏ_Λ`. -/
theorem norm_mollifier_le_one (hφ₀ : 0 ≤ᵐ[volume] φ) (hφ₁ : ∫ z, φ z = 1) (ε : ℝ) :
    ‖(mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)‖ ≤ 1 := by
  refine (norm_mollifier_le φ ε).trans_eq ?_
  rw [integral_congr_ae (hφ₀.mono fun _ hz ↦ Real.norm_of_nonneg hz), hφ₁]

/-- **The mollifier is a contraction** of `Hᵏ_Λ` for a nonnegative kernel of mass one: the
pointwise form of `norm_mollifier_le_one`. -/
theorem norm_mollifier_apply_le (hφ₀ : 0 ≤ᵐ[volume] φ) (hφ₁ : ∫ z, φ z = 1) (ε : ℝ)
    (x : sobolevSpace Λ k) : ‖mollifier φ ε x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (mollifier φ ε).le_of_opNorm_le (norm_mollifier_le_one hφ₀ hφ₁ ε) x

/-! ### Commutation -/

/-- A continuous linear map between mixed Sobolev spaces that commutes with translations
also commutes with mollification. -/
theorem continuousLinearMap_mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ l)
    (hcomm : ∀ a y, A (translate a y) = translate a (A y)) (x : sobolevSpace Λ k) :
    A (mollifier φ ε x) = mollifier φ ε (A x) :=
  kernelAverageL_comm A φ volume _ _ _ _ (fun _ ↦ hcomm _) x

/-- Mollification commutes with the inclusion into a lower Sobolev order. -/
@[simp]
theorem inclusion_mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ) (h : l ≤ k)
    (x : sobolevSpace Λ k) : inclusion h (mollifier φ ε x) = mollifier φ ε (inclusion h x) :=
  continuousLinearMap_mollifier φ (inclusion h) (inclusion_translate h) x

/-- Mollification commutes with weak partial derivatives. -/
@[simp]
theorem weakDeriv_mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : sobolevSpace Λ (k + 1)) :
    weakDeriv i (mollifier φ ε x) = mollifier φ ε (weakDeriv i x) :=
  continuousLinearMap_mollifier φ (weakDeriv i) (weakDeriv_translate i) x

/-- Mollification commutes with translation in the mixed Sobolev space. -/
@[simp]
theorem translate_mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (x : sobolevSpace Λ k) : translate a (mollifier φ ε x) = mollifier φ ε (translate a x) := by
  refine continuousLinearMap_mollifier φ
    (translate a).toContinuousLinearEquiv.toContinuousLinearMap (fun b y ↦ ?_) x
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← translate_add, add_comm a b]

/-! ### Symmetry -/

/-- An almost everywhere even kernel defines a symmetric mollifier for the mixed Sobolev
inner product. -/
theorem isSymmetric_mollifier (heven : ∀ᵐ z ∂volume, φ (-z) = φ z) (ε : ℝ) :
    (mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k).toLinearMap.IsSymmetric := by
  intro x y
  have h := inner_kernelAverageL_left φ volume
    (fun y ↦ (translate (-(ε • y)) : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k))
    (fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg) (fun t u v ↦ by
      rw [LinearIsometryEquiv.inner_map_eq_flip, translate_symm, smul_neg, neg_neg]) x y
  rwa [kernelAverageL_congr_ae heven] at h

/-- For an almost everywhere even kernel the mollifier is self-adjoint on `Hᵏ_Λ`. -/
theorem isSelfAdjoint_mollifier (heven : ∀ᵐ z ∂volume, φ (-z) = φ z) (ε : ℝ) :
    IsSelfAdjoint (mollifier φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_mollifier heven ε)

/-! ### Convergence -/

/-- As the scale tends to zero, mollification converges strongly to multiplication by the
kernel's mass. -/
theorem tendsto_mollifier (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : sobolevSpace Λ k) :
    Tendsto (fun ε : ℝ ↦ mollifier φ ε x) (𝓝 0) (𝓝 ((∫ z, φ z) • x)) := by
  unfold mollifier
  simpa only [neg_zero, translate_zero] using tendsto_kernelAverageL_comp_smul φ volume
    (fun a ↦ (translate (-a) : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k))
    (fun x ↦ (continuous_translate x).comp continuous_neg) x

/-- **Strong convergence of the mollifiers**: for a kernel of mass one, `J_ε x → x` in `Hᵏ_Λ` as
`ε → 0`. -/
theorem tendsto_mollifier_of_integral_eq_one (hφ₁ : ∫ z, φ z = 1) (x : sobolevSpace Λ k) :
    Tendsto (fun ε : ℝ ↦ mollifier φ ε x) (𝓝 0) (𝓝 x) := by
  simpa only [hφ₁, one_smul] using tendsto_mollifier φ x

variable (Λ k) in
/-- **The rate of convergence of the mollifiers**: for a kernel with finite first moment and
`x ∈ Hᵏ⁺¹_Λ`, `‖J_ε x - (∫ φ) • x‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖x‖_{Hᵏ⁺¹_Λ}`, with a
constant `C` that depends on `Λ` and `k` only. For a kernel of mass one the left-hand side is
`‖J_ε x - x‖_{Hᵏ_Λ}`. -/
theorem exists_norm_mollifier_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Integrable (fun y ↦ ‖y‖ * φ y) →
      ∀ (ε : ℝ) (x : sobolevSpace Λ (k + 1)),
        ‖mollifier φ ε (inclusion k.le_succ x) - (∫ y, φ y) • inclusion k.le_succ x‖ ≤
          C * (∫ y, ‖y‖ * |φ y|) * |ε| * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_translate_sub_le k Λ
  refine ⟨C, hC0, fun φ hm ε x ↦ ?_⟩
  by_cases hφ : Integrable φ
  swap
  · rw [mollifier_of_not_integrable hφ, integral_undef hφ, zero_smul, zero_apply, sub_zero,
      norm_zero]
    positivity
  set w := inclusion k.le_succ x
  -- `J_ε w - (∫ φ) • w` is the integral of the weighted increments `τ_{-εy} w - w`.
  rw [mollifier_apply hφ, ← integral_smul_const,
    ← integral_sub (integrable_smul_translate hφ ε w) (hφ.smul_const w)]
  simp only [← smul_sub]
  refine (norm_integral_le_of_norm_le (hm.norm.const_mul (C * |ε| * ‖x‖))
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_norm, Real.norm_eq_abs]
    calc |φ y| * ‖translate (-(ε • y)) w - w‖ ≤ |φ y| * (C * ‖-(ε • y)‖ * ‖x‖) := by
          gcongr
          exact hC _ x
      _ = C * |ε| * ‖x‖ * (‖y‖ * |φ y|) := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
          ring
  · simp only [norm_mul, Real.norm_eq_abs, abs_norm, integral_const_mul]
    ring

/-! ### Gain of derivatives -/

private theorem hasWeakLineDerivOn_mollifier {v : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    HasWeakLineDerivOn volume ⊤
      (mollifier φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      ((ε⁻¹ • mollifier (fun z ↦ fderiv ℝ φ z v) ε x : sobolevSpace Λ k) :
        EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) v := by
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
  have h₀ := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  refine (hweak.congr_ae (ae_restrict_of_ae (mollifier_ae_eq_convolution h₀ hε x).symm)
    ).congr_ae_deriv (ae_restrict_of_ae ?_)
  have h₁ := integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hφ hc v
  filter_upwards [mollifier_ae_eq_convolution h₁ hε x,
    AEEqFun.coeFn_smul ε⁻¹ (mollifier (fun z ↦ fderiv ℝ φ z v) ε x).val] with z h1 h2
  rw [hcψ.fderiv_convolution_left_apply L hψ hu z v, hkernel, smul_convolution,
    Submodule.coe_smul, h2]
  simp only [Pi.smul_apply, h1, χ, L, u]

/-- A compactly supported `C¹` kernel gains one Sobolev derivative at positive scales.
The weak derivatives of the lift are determined by differentiating the kernel. -/
theorem exists_inclusion_eq_mollifier_and_weakDeriv_eq (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hε : 0 < ε) (x : sobolevSpace Λ k) :
    ∃ y : sobolevSpace Λ (k + 1), inclusion k.le_succ y = mollifier φ ε x ∧
      ∀ i : Fin n, weakDeriv i y =
        ε⁻¹ • mollifier (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) ε x := by
  obtain ⟨y, hy, hd⟩ := exists_inclusion_eq_and_weakDeriv_eq
    (mollifier φ ε (inclusion (Nat.zero_le k) x))
    (fun i ↦ ε⁻¹ • mollifier (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) ε x)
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
      mollifier φ ε x := by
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
      (inclusion (Nat.zero_le k) (mollifier φ ε x))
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
        inclusion k.le_succ y = mollifier φ ε x ∧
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
