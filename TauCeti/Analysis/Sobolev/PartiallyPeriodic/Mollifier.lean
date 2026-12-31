/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Average
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Friedrichs mollifiers on partially periodic Sobolev spaces

Let `Λ` be a discrete subgroup of `E = ℝⁿ`, of any rank, and `φ : E → ℝ` an integrable kernel. For
`ε : ℝ` the **Friedrichs mollifier** `J_ε` on `Hᵏ_Λ` is the Bochner integral of translates

`J_ε u = ∫ φ(y) τ_{-εy} u dy`, where `(τ_a u)(z) = u(z + a)`.

It is the kernel average `TauCeti.kernelAverageL` of the translations `y ↦ τ_{-εy}` against `φ`,
and the convolution `z ↦ ∫ φ(y) u(z - εy) dy` (`TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq`),
which for `ε > 0` is `φ_ε ⋆ u` with `φ_ε = ε⁻ⁿ φ(·/ε)`, by the substitution `w = εy`
(`TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq_convolution`). Since every
translation is an isometry of `Hᵏ_Λ` that commutes with the partial derivatives, `J_ε` is a bounded
operator on every `Hᵏ_Λ` commuting with them. The bounds and the convergence below follow from the
continuity of the translations and the bound on their increments, with no convolution inequality.

Mollifiers are the regularization of the energy method for symmetric hyperbolic systems: energy
identities are proved for `J_ε u` and passed to the limit `ε → 0`.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.mollify φ ε`: the mollifier `J_ε` with kernel `φ`, a continuous
  linear operator on `Hᵏ_Λ`, the kernel average of the translations
  (`TauCeti.PartiallyPeriodicSobolev.mollify_eq_kernelAverageL`). It vanishes when `φ` is not
  integrable.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.mollify_add`,
  `TauCeti.PartiallyPeriodicSobolev.mollify_smul`: `J_ε` is linear in the integrable kernel.
* `TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq`: `J_ε u` is the convolution
  `z ↦ ∫ φ(y) u(z - εy) dy`, and `TauCeti.PartiallyPeriodicSobolev.mollify_ae_eq_convolution`: for
  `ε > 0` it is the convolution `φ_ε ⋆ u` of Mathlib.
* `TauCeti.PartiallyPeriodicSobolev.norm_mollify_le`: `‖J_ε‖ ≤ ∫ |φ|`, and
  `TauCeti.PartiallyPeriodicSobolev.norm_mollify_apply_le`: for `φ ≥ 0` with `∫ φ = 1`, `J_ε` is a
  contraction of `Hᵏ_Λ`.
* `TauCeti.PartiallyPeriodicSobolev.weakDeriv_mollify`,
  `TauCeti.PartiallyPeriodicSobolev.inclusion_mollify`,
  `TauCeti.PartiallyPeriodicSobolev.translate_mollify`: `J_ε` commutes with the partial derivatives,
  the inclusions `Hᵏ_Λ ⊆ Hˡ_Λ` and the translations.
* `TauCeti.PartiallyPeriodicSobolev.tendsto_mollify_of_integral_eq_one`: for `∫ φ = 1`,
  `J_ε u → u` in `Hᵏ_Λ` as `ε → 0`.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_mollify_sub_le`: for `∫ φ = 1` with finite first
  moment `∫ ‖y‖ |φ(y)| dy < ∞` and `u ∈ Hᵏ⁺¹_Λ`,
  `‖J_ε u - u‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖u‖_{Hᵏ⁺¹_Λ}`, with `C` depending on `Λ` and `k`
  only.
* `TauCeti.PartiallyPeriodicSobolev.inner_mollify_left`,
  `TauCeti.PartiallyPeriodicSobolev.isSelfAdjoint_mollify`: for an even kernel, `J_ε` is
  self-adjoint on `Hᵏ_Λ`; for `k = 0` this is its symmetry for the `L²` pairing over a fundamental
  domain.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132–151.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Applied Mathematical Sciences 53, Springer, 1984, Ch. 2, §2.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped Convolution InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {φ : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The mollifier -/

/-- The **Friedrichs mollifier** `J_ε` with kernel `φ` on `Hᵏ_Λ`: the Bochner integral
`J_ε x = ∫ φ(y) τ_{-εy} x dy` of the translates `(τ_a x)(z) = x(z + a)`, that is, the kernel
average `TauCeti.kernelAverageL` of the translations `y ↦ τ_{-εy}` against `φ`. It is the
convolution `z ↦ ∫ φ(y) x(z - εy) dy` (`mollify_ae_eq`), which for `ε > 0` is `φ_ε ⋆ x` with
`φ_ε = ε⁻ⁿ φ(·/ε)` (`mollify_ae_eq_convolution`). For a kernel that is not integrable it is `0`
(`mollify_of_not_integrable`). -/
noncomputable def mollify (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k :=
  kernelAverageL φ volume (fun y ↦ translate (-(ε • y)))
    fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg

/-- The mollifier is the kernel average of the translations `y ↦ τ_{-εy}` against `φ`. -/
theorem mollify_eq_kernelAverageL (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) =
      kernelAverageL φ volume (fun y ↦ translate (-(ε • y)))
        fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg :=
  (rfl)

/-- The integrand `y ↦ φ(y) τ_{-εy} x` of the mollifier is integrable for an integrable kernel: the
case of `TauCeti.integrable_kernelAverageL_integrand` for the translations `y ↦ τ_{-εy}`. -/
theorem integrable_mollify_integrand (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    Integrable fun y ↦ φ y • translate (-(ε • y)) x :=
  integrable_kernelAverageL_integrand ℝ hφ _
    (fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg) x

/-- For an integrable kernel the mollifier is the integral of the translates weighted by the
kernel. -/
theorem mollify_apply (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    mollify φ ε x = ∫ y, φ y • translate (-(ε • y)) x :=
  kernelAverageL_apply hφ _ _ x

/-- The mollifier with a kernel that is not integrable is `0`. -/
theorem mollify_of_not_integrable (hφ : ¬Integrable φ) (ε : ℝ) :
    (mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = 0 :=
  kernelAverageL_of_not_integrable hφ _ _

/-! ### Linearity in the kernel -/

/-- The mollifier with the zero kernel is `0`. -/
@[simp]
theorem mollify_zero (ε : ℝ) :
    (mollify 0 ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = 0 :=
  kernelAverageL_zero _ _ _

/-- The mollifier is additive in the integrable kernel. -/
theorem mollify_add {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (ε : ℝ) :
    (mollify (φ + ψ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = mollify φ ε + mollify ψ ε :=
  kernelAverageL_add hφ hψ _ _

/-- The mollifier is homogeneous in the kernel. -/
@[simp]
theorem mollify_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollify (c • φ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = c • mollify φ ε :=
  ContinuousLinearMap.ext fun x ↦ kernelAverageL_smul_apply c φ _ _ _ x

/-- The mollifier with the negated kernel is the negated mollifier. -/
@[simp]
theorem mollify_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    (mollify (-φ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = -mollify φ ε :=
  kernelAverageL_neg φ _ _ _

/-- The mollifier turns differences of integrable kernels into differences of operators. -/
theorem mollify_sub {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ)
    (ε : ℝ) :
    (mollify (φ - ψ) ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) = mollify φ ε - mollify ψ ε :=
  kernelAverageL_sub hφ hψ _ _

/-- **The mollifier as a convolution**: `J_ε x` is the class of `z ↦ ∫ φ(y) x(z - εy) dy`. -/
theorem mollify_ae_eq (hφ : Integrable φ) (ε : ℝ) (x : sobolevSpace Λ k) :
    (mollify φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun z ↦ ∫ y, φ y * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - ε • y) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  set u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  have hint := integrable_mollify_integrand hφ ε x
  -- On a fundamental domain, restrict to `L²` there and integrate the representatives.
  have hrestrict : (mollify φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume.restrict F] fun z ↦ ∫ y, φ y * u (z - ε • y) := by
    rw [mollify_apply hφ]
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
Mathlib convolution `φ_ε ⋆ x` with `φ_ε = ε⁻ⁿ φ(·/ε)`. -/
theorem mollify_ae_eq_convolution (hφ : Integrable φ) {ε : ℝ} (hε : 0 < ε)
    (x : sobolevSpace Λ k) :
    (mollify φ ε x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      (fun w ↦ (ε ^ n)⁻¹ * φ (ε⁻¹ • w)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ⇑(x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  filter_upwards [mollify_ae_eq hφ ε x] with z hz
  set u := (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
  -- Substitute `w = ε • y`.
  have h := Measure.integral_comp_smul_of_nonneg volume (fun w ↦ φ (ε⁻¹ • w) * u (z - w)) ε
    (hR := hε.le)
  simp only [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, finrank_euclideanSpace_fin,
    smul_eq_mul] at h
  rw [hz, h, convolution_lsmul, ← integral_const_mul]
  simp only [smul_eq_mul, mul_assoc]

/-! ### Norm bounds -/

/-- The norm of the mollifier is at most the `L¹` norm of the kernel. -/
theorem norm_mollify_le (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    ‖(mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)‖ ≤ ∫ y, |φ y| :=
  norm_kernelAverageL_le _ _ _ _

/-- **The mollifier is a contraction** of `Hᵏ_Λ` for a nonnegative kernel of integral `1`. -/
theorem norm_mollify_apply_le (h0 : 0 ≤ φ) (h1 : ∫ y, φ y = 1) (ε : ℝ) (x : sobolevSpace Λ k) :
    ‖mollify φ ε x‖ ≤ ‖x‖ := by
  have habs : ∫ y, |φ y| = 1 := by simpa only [abs_of_nonneg (h0 _)] using h1
  simpa only [habs, one_mul] using
    (mollify φ ε).le_of_opNorm_le (norm_mollify_le φ ε) x

/-! ### Commutation -/

/-- A continuous linear map between partially periodic Sobolev spaces that commutes with the
translations commutes with the mollifiers. -/
theorem map_mollify {l : ℕ} (L : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ l)
    (hL : ∀ a x, L (translate a x) = translate a (L x)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : sobolevSpace Λ k) : L (mollify φ ε x) = mollify φ ε (L x) :=
  kernelAverageL_comm L φ volume _ _ _ _ (fun _ ↦ hL _) x

/-- The mollifiers commute with the partial derivatives. -/
theorem weakDeriv_mollify (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : sobolevSpace Λ (k + 1)) : weakDeriv i (mollify φ ε x) = mollify φ ε (weakDeriv i x) :=
  map_mollify _ (weakDeriv_translate i) φ ε x

/-- The mollifiers commute with the inclusions `Hᵏ_Λ ⊆ Hˡ_Λ`. -/
theorem inclusion_mollify {l : ℕ} (h : l ≤ k) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : sobolevSpace Λ k) : inclusion h (mollify φ ε x) = mollify φ ε (inclusion h x) :=
  map_mollify _ (inclusion_translate h) φ ε x

/-- The mollifiers commute with the translations. -/
theorem translate_mollify (a : EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : sobolevSpace Λ k) : translate a (mollify φ ε x) = mollify φ ε (translate a x) :=
  map_mollify ((translate a : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k) :
      sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k)
    (fun b y ↦ by simp [← translate_add, add_comm]) φ ε x

/-! ### Convergence -/

/-- The mollifiers of `x` tend to `(∫ φ) • x` as `ε → 0`. -/
theorem tendsto_mollify (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : sobolevSpace Λ k) :
    Tendsto (fun ε ↦ mollify φ ε x) (𝓝 0) (𝓝 ((∫ y, φ y) • x)) := by
  unfold mollify
  simpa only [neg_zero, translate_zero] using tendsto_kernelAverageL_comp_smul φ volume
    (fun a ↦ (translate (-a) : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k))
    (fun x ↦ (continuous_translate x).comp continuous_neg) x

/-- **Strong convergence of the mollifiers**: for a kernel of integral `1`, `J_ε x → x` in `Hᵏ_Λ` as
`ε → 0`. -/
theorem tendsto_mollify_of_integral_eq_one (h1 : ∫ y, φ y = 1) (x : sobolevSpace Λ k) :
    Tendsto (fun ε ↦ mollify φ ε x) (𝓝 0) (𝓝 x) := by
  simpa only [h1, one_smul] using tendsto_mollify φ x

variable (Λ k) in
/-- **The rate of convergence of the mollifiers**: for a kernel of integral `1` with finite first
moment and `x ∈ Hᵏ⁺¹_Λ`, `‖J_ε x - x‖_{Hᵏ_Λ} ≤ C (∫ ‖y‖ |φ(y)| dy) |ε| ‖x‖_{Hᵏ⁺¹_Λ}`, with a
constant `C` that depends on `Λ` and `k` only. -/
theorem exists_norm_mollify_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ∫ y, φ y = 1 →
      Integrable (fun y ↦ ‖y‖ * φ y) → ∀ (ε : ℝ) (x : sobolevSpace Λ (k + 1)),
        ‖mollify φ ε (inclusion k.le_succ x) - inclusion k.le_succ x‖ ≤
          C * (∫ y, ‖y‖ * |φ y|) * |ε| * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_translate_sub_le k Λ
  refine ⟨C, hC0, fun φ h1 hm ε x ↦ ?_⟩
  have hφ : Integrable φ := .of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  set w := inclusion k.le_succ x
  -- Since `∫ φ = 1`, `J_ε w - w` is the integral of the weighted increments `τ_{-εy} w - w`.
  have hw : mollify φ ε w - w = ∫ y, φ y • (translate (-(ε • y)) w - w) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_mollify_integrand hφ ε w) (hφ.smul_const w), integral_smul_const,
      h1, one_smul, mollify_apply hφ]
  rw [hw]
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

/-! ### Symmetry -/

/-- **Symmetry of the mollifiers**: for an even kernel, `⟪J_ε x, y⟫ = ⟪x, J_ε y⟫` in `Hᵏ_Λ`. -/
theorem inner_mollify_left (hφ : ∀ y, φ (-y) = φ y) (ε : ℝ) (x y : sobolevSpace Λ k) :
    ⟪mollify φ ε x, y⟫_ℝ = ⟪x, mollify φ ε y⟫_ℝ := by
  simpa only [mollify_eq_kernelAverageL, hφ] using inner_kernelAverageL_left φ volume
    (fun y ↦ (translate (-(ε • y)) : sobolevSpace Λ k ≃ₗᵢ[ℝ] sobolevSpace Λ k))
    (fun x ↦ (continuous_translate x).comp (continuous_const_smul ε).neg) (fun t u v ↦ by
      rw [LinearIsometryEquiv.inner_map_eq_flip, translate_symm, smul_neg, neg_neg]) x y

/-- For an even kernel the mollifier is self-adjoint on `Hᵏ_Λ`. -/
theorem isSelfAdjoint_mollify (hφ : ∀ y, φ (-y) = φ y) (ε : ℝ) :
    IsSelfAdjoint (mollify φ ε : sobolevSpace Λ k →L[ℝ] sobolevSpace Λ k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (inner_mollify_left hφ ε)

end TauCeti.PartiallyPeriodicSobolev
