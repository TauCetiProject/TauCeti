/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.PDE.Incompressible.EulerHsSolution
public import TauCeti.Analysis.PDE.Incompressible.Vorticity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Helicity of the Euler equations in three dimensions

In `ℝ³` the vorticity tensor `Ω = ∇u - (∇u)†` of a velocity field `u` is the cross product with
the *vorticity vector* `ω = curl u`: `Ω v = ω × v`. As in Cauchy's vorticity formula
(`TauCeti.IsFlowOn.eq_fderiv_apply_of_vorticity_eq`), the vorticity vector is given by this
identity rather than by a separate definition; it is `ω = ∑ⱼ eⱼ × ∂ⱼu` in the standard basis
(`TauCeti.eq_sum_euclideanCrossProduct_of_vorticity_eq`).

The *helicity* of `u` is `∫ ⟪u, ω⟫`. This file proves that the helicity of an `Hˢ` solution of
the Euler equations on `ℝ³` (`TauCeti.IsEulerHsSolution`, `s > 5 / 2`) is conserved
(`TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`).

Two facts about the curl underlie the proof.

* The curl is symmetric for the `L²` pairing: `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫` whenever the products
  of `U`, `V` and their derivatives are integrable
  (`TauCeti.integral_inner_eq_integral_inner_of_vorticity_eq`). Each of the three terms of
  `⟪U, ∑ⱼ eⱼ × ∂ⱼV⟫` is integrated by parts in the direction `eⱼ`.
* The curl is weakly divergence-free: `ω` is solenoidal for every `C¹` field `u`
  (`TauCeti.isSolenoidalOn_of_vorticity_eq`). This is the symmetry above against a test gradient
  `∇φ`, whose curl vanishes because the Hessian of `φ` is symmetric
  (`TauCeti.vorticity_gradient`).

For an `Hˢ` solution the velocity `t ↦ u t` is differentiable in `L²` and the vorticity
`t ↦ ω t` is continuous in `L²`. By the symmetry of the curl, the difference quotient of the
helicity between `t` and `τ` is `⟪(u τ - u t) / (τ - t), ω τ + ω t⟫`, so the helicity has
derivative `2 ∫ ⟪∂ₜu, ω⟫`. With `∂ₜu = -((u·∇)u + ∇p)` and `(u·∇)u = ω × u + ∇(‖u‖² / 2)`, the
integrand is `-⟪∇(p + ‖u‖² / 2), ω⟫`, since `ω × u` is orthogonal to `ω`. The field
`∇(p + ‖u‖² / 2)` is a square integrable gradient and `ω` is solenoidal and square integrable, so
the integral vanishes (`TauCeti.IsSolenoidalOn.integral_inner_eq_zero_of_hasWeakFDerivOn`). The
divergence-free condition on `u` is not used.

## Main results

* `TauCeti.integral_inner_eq_integral_inner_of_vorticity_eq`: `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫`.
* `TauCeti.isSolenoidalOn_of_vorticity_eq`: `div curl u = 0` weakly, for `u` of class `C¹`.
* `TauCeti.IsEulerHsSolution.memLp_two_of_vorticity_eq`: the vorticity of an `Hˢ` solution is
  square integrable, so its helicity density is integrable
  (`TauCeti.IsEulerHsSolution.integrable_inner_of_vorticity_eq`).
* `TauCeti.IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`: **conservation of helicity**.

## References

* H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid Mech. 35 (1969),
  117–129 (helicity and its conservation).
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 1 (vorticity, the identity `(u·∇)u = ω × u + ∇(‖u‖² / 2)` and conserved
  quantities).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Module Set Filter Topology WithLp
open scoped BesselPotentialSpace Gradient InnerProductSpace

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### The vorticity vector -/

/-- **The vorticity vector is the curl.** If the vorticity tensor of `u` at `x` is the cross
product with `ω`, then `ω = ∑ⱼ eⱼ × ∂ⱼu(x)` in the standard basis `(eⱼ)` of `ℝ³`. -/
theorem eq_sum_euclideanCrossProduct_of_vorticity_eq {u : ℝ³ → ℝ³} {x ω : ℝ³}
    (hω : ∀ v, vorticity u x v = euclideanCrossProduct ω v) :
    ω = ∑ j, euclideanCrossProduct (EuclideanSpace.single j 1)
      (fderiv ℝ u x (EuclideanSpace.single j 1)) := by
  refine euclideanCrossProduct_injective (LinearMap.ext fun v ↦ ?_)
  rw [← hω, vorticity_eq_fderiv_sub_adjoint, sub_adjoint_apply_eq_euclideanCrossProduct_sum]

/-- The vorticity vector of a `C¹` field is continuous. -/
theorem continuous_of_vorticity_eq {u ω : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u)
    (hω : ∀ x v, vorticity u x v = euclideanCrossProduct (ω x) v) : Continuous ω := by
  rw [show ω = _ from funext fun x ↦ eq_sum_euclideanCrossProduct_of_vorticity_eq (hω x)]
  exact continuous_finsetSum _ fun j _ ↦ (LinearMap.continuous_of_finiteDimensional _).comp
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)

variable {μ : Measure ℝ³} [μ.IsAddHaarMeasure]

/-- **The curl is symmetric.** Let `U` and `V` be differentiable fields on `ℝ³` with vorticity
vectors `ωU = curl U` and `ωV = curl V`. If `‖U‖ ‖V‖`, `‖U‖ ‖∇V‖` and `‖∇U‖ ‖V‖` are integrable,
then `∫ ⟪U, curl V⟫ = ∫ ⟪curl U, V⟫`. -/
theorem integral_inner_eq_integral_inner_of_vorticity_eq {U V ωU ωV : ℝ³ → ℝ³}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hωU : ∀ x v, vorticity U x v = euclideanCrossProduct (ωU x) v)
    (hωV : ∀ x v, vorticity V x v = euclideanCrossProduct (ωV x) v)
    (hUV : Integrable (fun x ↦ ‖U x‖ * ‖V x‖) μ)
    (hUV' : Integrable (fun x ↦ ‖U x‖ * ‖fderiv ℝ V x‖) μ)
    (hU'V : Integrable (fun x ↦ ‖fderiv ℝ U x‖ * ‖V x‖) μ) :
    ∫ x, ⟪U x, ωV x⟫_ℝ ∂μ = ∫ x, ⟪ωU x, V x⟫_ℝ ∂μ := by
  set e : Fin 3 → ℝ³ := fun j ↦ EuclideanSpace.single j 1
  -- The bilinear form `(f, g) ↦ ⟪f, eⱼ × g⟫`.
  let B (j : Fin 3) : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (.id ℝ ℝ³)
    (LinearMap.toContinuousLinearMap (euclideanCrossProduct (e j)))
  have hB (j : Fin 3) (f g : ℝ³) : B j f g = ⟪f, euclideanCrossProduct (e j) g⟫_ℝ := by
    simp [B]
  -- Each pairing is integrable: it is bounded by `‖B j‖` times one of the integrable products.
  have hbound {f g : ℝ³ → ℝ³} {h : ℝ³ → ℝ} (hf : AEStronglyMeasurable f μ)
      (hg : AEStronglyMeasurable g μ) (hh : Integrable h μ) (hle : ∀ x, ‖f x‖ * ‖g x‖ ≤ h x)
      (j : Fin 3) : Integrable (fun x ↦ B j (f x) (g x)) μ := by
    refine (hh.const_mul ‖B j‖).mono' ((B j).continuous₂.comp_aestronglyMeasurable₂ hf hg)
      (.of_forall fun x ↦ ?_)
    exact ((B j).le_opNorm₂ _ _).trans (by rw [mul_assoc]; gcongr; exact hle x)
  have hdir {W : ℝ³ → ℝ³} (j : Fin 3) (x : ℝ³) : ‖fderiv ℝ W x (e j)‖ ≤ ‖fderiv ℝ W x‖ :=
    ((fderiv ℝ W x).le_opNorm _).trans (by simp [e])
  have hdirm {W : ℝ³ → ℝ³} (j : Fin 3) : AEStronglyMeasurable (fun x ↦ fderiv ℝ W x (e j)) μ :=
    ((measurable_fderiv ℝ W).apply_continuousLinearMap _).aestronglyMeasurable
  have hUm : AEStronglyMeasurable U μ := hU.continuous.aestronglyMeasurable
  have hVm : AEStronglyMeasurable V μ := hV.continuous.aestronglyMeasurable
  have h₀ (j : Fin 3) := hbound hUm hVm hUV (fun _ ↦ le_rfl) j
  have h₁ (j : Fin 3) := hbound hUm (hdirm (W := V) j) hUV'
    (fun x ↦ mul_le_mul_of_nonneg_left (hdir j x) (norm_nonneg _)) j
  have h₂ (j : Fin 3) := hbound (hdirm (W := U) j) hVm hU'V
    (fun x ↦ mul_le_mul_of_nonneg_right (hdir j x) (norm_nonneg _)) j
  -- Both integrands are sums of the pairings over the standard basis.
  have hpt₁ (x : ℝ³) : ⟪U x, ωV x⟫_ℝ = ∑ j, B j (U x) (fderiv ℝ V x (e j)) := by
    simp [eq_sum_euclideanCrossProduct_of_vorticity_eq (hωV x), inner_sum, hB, e]
  have hpt₂ (x : ℝ³) : ⟪ωU x, V x⟫_ℝ = ∑ j, -B j (fderiv ℝ U x (e j)) (V x) := by
    rw [eq_sum_euclideanCrossProduct_of_vorticity_eq (hωU x), sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB, inner_euclideanCrossProduct_left]
  simp_rw [hpt₁, hpt₂]
  rw [integral_finsetSum _ fun j _ ↦ h₁ j,
    integral_finsetSum (f := fun j x ↦ -B j (fderiv ℝ U x (e j)) (V x)) _ fun j _ ↦ (h₂ j).neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_neg]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (h₂ j) (h₁ j) (h₀ j)
    (fun x _ ↦ hU x) (fun x _ ↦ hV x)

/-- **The curl is divergence-free.** The vorticity vector `ω = curl u` of a `C¹` field `u` on `ℝ³`
is solenoidal: `∫ ⟪ω, ∇φ⟫ = 0` for every test function `φ`. -/
theorem isSolenoidalOn_of_vorticity_eq {u ω : ℝ³ → ℝ³} (hu : ContDiff ℝ 1 u)
    (hω : ∀ x v, vorticity u x v = euclideanCrossProduct (ω x) v) : IsSolenoidalOn μ ⊤ ω := by
  refine isSolenoidalOn_iff.2
    ⟨(continuous_of_vorticity_eq hu hω).locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  -- Pair `ω` with the curl-free field `∇φ`, which has compact support.
  have hg : ContDiff ℝ 1 (∇ (φ : ℝ³ → ℝ)) := φ.contDiff.gradient_right (by simp)
  have hcs : HasCompactSupport (∇ (φ : ℝ³ → ℝ)) := φ.hasCompactSupport.gradient
  have hD := (hg.continuous_fderiv one_ne_zero).norm
  have hDu := (hu.continuous_fderiv one_ne_zero).norm
  have h := integral_inner_eq_integral_inner_of_vorticity_eq (μ := μ) (ωU := 0)
    (hg.differentiable one_ne_zero) (hu.differentiable one_ne_zero)
    (fun x v ↦ by simp [vorticity_gradient (φ.contDiff.contDiffAt.of_le (by simp))]) hω
    ((hg.continuous.norm.mul hu.continuous.norm).integrable_of_hasCompactSupport
      hcs.norm.mul_right)
    ((hg.continuous.norm.mul hDu).integrable_of_hasCompactSupport hcs.norm.mul_right)
    ((hD.mul hu.continuous.norm).integrable_of_hasCompactSupport (hcs.fderiv ℝ).norm.mul_right)
  simpa [real_inner_comm] using h

/-! ### Velocity and vorticity of an element of `Hˢ` as `L²` functions -/

section Hs

open BesselPotentialSpace

local notation "ℂ³" => WithLp 2 (Complexification ℝ³)

/-- The real part of the `L²` function of an element of `H^r`, `r ≥ 0`. -/
private def reLp {r : ℝ} (hr : 0 ≤ r) : H^{r}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  (complexificationReCLM ℝ³).compLpL 2 volume ∘L (inclusionLp (p := 2) hr).restrictScalars ℝ

variable {s : ℝ}

/-- `H^{s-1} ⊆ L²` for `s > 5 / 2`. -/
private theorem sub_one_nonneg (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) : 0 ≤ s - 1 :=
  nonneg_of_finrank_lt_two_mul (E := ℝ³) (by linarith)

/-- The real part of the directional derivative `∂ᵥ : H^s → H^{s-1}`, as an `L²` function. -/
private def lineDerivLp (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) (v : ℝ³) :
    H^{s}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  reLp (sub_one_nonneg hs) ∘L
    ((lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).restrictScalars ℝ ∘L
      (BesselPotentialSpace.inclusion (sub_add_cancel s 1).le).restrictScalars ℝ)

/-- The curl `∑ⱼ eⱼ × ∂ⱼ`, from `H^s` to `L²`. -/
private def curlLp (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s) :
    H^{s}(ℝ³, ℂ³) →L[ℝ] Lp ℝ³ 2 (volume : Measure ℝ³) :=
  ∑ j, (LinearMap.toContinuousLinearMap
    (euclideanCrossProduct (EuclideanSpace.single j 1))).compLpL 2 volume ∘L
      lineDerivLp hs (EuclideanSpace.single j 1)

private theorem reLp_inclusion {r : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (w : H^{s}(ℝ³, ℂ³)) :
    reLp hr (BesselPotentialSpace.inclusion h w) = reLp (hr.trans h) w := by
  simp [reLp, inclusionLp_inclusion]

variable {w : H^{s}(ℝ³, ℂ³)} {U ω : ℝ³ → ℝ³}

/-- The real field `U` represented by `w` is the `L²` function `reLp w`. -/
private theorem reLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) < 2 * s)
    (hw : ∀ x, toZeroAtInfty hs w x = complexificationOfRealₗᵢ ℝ³ (U x)) :
    reLp (nonneg_of_finrank_lt_two_mul hs) w =ᵐ[volume] U := by
  filter_upwards [(complexificationReCLM ℝ³).coeFn_compLpL (μ := volume) (p := 2)
    (inclusionLp (nonneg_of_finrank_lt_two_mul hs) w),
    coeFn_inclusionLp_ae_eq_complexificationOfReal hs hw] with x h₁ h₂
  simp only [reLp, ContinuousLinearMap.comp_apply, coe_restrictScalars']
  rw [h₁, h₂, complexificationReCLM_complexificationOfRealₗᵢ]

/-- The directional derivative of the real `C¹` field `U` represented by `w ∈ Hˢ`, `s > 5 / 2`, is
the `L²` function `lineDerivLp v w`. -/
private theorem lineDerivLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x)) (v : ℝ³) :
    lineDerivLp hs v w =ᵐ[volume] fun x ↦ fderiv ℝ U x v := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hU1 : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw
  set L := (complexificationOfRealₗᵢ ℝ³).toContinuousLinearMap
  have hf : ContDiff ℝ 1 fun x ↦ L (U x) := L.contDiff.comp hU1
  have hu : ⇑(inclusionLp (by linarith [sub_one_nonneg hs])
      (BesselPotentialSpace.inclusion (sub_add_cancel s 1).le w)) =ᵐ[volume]
      fun x ↦ L (U x) := by
    rw [inclusionLp_inclusion]
    exact coeFn_inclusionLp_ae_eq_complexificationOfReal hs₀ hw
  filter_upwards [(complexificationReCLM ℝ³).coeFn_compLpL (μ := volume) (p := 2)
    (inclusionLp (sub_one_nonneg hs)
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v
        (BesselPotentialSpace.inclusion (sub_add_cancel s 1).le w))),
    coeFn_inclusionLp_lineDerivCLM_ae_eq_fderiv ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (sub_one_nonneg hs) hf hu v] with x h₁ h₂
  simp only [lineDerivLp, reLp, ContinuousLinearMap.comp_apply, coe_restrictScalars']
  have hD : fderiv ℝ (fun x ↦ L (U x)) x = L ∘L fderiv ℝ U x :=
    (L.hasFDerivAt.comp x ((hU1.differentiable one_ne_zero) x).hasFDerivAt).fderiv
  rw [h₁, h₂, hD]
  simp [L]

/-- The vorticity vector `ω` of the real field `U` represented by `w ∈ Hˢ`, `s > 5 / 2`, is the
`L²` function `curlLp w`. -/
private theorem curlLp_ae_eq (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) :
    curlLp hs w =ᵐ[volume] ω := by
  set e : Fin 3 → ℝ³ := fun j ↦ EuclideanSpace.single j 1
  set C : Fin 3 → ℝ³ →L[ℝ] ℝ³ := fun j ↦
    LinearMap.toContinuousLinearMap (euclideanCrossProduct (e j))
  have hterm : ∀ᵐ x ∂volume, ∀ j, (C j).compLpL 2 volume (lineDerivLp hs (e j) w) x =
      euclideanCrossProduct (e j) (fderiv ℝ U x (e j)) := by
    refine ae_all_iff.2 fun j ↦ ?_
    filter_upwards [(C j).coeFn_compLpL (lineDerivLp hs (e j) w),
      lineDerivLp_ae_eq hs hw (e j)] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  have hsum : curlLp hs w = ∑ j, (C j).compLpL 2 volume (lineDerivLp hs (e j) w) := by
    simp [curlLp, C, e]
  filter_upwards [hterm, hsum ▸ Lp.coeFn_finsetSum Finset.univ
    fun j ↦ (C j).compLpL 2 volume (lineDerivLp hs (e j) w)] with x h₁ h₂
  rw [h₂, Finset.sum_apply, eq_sum_euclideanCrossProduct_of_vorticity_eq (hω x)]
  exact Finset.sum_congr rfl fun j _ ↦ h₁ j

/-- The gradient of the real `C¹` field represented by `w ∈ Hˢ`, `s > 5 / 2`, is square
integrable. -/
private theorem memLp_fderiv (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x)) :
    MemLp (fderiv ℝ U) 2 volume := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdir (j : Fin 3) : MemLp (fun x ↦ ‖fderiv ℝ U x (b j)‖) 2 volume :=
    ((Lp.memLp _).ae_eq (lineDerivLp_ae_eq hs hw (b j))).norm
  refine (memLp_finsetSum Finset.univ fun j _ ↦ hdir j).of_le
    (measurable_fderiv ℝ U).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact (fderiv ℝ U x).opNorm_le_sum_norm_apply_orthonormalBasis b

/-- **The curl is symmetric on `Hˢ`.** For real fields `U₁` and `U₂` represented by elements
`w₁` and `w₂` of `Hˢ`, `s > 5 / 2`, `⟪U₁, curl U₂⟫ = ⟪curl U₁, U₂⟫` in `L²`. -/
private theorem inner_reLp_curlLp_comm (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    {w₁ w₂ : H^{s}(ℝ³, ℂ³)} {U₁ U₂ ω₁ ω₂ : ℝ³ → ℝ³}
    (hw₁ : ∀ x, toZeroAtInfty (by linarith) w₁ x = complexificationOfRealₗᵢ ℝ³ (U₁ x))
    (hw₂ : ∀ x, toZeroAtInfty (by linarith) w₂ x = complexificationOfRealₗᵢ ℝ³ (U₂ x))
    (hω₁ : ∀ x v, vorticity U₁ x v = euclideanCrossProduct (ω₁ x) v)
    (hω₂ : ∀ x v, vorticity U₂ x v = euclideanCrossProduct (ω₂ x) v) :
    ⟪reLp (by linarith [sub_one_nonneg hs]) w₁, curlLp hs w₂⟫_ℝ =
      ⟪curlLp hs w₁, reLp (by linarith [sub_one_nonneg hs]) w₂⟫_ℝ := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hU (U : ℝ³ → ℝ³) {w : H^{s}(ℝ³, ℂ³)}
      (hw : ∀ x, toZeroAtInfty hs₀ w x = complexificationOfRealₗᵢ ℝ³ (U x)) :
      Differentiable ℝ U ∧ MemLp U 2 volume ∧ MemLp (fun x ↦ ‖fderiv ℝ U x‖) 2 volume :=
    ⟨(contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (k := 1) (by push_cast; linarith)
      hw).differentiable one_ne_zero, memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₀ hw,
      (memLp_fderiv hs hw).norm⟩
  obtain ⟨hd₁, h₁, h₁'⟩ := hU U₁ hw₁
  obtain ⟨hd₂, h₂, h₂'⟩ := hU U₂ hw₂
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪reLp _ w₁ x, curlLp hs w₂ x⟫_ℝ = ∫ x, ⟪U₁ x, ω₂ x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [reLp_ae_eq hs₀ hw₁, curlLp_ae_eq hs hw₂ hω₂] with x h h'
        rw [h, h']
    _ = ∫ x, ⟪ω₁ x, U₂ x⟫_ℝ :=
        integral_inner_eq_integral_inner_of_vorticity_eq hd₁ hd₂ hω₁ hω₂
          (h₁.norm.integrable_mul h₂.norm) (h₁.norm.integrable_mul h₂')
          (h₁'.integrable_mul h₂.norm)
    _ = ∫ x, ⟪curlLp hs w₁ x, reLp _ w₂ x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [reLp_ae_eq hs₀ hw₂, curlLp_ae_eq hs hw₁ hω₁] with x h h'
        rw [h, h']

/-- **The helicity flux of the Euler nonlinearity vanishes.** Let `U` be a bounded `C¹` field on
`ℝ³` with square integrable vorticity vector `ω`, and let `q` be differentiable with
`A = (U·∇)U + ∇q` continuous and square integrable. Then `∫ ⟪A, ω⟫ = 0`: since
`(U·∇)U = ω × U + ∇(‖U‖² / 2)`, the field `A - ω × U` is the square integrable gradient of
`q + ‖U‖² / 2`, which is orthogonal to the solenoidal field `ω`, and `ω × U` is orthogonal to `ω`
pointwise. -/
private theorem integral_inner_fderiv_apply_add_gradient_eq_zero {U ω : ℝ³ → ℝ³} {q : ℝ³ → ℝ}
    {M : ℝ} (hU1 : ContDiff ℝ 1 U) (hUM : ∀ x, ‖U x‖ ≤ M)
    (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) (hω2 : MemLp ω 2 volume)
    (hq : Differentiable ℝ q) (hAc : Continuous fun x ↦ fderiv ℝ U x (U x) + ∇ q x)
    (hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume) :
    ∫ x, ⟪fderiv ℝ U x (U x) + ∇ q x, ω x⟫_ℝ = 0 := by
  -- `ω × U` is continuous and square integrable.
  let T : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ euclideanCrossProduct)
  have hT (a v : ℝ³) : T a v = euclideanCrossProduct a v := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  have hcross : Continuous fun x ↦ euclideanCrossProduct (ω x) (U x) := by
    simp_rw [← hT]
    exact T.continuous₂.comp ((continuous_of_vorticity_eq hU1 hω).prodMk hU1.continuous)
  -- `G = A - ω × U` is the gradient of `q + ‖U‖² / 2`.
  set G : ℝ³ → ℝ³ := fun x ↦ fderiv ℝ U x (U x) + ∇ q x - euclideanCrossProduct (ω x) (U x)
  have hG2 : MemLp G 2 volume := hA2.sub (hω2.of_le_mul hcross.aestronglyMeasurable
    (.of_forall fun x ↦ (norm_euclideanCrossProduct_le _ _).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hUM x) (norm_nonneg _))))
  have hQ (x : ℝ³) : HasFDerivAt (fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2) (innerSL ℝ (G x)) x := by
    have h := (hq x).hasFDerivAt.add
      ((hU1.differentiable one_ne_zero x).hasFDerivAt.norm_sq.const_mul 2⁻¹)
    convert h using 1
    ext v
    have hωU := hω x (U x)
    rw [vorticity_eq_fderiv_sub_adjoint, sub_apply] at hωU
    simp only [G, ← hωU, innerSL_apply_apply, add_apply, ← inner_gradient_left]
    simp [inner_add_left, adjoint_inner_left]
  have hfd : fderiv ℝ (fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2) = fun x ↦ innerSL ℝ (G x) :=
    funext fun x ↦ (hQ x).fderiv
  have hQ1 : ContDiff ℝ 1 fun y ↦ q y + 2⁻¹ * ‖U y‖ ^ 2 := contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hQ x).differentiableAt, hfd ▸ (innerSL ℝ).continuous.comp (hAc.sub hcross)⟩
  -- A square integrable gradient is orthogonal to the solenoidal field `ω`.
  have horth : ∫ x, ⟪ω x, G x⟫_ℝ = 0 :=
    (isSolenoidalOn_of_vorticity_eq hU1 hω).integral_inner_eq_zero_of_hasWeakFDerivOn
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hω2
      (hfd ▸ hQ1.contDiffOn.hasWeakFDerivOn_fderiv) hG2
  rw [← horth]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [G, inner_sub_right, inner_self_euclideanCrossProduct, sub_zero, real_inner_comm]

/-- **The helicity flux vanishes at one time.** Let `w ∈ Hˢ`, `s > 5 / 2`, represent the real
field `U`, with vorticity vector `ω`, and let `w' ∈ H^{s-1}` represent `-((U·∇)U + ∇q)`. Then
`⟪w', curl U⟫ = 0` in `L²`. -/
private theorem inner_reLp_curlLp_eq_zero (hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s)
    {w' : H^{s - 1}(ℝ³, ℂ³)} {q : ℝ³ → ℝ}
    (hw : ∀ x, toZeroAtInfty (by linarith) w x = complexificationOfRealₗᵢ ℝ³ (U x))
    (hw' : ∀ x, toZeroAtInfty (by linarith) w' x =
      complexificationOfRealₗᵢ ℝ³ (-(fderiv ℝ U x (U x) + ∇ q x)))
    (hq : Differentiable ℝ q) (hω : ∀ x v, vorticity U x v = euclideanCrossProduct (ω x) v) :
    ⟪reLp (sub_one_nonneg hs) w', curlLp hs w⟫_ℝ = 0 := by
  have hs₀ : (finrank ℝ ℝ³ : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ ℝ³ : ℝ) < 2 * (s - 1) := by linarith
  -- `-A = -((U·∇)U + ∇q)` is the real part of the continuous representative of `w'`.
  have hA (x : ℝ³) : fderiv ℝ U x (U x) + ∇ q x =
      -complexificationReCLM ℝ³ (toZeroAtInfty hs₁ w' x) := by
    rw [hw', complexificationReCLM_complexificationOfRealₗᵢ, neg_neg]
  have hA2 : MemLp (fun x ↦ fderiv ℝ U x (U x) + ∇ q x) 2 volume :=
    (memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs₁ hw').neg.congr_norm
      (by simp_rw [hA]; exact ((complexificationReCLM ℝ³).continuous.comp
        (toZeroAtInfty hs₁ w').continuous).neg.aestronglyMeasurable) (.of_forall fun _ ↦ by simp)
  have hUM (x : ℝ³) : ‖U x‖ ≤ ‖toZeroAtInfty hs₀ w‖ := by
    simpa [hw] using ZeroAtInftyContinuousMap.norm_coe_le_norm (toZeroAtInfty hs₀ w) x
  have h := integral_inner_fderiv_apply_add_gradient_eq_zero (q := q)
    (contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs₀ (by push_cast; linarith) hw)
    hUM hω ((Lp.memLp _).ae_eq (curlLp_ae_eq hs hw hω)) hq
    (by simp_rw [hA]; exact ((complexificationReCLM ℝ³).continuous.comp
      (toZeroAtInfty hs₁ w').continuous).neg) hA2
  rw [L2.inner_def, ← neg_eq_zero, ← h, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [reLp_ae_eq hs₁ hw', curlLp_ae_eq hs hw hω] with x h₁ h₂
  rw [h₁, h₂, inner_neg_left, neg_neg]

end Hs

/-! ### Conservation of helicity -/

namespace IsEulerHsSolution

variable {s : ℝ} {hs : (finrank ℝ ℝ³ : ℝ) / 2 + 1 < s} {a b t : ℝ} {u : ℝ → ℝ³ → ℝ³}
  {p : ℝ → ℝ³ → ℝ}

/-- The vorticity vector of an `Hˢ` solution of the Euler equations on `ℝ³` is square integrable
at every time. -/
theorem memLp_two_of_vorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    {ω : ℝ³ → ℝ³} (hω : ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω x) v) :
    MemLp ω 2 volume := by
  obtain ⟨w, -, -, -, -, hu, -⟩ := h.exists_hasDerivWithinAt
  exact (Lp.memLp _).ae_eq (curlLp_ae_eq hs (hu t ht) hω)

/-- The helicity density `⟪u, ω⟫` of an `Hˢ` solution of the Euler equations on `ℝ³` is integrable
at every time. -/
theorem integrable_inner_of_vorticity_eq (h : IsEulerHsSolution hs a b u p) (ht : t ∈ Icc a b)
    {ω : ℝ³ → ℝ³} (hω : ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω x) v) :
    Integrable (fun x ↦ ⟪u t x, ω x⟫_ℝ) volume :=
  (h.memLp_two ht).integrable_inner (h.memLp_two_of_vorticity_eq ht hω)

/-- **Conservation of helicity.** The helicity `∫ ⟪u, ω⟫` of an `Hˢ` solution of the Euler
equations on `ℝ³`, with vorticity vector `ω t = curl (u t)`, is constant in time:
`∫ ⟪u t, ω t⟫ = ∫ ⟪u a, ω a⟫` for `t ∈ [a, b]`. -/
theorem integral_inner_eq_of_vorticity_eq (h : IsEulerHsSolution hs a b u p)
    {ω : ℝ → ℝ³ → ℝ³}
    (hω : ∀ t ∈ Icc a b, ∀ x v, vorticity (u t) x v = euclideanCrossProduct (ω t x) v)
    (ht : t ∈ Icc a b) : ∫ x, ⟪u t x, ω t x⟫_ℝ = ∫ x, ⟪u a x, ω a x⟫_ℝ := by
  obtain ⟨w, w', hw, -, hd, hu, heq⟩ := h.exists_hasDerivWithinAt
  have h0 : (0 : ℝ) ≤ s := by linarith [sub_one_nonneg hs]
  -- The velocity and the vorticity as paths in `L²`, and the helicity as their pairing.
  set P : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³) := fun τ ↦ reLp h0 (w τ)
  set W : ℝ → Lp ℝ³ 2 (volume : Measure ℝ³) := fun τ ↦ curlLp hs (w τ)
  set H : ℝ → ℝ := fun τ ↦ ⟪P τ, W τ⟫_ℝ
  have hH (τ : ℝ) (hτ : τ ∈ Icc a b) : ∫ x, ⟪u τ x, ω τ x⟫_ℝ = H τ := by
    simp only [H, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [reLp_ae_eq (by linarith) (hu τ hτ), curlLp_ae_eq hs (hu τ hτ) (hω τ hτ)]
      with x h₁ h₂
    rw [h₁, h₂]
  -- By the symmetry of the curl, the slope of `H` is `⟪slope P, W σ + W τ⟫`, which tends to
  -- `2 ⟪∂ₜu, ω⟫ = 0`.
  have hderiv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivWithinAt H 0 (Icc a b) τ := by
    have hP : HasDerivWithinAt P (reLp (sub_one_nonneg hs) (w' τ)) (Icc a b) τ := by
      simpa [Function.comp_def, reLp_inclusion, P] using
        (reLp (sub_one_nonneg hs)).hasFDerivAt.comp_hasDerivWithinAt τ (hd τ hτ)
    have hW : Tendsto W (𝓝[Icc a b \ {τ}] τ) (𝓝 (W τ)) :=
      (((curlLp hs).continuous.tendsto _).comp (hw τ hτ)).mono_left
        (nhdsWithin_mono _ sdiff_subset)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hP ⊢
    have key : Tendsto (fun σ ↦ ⟪slope P τ σ, W σ + W τ⟫_ℝ) (𝓝[Icc a b \ {τ}] τ)
        (𝓝 ⟪reLp (sub_one_nonneg hs) (w' τ), W τ + W τ⟫_ℝ) :=
      hP.inner (hW.add tendsto_const_nhds)
    rw [inner_add_right, inner_reLp_curlLp_eq_zero hs (hu τ hτ) (heq τ hτ)
      (h.differentiable τ hτ) (hω τ hτ), add_zero] at key
    refine key.congr' (eventually_nhdsWithin_of_forall fun σ hσ ↦ ?_)
    rw [slope_def_module, slope_def_module, smul_eq_mul, real_inner_smul_left, inner_sub_left,
      inner_add_right, inner_add_right, inner_reLp_curlLp_comm hs (hu σ hσ.1) (hu τ hτ)
        (hω σ hσ.1) (hω τ hτ), real_inner_comm (W σ) (P τ)]
    ring
  have hconst := constant_of_has_deriv_right_zero (fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ)) t ht
  rw [hH t ht, hH a (left_mem_Icc.2 (ht.1.trans ht.2)), hconst]

end IsEulerHsSolution

end TauCeti
