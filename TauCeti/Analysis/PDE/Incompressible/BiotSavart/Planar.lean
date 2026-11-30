/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Law
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The planar Biot–Savart law

In an oriented Euclidean plane with quarter turn `J = o.rightAngleRotation`, let
`K x = J x / (2π ‖x‖²)` be the Biot–Savart kernel (`Orientation.biotSavartKernel`). The scalar
vorticity `∂₁u₂ - ∂₂u₁` of a velocity field `u` is the divergence of `-J u`, so a field `u` has
vorticity `ω` in the sense of distributions when `-J u` has weak divergence `ω`. No weak
derivative of `u` is needed for this.

For every integrable vorticity `ω`, the velocity `ω ⋆ K` is solenoidal with vorticity `ω`.
Conversely, a solenoidal field `u ∈ Lᵖ`, `1 ≤ p < ∞`, with vorticity `ω` is almost everywhere equal
to `ω ⋆ K`.

## Main results

* `Orientation.isSolenoidalOn_convolution_biotSavartKernel`: `ω ⋆ K` is solenoidal.
* `Orientation.hasWeakDivergenceOn_neg_rightAngleRotation_convolution_biotSavartKernel`:
  `ω ⋆ K` has vorticity `ω`.
* `Orientation.ae_eq_convolution_biotSavartKernel_iff`: **the planar Biot–Savart law**.
* `Orientation.hasWeakDivergenceOn_neg_rightAngleRotation`: a field with weak derivative `U` has
  vorticity `-trace (J U)`. This is how the law applies to Sobolev fields.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.1.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace

namespace Orientation

open TauCeti

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))

local notation "J" => o.rightAngleRotation

/-- The Biot–Savart kernel is the divergence kernel of the plane turned by a right angle. -/
theorem biotSavartKernel_eq_rightAngleRotation_divergenceKernel (x : E) :
    o.biotSavartKernel x = J (divergenceKernel volume x) := by
  have hfin : finrank ℝ E = 2 := Fact.out
  rw [o.biotSavartKernel_apply, divergenceKernel_apply, map_smul, map_smul, smul_smul, hfin,
    volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one, Real.rpow_neg (norm_nonneg x)]
  norm_num [mul_comm]

/-- The velocity `ω ⋆ K` is the convolution `ω ⋆ G` with the divergence kernel, turned by a right
angle. -/
theorem convolution_biotSavartKernel_apply (ω : E → ℝ) (x : E) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x = J ((ω ⋆[lsmul ℝ ℝ] divergenceKernel volume) x) := by
  simp only [convolution_lsmul, o.biotSavartKernel_eq_rightAngleRotation_divergenceKernel]
  rw [← LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp

variable {ω : E → ℝ} {u : E → E}

/-- **The Biot–Savart velocity `ω ⋆ K` of an integrable vorticity `ω` is solenoidal.** -/
theorem isSolenoidalOn_convolution_biotSavartKernel (hω : Integrable ω) :
    IsSolenoidalOn volume ⊤ (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) := by
  set g := ω ⋆[lsmul ℝ ℝ] divergenceKernel volume
  have hg : LocallyIntegrable g := hω.locallyIntegrable_convolution_divergenceKernel _
  have hK : ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel = fun x ↦ J (g x) :=
    funext (o.convolution_biotSavartKernel_apply ω)
  refine isSolenoidalOn_iff.2 ⟨?_, fun φ ↦ ?_⟩
  · rw [hK]
    exact (J : E →L[ℝ] E).locallyIntegrableOn_comp (hg.locallyIntegrableOn _)
  have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have hint (v w : E) : Integrable (fun x ↦ fderiv ℝ φ x v * ⟪g x, w⟫_ℝ) :=
    (hg.inner_const (𝕜 := ℝ) w).integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have hpt (x : E) : ⟪J (g x), ∇ (φ : E → ℝ) x⟫_ℝ =
      fderiv ℝ φ x (J e) * ⟪g x, e⟫_ℝ - fderiv ℝ φ x e * ⟪g x, J e⟫_ℝ := by
    have h := o.areaForm_mul_areaForm e (J e) (g x) (∇ (φ : E → ℝ) x)
    rw [← o.inner_rightAngleRotation_left e, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, he, one_pow, one_mul, ← o.inner_rightAngleRotation_left] at h
    rw [h, inner_gradient_right, inner_gradient_right, conj_trivial, conj_trivial,
      real_inner_comm (g x), real_inner_comm (g x)]
    ring
  simp only [hK, hpt]
  rw [integral_sub (hint _ _) (hint _ _),
    hω.integral_fderiv_mul_inner_convolution_divergenceKernel_comm hφ φ.hasCompactSupport,
    sub_self]

/-- **The Biot–Savart velocity `ω ⋆ K` of an integrable vorticity `ω` has vorticity `ω`**: the
divergence of `-J (ω ⋆ K)`, which is the scalar vorticity of `ω ⋆ K`, is `ω`. -/
theorem hasWeakDivergenceOn_neg_rightAngleRotation_convolution_biotSavartKernel
    (hω : Integrable ω) :
    HasWeakDivergenceOn volume ⊤
      (fun x ↦ -J ((ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) ω := by
  have hfin : finrank ℝ E = 2 := Fact.out
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa only [o.convolution_biotSavartKernel_apply, rightAngleRotation_rightAngleRotation,
    neg_neg] using hω.hasWeakDivergenceOn_convolution_divergenceKernel (μ := volume)

/-- **The planar Biot–Savart law.** Let `ω` be integrable and `u ∈ Lᵖ` with `1 ≤ p < ∞`. Then
`u = ω ⋆ K` almost everywhere if and only if `u` is solenoidal with scalar vorticity `ω`, that
is, `-J u` has weak divergence `ω`. For a field with a weak derivative, the vorticity is given by
`Orientation.hasWeakDivergenceOn_neg_rightAngleRotation`. -/
theorem ae_eq_convolution_biotSavartKernel_iff {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hup : MemLp u p) (hω : Integrable ω) :
    u =ᵐ[volume] ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel ↔
      IsSolenoidalOn volume ⊤ u ∧ HasWeakDivergenceOn volume ⊤ (fun x ↦ -J (u x)) ω := by
  refine ⟨fun h ↦ ⟨(o.isSolenoidalOn_convolution_biotSavartKernel hω).congr_ae
    (ae_restrict_of_ae h.symm),
    (o.hasWeakDivergenceOn_neg_rightAngleRotation_convolution_biotSavartKernel hω).congr_ae
      (ae_restrict_of_ae (h.symm.mono fun x hx ↦ by simp only [hx])) .rfl⟩, fun ⟨hu, hcurl⟩ ↦ ?_⟩
  have hA : Integrable (fun x ↦ ω x • (J : E →L[ℝ] E)) := hω.smul_const _
  have h := hu.ae_eq_convolution_divergenceKernel hp hp' hup hA fun φ a b ↦ ?_
  · refine h.trans (ae_of_all _ fun x ↦ ?_)
    simp [convolution_def, o.biotSavartKernel_eq_rightAngleRotation_divergenceKernel]
  have hpt (x : E) : fderiv ℝ φ x b * ⟪u x, a⟫_ℝ - fderiv ℝ φ x a * ⟪u x, b⟫_ℝ =
      ⟪J a, b⟫_ℝ * ⟪J (u x), ∇ (φ : E → ℝ) x⟫_ℝ := by
    rw [o.inner_rightAngleRotation_left, o.inner_rightAngleRotation_left,
      o.areaForm_mul_areaForm, inner_gradient_right, inner_gradient_right, conj_trivial,
      conj_trivial, real_inner_comm (u x), real_inner_comm (u x)]
    ring
  have hφω := hcurl.integral_inner_gradient_eq_neg_integral_mul φ
  simp only [inner_neg_left, integral_neg, neg_inj] at hφω
  simp only [hpt, integral_const_mul, hφω]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [real_inner_smul_left]
  ring

/-- The scalar vorticity of a planar field with a weak derivative `U` is `-trace (J U)`, the weak
form of `Orientation.scalarVorticity`. -/
theorem hasWeakDivergenceOn_neg_rightAngleRotation
    {Ω : Opens E} {U : E → E →L[ℝ] E} (hu : HasWeakFDerivOn volume Ω u U) :
    HasWeakDivergenceOn volume Ω (fun x ↦ -J (u x))
      (fun x ↦ -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L U x : E →L[ℝ] E)) := by
  simpa using (hu.clm_comp (-(J : E →L[ℝ] E))).hasWeakDivergenceOn

end Orientation
