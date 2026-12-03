/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Analysis.PDE.Incompressible.LambOseen
import TauCeti.Analysis.Complex.Pompeiu.Radial
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# The velocity of a radial vorticity

In an oriented Euclidean plane `E` with quarter turn `J` and Biot–Savart kernel
`K x = J x / (2π ‖x‖²)`, let `ω` be a radial vorticity (`Function.IsRadial`): `ω y` depends only
on `‖y‖`. Then its
velocity `u = ω ⋆ K` is tangential and turns each circle about the origin at the speed fixed by the
vorticity it encloses:

`u x = (∫_{‖y‖ < ‖x‖} ω y dy) K x = (1 / (2π ‖x‖²)) (∫_{‖y‖ < ‖x‖} ω y dy) J x`

(`Orientation.convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul`). The vorticity
outside the circle through `x` does not contribute, and the vorticity inside acts as a point vortex
at the origin of the same total circulation. For `ω ≥ 0` the flow is counterclockwise.

Consequently:

* `Orientation.convolution_biotSavartKernel_eq_circularFlow`: `u` is the circular flow
  (`Orientation.circularFlow`) with angular velocity profile
  `ρ(s) = (2π s)⁻¹ ∫_{‖y‖ < √s} ω`.
* `Orientation.isFlowOn_convolution_biotSavartKernel`: the flow of `u` rotates each circle
  `‖x‖ = r` rigidly, at angular velocity `(2π r²)⁻¹ ∫_{‖y‖ < r} ω`. Different circles turn at
  different speeds, but each is carried to itself, and with it the values of `ω` on it.
* `Orientation.convolution_biotSavartKernel_eq_lambOseenVelocity`: for the vorticity `Γ K_τ`, a
  multiple of the heat kernel, `u` is the Lamb–Oseen vortex `Orientation.lambOseenVelocity`.

The formula is the Biot–Savart law turned into Newton's theorem for the planar Cauchy kernel
(`TauCeti.integral_sub_inv_smul_eq_inv_smul_setIntegral_ball`): in a complex coordinate in which
`J` is multiplication by `I`, the kernel is `K v = (I / 2π) conj (v⁻¹)`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press
  (2002), §2.2.1 (radial vorticity and circular flows).
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap MeasureTheory Metric Module Set Real
open scoped Convolution

namespace Orientation

open TauCeti

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))

local notation "J" => o.rightAngleRotation

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart kernel is `K v = f⁻¹ ((I / 2π) conj ((f v)⁻¹))`. -/
private theorem biotSavartKernel_eq_symm_conj_inv {f : E ≃ₗᵢ[ℝ] ℂ}
    (hf : ∀ v, f (J v) = Complex.I * f v) (v : E) :
    o.biotSavartKernel v = f.symm ((Complex.I / (2 * π)) * conj (f v)⁻¹) := by
  apply f.injective
  rw [LinearIsometryEquiv.apply_symm_apply, biotSavartKernel_apply, map_smul, hf,
    ← f.norm_map v, Complex.real_smul]
  rcases eq_or_ne (f v) 0 with h | h
  · simp [h]
  rw [map_inv₀, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart integrand at `x` is the image of the Cauchy integrand `ω y • (f x - f y)⁻¹` under a
real-linear isomorphism, so one is integrable when the other is. -/
private theorem integrable_smul_inv_sub {f : E ≃ₗᵢ[ℝ] ℂ} (hf : ∀ v, f (J v) = Complex.I * f v)
    {ω : E → ℝ} {x : E} (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    Integrable fun y ↦ ω y • (f x - f y)⁻¹ := by
  -- `Ψ` inverts `c ↦ f⁻¹ ((I / 2π) conj c)`, which carries the Cauchy kernel to `K`.
  let Ψ : E →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    ((-(2 * π) * Complex.I) • (f.toContinuousLinearEquiv : E →L[ℝ] ℂ))
  have hΨ (v : E) : Ψ (o.biotSavartKernel v) = (f v)⁻¹ := by
    simp only [Ψ, o.biotSavartKernel_eq_symm_conj_inv hf, coe_comp, FunLike.coe_smul,
      Function.comp_apply, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
      Complex.conjCLE_apply, smul_eq_mul, map_mul, Complex.conj_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_div₀, map_ofNat]
    field_simp
    simp [neg_div]
  refine (Ψ.integrable_comp hx.integrable).congr (ae_of_all _ fun y ↦ ?_)
  simp only [lsmul_apply, map_smul, hΨ, map_sub]

/-- In a complex coordinate `f` in which the quarter turn is multiplication by `I`, the
Biot–Savart velocity is `(ω ⋆ K) x = f⁻¹ ((I / 2π) conj (∫ ω y • (f x - f y)⁻¹ dy))`. -/
private theorem convolution_biotSavartKernel_apply_eq_symm_conj {f : E ≃ₗᵢ[ℝ] ℂ}
    (hf : ∀ v, f (J v) = Complex.I * f v) {ω : E → ℝ} {x : E}
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      f.symm ((Complex.I / (2 * π)) * conj (∫ y, ω y • (f x - f y)⁻¹)) := by
  let Φ : ℂ →L[ℝ] E := (f.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E).comp
    ((Complex.I / (2 * π)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
  have hΦ (v : E) : o.biotSavartKernel v = Φ (f v)⁻¹ := by
    simp [Φ, o.biotSavartKernel_eq_symm_conj_inv hf]
  calc (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x
      = ∫ y, Φ (ω y • (f x - f y)⁻¹) := by
        simp only [convolution_lsmul, hΦ, map_sub, map_smul]
    _ = Φ (∫ y, ω y • (f x - f y)⁻¹) := Φ.integral_comp_comm (o.integrable_smul_inv_sub hf hx)
    _ = _ := by simp [Φ]

/-- **The velocity of a radial vorticity.** If `ω` is radial and the Biot–Savart
integral converges at `x`, then the velocity at `x` is the Biot–Savart kernel at `x` times the
total vorticity in the disc `‖y‖ < ‖x‖`:

`(ω ⋆ K) x = (∫_{‖y‖ < ‖x‖} ω y dy) K x`. -/
theorem convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul {ω : E → ℝ}
    (hω : ω.IsRadial) {x : E}
    (hx : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x = (∫ y in ball 0 ‖x‖, ω y) • o.biotSavartKernel x := by
  -- A complex coordinate `f` in which `J` is multiplication by `I`.
  let b := o.finOrthonormalBasis two_pos (Fact.out : finrank ℝ E = 2)
  let f : E ≃ₗᵢ[ℝ] ℂ := (Complex.isometryOfOrthonormal b).symm
  have hf : ∀ v, f (J v) = Complex.I * f v := o.rightAngleRotation_map_complex f (by
    rw [← o.finOrthonormalBasis_orientation two_pos Fact.out]
    exact Complex.map_isometryOfOrthonormal_symm_orientation b)
  -- The vorticity in the complex coordinate is radial, so Newton's theorem applies.
  let g : ℂ → ℂ := fun z ↦ (ω (f.symm z) : ℂ)
  have hg : g.IsRadial := (Function.isRadial_def g).2 fun {z w} h ↦ by
    have h' : ‖f.symm z‖ = ‖f.symm w‖ := by simpa using h
    simp only [g, (Function.isRadial_def ω).1 hω h']
  have hgf : (fun y ↦ ω y • (f x - f y)⁻¹) = (fun z ↦ (f x - z)⁻¹ • g z) ∘ f := by
    funext y
    simp [g, Complex.real_smul, mul_comm]
  have hmp := f.measurePreserving
  have hemb := f.toHomeomorph.measurableEmbedding
  have hint : Integrable fun z ↦ (f x - z)⁻¹ • g z := by
    rw [← hmp.integrable_comp_emb hemb, ← hgf]
    exact o.integrable_smul_inv_sub hf hx
  have hcx : ∫ y, ω y • (f x - f y)⁻¹ = ∫ z, (f x - z)⁻¹ • g z := by
    rw [hgf]
    exact hmp.integral_comp hemb fun z ↦ (f x - z)⁻¹ • g z
  have hball : ∫ z in ball 0 ‖f x‖, g z = ((∫ y in ball 0 ‖x‖, ω y : ℝ) : ℂ) := by
    rw [f.norm_map, integral_complex_ofReal, ← f.symm.measurePreserving.setIntegral_preimage_emb
      f.symm.toHomeomorph.measurableEmbedding, LinearIsometryEquiv.preimage_ball,
      LinearIsometryEquiv.symm_symm, map_zero]
  rw [o.convolution_biotSavartKernel_apply_eq_symm_conj hf hx, hcx,
    integral_sub_inv_smul_eq_inv_smul_setIntegral_ball hg hint, hball,
    o.biotSavartKernel_eq_symm_conj_inv hf, ← map_smul]
  congr 1
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.real_smul]
  ring

/-- **A radial vorticity drives a circular flow.** If `ω` is radial and the Biot–Savart integral
converges everywhere, then the velocity `ω ⋆ K` is the circular flow
`x ↦ ρ(‖x‖²) J x` with angular velocity profile `ρ(s) = (2π s)⁻¹ ∫_{‖y‖ < √s} ω y dy`. -/
theorem convolution_biotSavartKernel_eq_circularFlow {ω : E → ℝ}
    (hω : ω.IsRadial)
    (hx : ∀ x, ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) :
    ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel =
      o.circularFlow fun s ↦ (2 * π * s)⁻¹ * ∫ y in ball 0 √s, ω y := by
  funext x
  rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul hω (hx x), circularFlow_apply,
    biotSavartKernel_apply, smul_smul, Real.sqrt_sq (norm_nonneg x), mul_comm]

/-- **The flow of a radial vorticity is a differential rotation.** If `ω` is radial and the
Biot–Savart integral converges everywhere, then the flow of the velocity `ω ⋆ K` turns each
circle `‖x‖ = r` rigidly at the angular velocity `(2π r²)⁻¹ ∫_{‖y‖ < r} ω y dy`. -/
theorem isFlowOn_convolution_biotSavartKernel {ω : E → ℝ}
    (hω : ω.IsRadial)
    (hx : ∀ x, ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume) (a b : ℝ) :
    IsFlowOn (fun _ ↦ ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel)
      (fun t x ↦ o.rotation
        (((t - a) * ((2 * π * ‖x‖ ^ 2)⁻¹ * ∫ y in ball 0 ‖x‖, ω y) : ℝ) : Real.Angle) x) a b := by
  rw [o.convolution_biotSavartKernel_eq_circularFlow hω hx]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    o.isFlowOn_circularFlow (fun s ↦ (2 * π * s)⁻¹ * ∫ y in ball 0 √s, ω y) a b

/-- **The velocity of the heat kernel is the Lamb–Oseen vortex.** For `τ > 0`, the Biot–Savart
velocity of the vorticity `Γ K_τ`, a multiple of the heat kernel, is the Lamb–Oseen vortex
`(Γ / (2π ‖x‖²)) (1 - exp (-‖x‖² / (4τ))) J x`. At `τ = 0` both sides are `0`. -/
theorem convolution_biotSavartKernel_eq_lambOseenVelocity (Γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (fun y ↦ Γ * heatKernel τ y) ⋆[lsmul ℝ ℝ] o.biotSavartKernel = o.lambOseenVelocity Γ τ := by
  have hE : finrank ℝ E = 2 := Fact.out
  rcases hτ.eq_or_lt with rfl | hτ
  · funext x
    simp [convolution_lsmul, heatKernel_apply_of_finrank_eq_two hE,
      lambOseenVelocity_eq_circularFlow, circularFlow_apply, lambOseenProfile_apply]
  have hω : (fun y : E ↦ Γ * heatKernel τ y).IsRadial :=
    (Function.isRadial_def _).2 fun h ↦ by rw [heatKernel_eq_of_norm_eq τ h]
  have hM : ∀ᵐ y : E, ‖Γ * heatKernel τ y‖ ≤ |Γ| * (4 * π * τ) ^ (-(finrank ℝ E : ℝ) / 2) :=
    ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos hτ y)]
      exact mul_le_mul_of_nonneg_left (heatKernel_le hτ y) (abs_nonneg Γ)
  funext x
  rw [o.convolution_biotSavartKernel_apply_eq_setIntegral_ball_smul hω
      (o.convolutionExistsAt_biotSavartKernel ((integrable_heatKernel hτ).const_mul Γ) hM x),
    integral_const_mul, setIntegral_ball_heatKernel_of_finrank_eq_two hE τ (norm_nonneg x)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [o.lambOseenVelocity_apply_of_ne Γ hτ.ne' hx, biotSavartKernel_apply, smul_smul]
  congr 1
  field_simp

end Orientation
