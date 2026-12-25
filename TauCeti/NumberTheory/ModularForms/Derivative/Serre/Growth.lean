/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
/-!
# Exponential growth of Serre iterates

For holomorphic upper-half-plane functions, uniform exponential bounds at imaginary infinity
are preserved by normalized and Serre derivatives and by changing-weight Serre iteration.

The estimates retain every real rate, including decay, and supply growth bounds for the
modular Wronskian at the cusp.
-/

public noncomputable section

open Asymptotics Filter UpperHalfPlane
open scoped Manifold ModularForm Topology

namespace TauCeti

/-- In weight zero the Serre derivative of the exponential twist multiplies it by C / (2π). -/
private theorem serreDerivative_zero_exp_twist (C : ℝ) :
    Derivative.serreDerivative 0 (fun z : ℍ => Complex.exp (Complex.I * C * z)) =
      fun z : ℍ => (C / (2 * (Real.pi : ℂ))) * Complex.exp (Complex.I * C * z) := by
  ext z
  let a : ℂ := Complex.I * C
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (a * w))
      (Complex.exp (a * z) * a) (z : ℂ) := by
    simpa only [id, mul_one] using ((hasDerivAt_id (z : ℂ)).const_mul a).cexp
  have heq : ((fun w : ℍ => Complex.exp (a * w)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w => Complex.exp (a * w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  simp only [Derivative.serreDerivative_apply, zero_mul, sub_zero,
    Derivative.normalizedDerivOfComplex]
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.exp (a * z) * a) = _
  dsimp only [a]
  field_simp [hπ, Complex.I_ne_zero]

/-- The Serre derivative preserves the exact exponential rate, including exponential decay.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreDerivative_isBigO_exp (w : ℂ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.serreDerivative w f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  let e : ℍ → ℂ := fun z => Complex.exp (Complex.I * C * z)
  have hExp : Differentiable ℂ (fun z : ℂ => Complex.exp (Complex.I * C * z)) :=
    Complex.differentiable_exp.comp ((differentiable_const (Complex.I * (C : ℂ))).mul
      differentiable_id)
  have he : MDiff e := hExp.mdifferentiable.comp mdifferentiable_coe
  have hnorm (z : ℍ) : ‖e z‖ = Real.exp (-(C * z.im)) := by
    simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have heBound : e =O[atImInfty] fun z => Real.exp (-(C * z.im)) :=
    isBigO_of_le atImInfty fun z => by rw [hnorm, Real.norm_eq_abs, Real.abs_exp]
  have hb : IsBoundedAtImInfty (f * e) := by
    -- The exponential factors cancel to the constant bound one.
    change (fun z => f z * e z) =O[atImInfty] (fun _ => (1 : ℝ))
    simpa only [← Real.exp_add, add_neg_cancel, Real.exp_zero] using hgrowth.mul heBound
  have hprod := Derivative.serreDerivative_mul w 0 hf he
  rw [add_zero, serreDerivative_zero_exp_twist C] at hprod
  have hbound : (Derivative.serreDerivative w f * e) =O[atImInfty] (fun _ => (1 : ℝ)) :=
    ((Derivative.isBoundedAtImInfty_serreDerivative w (hf.mul he) hb).sub
      ((Filter.const_boundedAtFilter atImInfty (C / (2 * (Real.pi : ℂ)))).mul hb)).congr_left
      fun z => by
        rw [hprod]
        simp only [Pi.mul_apply, Pi.add_apply, Function.const_apply, e]
        ring
  have hInv : e⁻¹ =O[atImInfty] fun z => Real.exp (C * z.im) :=
    isBigO_of_le atImInfty fun z => by
      rw [Pi.inv_apply, norm_inv, hnorm, Real.exp_neg, inv_inv, Real.norm_eq_abs, Real.abs_exp]
  simpa only [one_mul] using (hbound.mul hInv).congr_left
    (f₂ := Derivative.serreDerivative w f) (fun z => by
      have hne : e z ≠ 0 := Complex.exp_ne_zero _
      simp only [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hne, mul_one])

/-- A normalized derivative preserves the exact exponential rate, including exponential decay. -/
theorem normalizedDerivOfComplex_isBigO_exp {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  simpa only [Derivative.serreDerivative_eq, zero_mul, sub_zero] using
    serreDerivative_isBigO_exp 0 hf hgrowth

/-- Every actual changing-weight Serre iterate has finite exponential growth, derived from the
growth of the original function.
The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. -/
theorem serreIter_isBigO_exp (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    serreIter k n f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  induction n with
  | zero => simpa using hgrowth
  | succ n ih =>
      have h := serreDerivative_isBigO_exp
        (((k + 2 * (n : ℤ) : ℤ) : ℂ))
        (mdifferentiable_serreIter hf k n) ih
      simpa only [serreIter_succ] using h

end TauCeti
