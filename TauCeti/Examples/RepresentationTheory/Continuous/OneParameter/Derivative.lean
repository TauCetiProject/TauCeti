/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.Continuous.OneParameter.Smooth
public import TauCeti.Geometry.Lie.Exponential.RealLine
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derived actions of characters of the real line: checks

Checks for the derived action `dπ(X)` of `ContRepresentation.lieDerivative` and its complex-linear
extension `ContRepresentation.lieSmoothVectorsBaseChangeDerivedAction`, for characters of
`G = (ℝ, +)` on `ℂ` and the generator `X = d/dt` (`TauCeti.realLineExpGenerator`).

* For `π(t)v = eᵗv` the operators `π(t)` are unbounded in `t`, but every vector is smooth and
  `dπ(X) = 1`.
* For the character `π(t)v = e^{it}v`, the real generator acts by `dπ(X) = i`, while the
  complexified element `i ⊗ X` of `Lie(G) ⊗ ℂ` acts by `dπ(i ⊗ X) = i · dπ(X) = −1`. So the
  complex-linear extension is not a second real generator.

## Main declarations

* `TauCeti.OneParameterSmoothChecks.lieDerivative_expRep`: `dπ(X) v = v` for `π(t)v = eᵗv`.
* `TauCeti.OneParameterSmoothChecks.charRep`: the character `π(t)v = e^{it}v` of `ℝ` on `ℂ`.
* `TauCeti.OneParameterSmoothChecks.lieDerivative_charRep`: `dπ(X) v = i v` for it.
* `TauCeti.OneParameterSmoothChecks.coe_lieSmoothVectorsBaseChangeDerivedAction_I_tmul_charRep`:
  `dπ(i ⊗ X) v = −v` for it.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), §2.
-/

public noncomputable section

open ContRepresentation TauCeti
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.OneParameterSmoothChecks

/-! ### `π(t)v = eᵗv` -/

/-- **`dπ(X) = 1` for `π(t)v = eᵗv`.** The derivative of `t ↦ eᵗv` at `0` is `v`. -/
theorem lieDerivative_expRep (v : ℂ) : lieDerivative expRep realLineExpGenerator v = v := by
  rw [lieDerivative_def]
  simp only [lieExp_smul_realLineExpGenerator, expRep_apply, toAdd_ofAdd]
  have h := ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const v
  simpa only [Real.exp_zero, Complex.ofReal_one, one_mul] using h.deriv

/-- `dπ(X) = 1` on the smooth vectors of `π(t)v = eᵗv`, all of `ℂ`. -/
theorem lieSmoothVectorsDerivative_expRep :
    lieSmoothVectorsDerivative 𝓘(ℝ) expRep realLineExpGenerator = 1 :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [coe_lieSmoothVectorsDerivative_apply, lieDerivative_expRep, one_apply_eq_self]

/-! ### The character `π(t)v = e^{it}v` -/

/-- The character `π(t)v = e^{it}v` of `(ℝ, +)` on `ℂ`. -/
def charRep : ContRepresentation ℂ (Multiplicative ℝ) ℂ :=
  .ofMonoidHom
    { toFun g := algebraMap ℂ (ℂ →L[ℂ] ℂ) (Complex.exp (g.toAdd * Complex.I))
      map_one' := by simp
      map_mul' g h := by
        rw [toAdd_mul, Complex.ofReal_add, add_mul, Complex.exp_add, map_mul] }

/-- The character `π(t)v = e^{it}v` multiplies by `e^{it}`. -/
theorem charRep_apply (g : Multiplicative ℝ) (v : ℂ) :
    charRep g v = Complex.exp (g.toAdd * Complex.I) * v :=
  (rfl)

/-- The derivative of `t ↦ e^{it}v` is `i e^{it}v`. -/
private theorem hasDerivAt_charRep_orbit (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (s * Complex.I) * v)
      (Complex.exp (t * Complex.I) * Complex.I * v) t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.mul_const v
  simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul] using h

/-- Every vector is Lie-smooth for the character `π(t)v = e^{it}v`. -/
theorem isLieSmoothVector_charRep (v : ℂ) : IsLieSmoothVector 𝓘(ℝ) charRep v := by
  rw [isLieSmoothVector_iff_contDiff]
  simp only [charRep_apply, toAdd_ofAdd]
  exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).mul contDiff_const

/-- **The real generator acts by `i`** on the character `π(t)v = e^{it}v`. -/
theorem lieDerivative_charRep (v : ℂ) :
    lieDerivative charRep realLineExpGenerator v = Complex.I * v := by
  rw [lieDerivative_def]
  simp only [lieExp_smul_realLineExpGenerator, charRep_apply, toAdd_ofAdd]
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
    (hasDerivAt_charRep_orbit v 0).deriv

/-- **The complexified element `i ⊗ X` acts by `−1`** on the character `π(t)v = e^{it}v`:
`dπ(i ⊗ X) = i · dπ(X) = i · i = −1`. -/
theorem coe_lieSmoothVectorsBaseChangeDerivedAction_I_tmul_charRep
    (v : lieSmoothVectors 𝓘(ℝ) charRep) :
    (lieSmoothVectorsBaseChangeDerivedAction 𝓘(ℝ) charRep
      (Complex.I ⊗ₜ[ℝ] realLineExpGenerator) v : ℂ) = -v := by
  rw [lieSmoothVectorsBaseChangeDerivedAction_tmul, LinearMap.smul_apply, Submodule.coe_smul,
    coe_lieSmoothVectorsDerivative_apply, lieDerivative_charRep]
  simp [smul_eq_mul, ← mul_assoc]

end TauCeti.OneParameterSmoothChecks
