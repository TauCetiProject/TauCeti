/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import Mathlib.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Logarithmic derivatives of twisted translates

For functions on `ℂ`, the exponential factor in an Appell–Humbert twisted translation adds a
constant to the shifted logarithmic derivative. Thus the derivative of the logarithmic derivative
is simply shifted, without normalizing the translate at the origin.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti.AppellHumbertData

variable {Λ : Submodule ℤ ℂ} (D : AppellHumbertData Λ) {f : ℂ → ℂ} {t z d : ℂ}

/-- At a differentiability point with `f (z + t) ≠ 0`, a twisted translate shifts the
logarithmic derivative and subtracts `D.form t 1` from it. -/
theorem logDeriv_twistedTranslate (hf : DifferentiableAt ℂ f (z + t)) (h₀ : f (z + t) ≠ 0) :
    logDeriv (D.twistedTranslate t f) z = logDeriv f (z + t) - D.form t 1 := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -(D.form t w + D.form t t / 2)) (-D.form t 1) z :=
    ((D.form t).hasDerivAt.add_const (D.form t t / 2)).fun_neg
  have hadd : HasDerivAt (fun w : ℂ ↦ w + t) 1 z := (hasDerivAt_id' z).add_const t
  have htranslate : D.twistedTranslate t f =
      fun w ↦ exp (-(D.form t w + D.form t t / 2)) * (f ∘ (· + t)) w := by
    funext w
    rw [D.twistedTranslate_apply, Function.comp_apply]
  rw [htranslate, TauCeti.logDeriv_cexp_mul (g := f ∘ (· + t)) h₀
      (hf.comp z hadd.differentiableAt) hlin.differentiableAt,
    hlin.deriv, logDeriv_comp (g := (· + t)) hf hadd.differentiableAt, hadd.deriv, mul_one,
    neg_add_eq_sub]

/-- The derivative of the logarithmic derivative is shifted by twisted translation, provided
`f` is differentiable in a neighborhood of `z + t` and does not vanish at `z + t`. -/
theorem hasDerivAt_logDeriv_twistedTranslate
    (hf : ∀ᶠ w in 𝓝 (z + t), DifferentiableAt ℂ f w) (h₀ : f (z + t) ≠ 0)
    (hd : HasDerivAt (logDeriv f) d (z + t)) :
    HasDerivAt (logDeriv (D.twistedTranslate t f)) d z := by
  have hnear := hf.and (hf.self_of_nhds.continuousAt.eventually_ne h₀)
  have hadd : Tendsto (fun w : ℂ ↦ w + t) (𝓝 z) (𝓝 (z + t)) :=
    (continuousAt_id.add continuousAt_const).tendsto
  refine ((hd.comp_add_const z t).sub_const (D.form t 1)).congr_of_eventuallyEq ?_
  filter_upwards [hadd.eventually hnear] with w hw using D.logDeriv_twistedTranslate hw.1 hw.2

end TauCeti.AppellHumbertData
