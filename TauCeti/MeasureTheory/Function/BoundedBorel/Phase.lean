/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.Analysis.Complex.Basic

/-!
# Bounded phases of measurable complex functions

The phase is `f x / ‖f x‖`, with value zero at a zero of `f`. Its norm is at most
one even when `f` is unbounded. Multiplying by the complex-valued modulus
recovers `f`; its adjoint square is the indicator of the nonzero set.
-/

public noncomputable section

namespace TauCeti.BoundedBorelFunction

variable {X : Type*} [MeasurableSpace X]

/-- The bounded phase of a measurable function, with value zero at its zeros. -/
def phase {f : X → ℂ} (hf : Measurable f) : BoundedBorelFunction X :=
  ofFunction (fun x => NormedSpace.normalize (f x))
    (by
      have heq : (fun x => NormedSpace.normalize (f x)) =
          (fun x => f x / (‖f x‖ : ℂ)) :=
        funext fun x => Complex.normalize_eq_div_norm (f x)
      rw [heq]
      exact hf.div (Complex.measurable_ofReal.comp hf.norm))
    ⟨1, zero_le_one, fun x => by
      rw [Complex.normalize_eq_div_norm, Complex.norm_div_ofReal_norm]
      split <;> norm_num⟩

/-- Coercing the phase constructor gives the original normalization function. -/
@[simp] theorem coe_phase {f : X → ℂ} (hf : Measurable f) :
    ⇑(phase hf) = fun x => NormedSpace.normalize (f x) := by
  funext x
  simp only [phase, ofFunction_apply]

/-- The phase is the quotient by the modulus, including the zero value at zero. -/
@[simp] theorem phase_apply {f : X → ℂ} (hf : Measurable f) (x : X) :
    phase hf x = f x / (‖f x‖ : ℂ) := by
  simpa only [coe_phase] using Complex.normalize_eq_div_norm (f x)

/-- The pointwise norm of the phase is the indicator of the nonzero set. -/
@[simp] theorem norm_phase_apply {f : X → ℂ} (hf : Measurable f) (x : X) :
    ‖phase hf x‖ = if f x = 0 then 0 else 1 := by
  rw [phase_apply]
  exact Complex.norm_div_ofReal_norm (f x)

/-- The supremum norm of the phase is at most one, including on an empty domain. -/
theorem norm_phase_le_one {f : X → ℂ} (hf : Measurable f) : ‖phase hf‖ ≤ 1 := by
  apply (norm_le zero_le_one).2
  intro x
  rw [norm_phase_apply]
  split <;> norm_num

/-- Multiplying the phase by the complex-valued modulus recovers the function. -/
theorem phase_mul_norm {f : X → ℂ} (hf : Measurable f) :
    (phase hf : X → ℂ) * (fun x => (‖f x‖ : ℂ)) = f := by
  rw [coe_phase]
  funext x
  simpa only [Pi.mul_apply, Complex.real_smul, mul_comm] using
    NormedSpace.norm_smul_normalize (f x)

/-- The adjoint square of the phase is the indicator of the nonzero set. -/
theorem star_phase_mul_phase {f : X → ℂ} (hf : Measurable f) :
    star (phase hf) * phase hf =
      indicator {x | f x = 0}ᶜ (hf (measurableSet_singleton 0)).compl 1 := by
  have hZ : MeasurableSet {x | f x = 0} := hf (measurableSet_singleton 0)
  -- A fixed witness avoids unfolding `Measurable` during dependent indicator rewriting.
  have h : star (phase hf) * phase hf = indicator {x | f x = 0}ᶜ hZ.compl 1 := by
    ext x
    rw [_root_.mul_apply, star_apply, indicator_apply, Complex.star_def, Complex.conj_mul']
    by_cases hx : f x = 0 <;> simp [norm_phase_apply, hx]
  exact h

end TauCeti.BoundedBorelFunction
