/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.PhaseShift
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Conjugation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Whittaker.Conjugation
import TauCeti.Basic.Complex.Basic

/-!
# Coulomb waves in Whittaker form

The regular Coulomb wave `F_ℓ(η,ρ)` is entire in the radius. Its two Whittaker forms
use `M` at `±2iρ`. Kummer's transformation identifies the two choices of sign and gives
reality on the real axis.

For positive radius the outgoing and incoming waves `H⁺` and `H⁻` use Tricomi's function
at `∓2iρ`. In their Whittaker forms the logarithmic phase cancels against the imaginary
part of the exponent of `∓2iρ`, leaving the real factor `exp(πη/2)`. For continuation in
the radius we translate the logarithmic coordinate by `log 2 ∓ iπ/2` before evaluating
`Complex.whittakerWLog`. This keeps the cut in the radius on the negative real axis.

The average of the two waves is the real irregular wave `G`. At zero coupling and
order zero the four waves reduce to sine, cosine and the exponentials `exp(±iρ)`.

At positive radius the derivative of `H⁺` comes from its Whittaker form, and those of `H⁻`
and `G` follow by conjugation and averaging.

## References

* NIST Digital Library of Mathematical Functions, [§33.2](https://dlmf.nist.gov/33.2),
  equations 33.2.3–33.2.9, and [33.5.5](https://dlmf.nist.gov/33.5.E5).
* H. Buchholz, *The Confluent Hypergeometric Function*, Appendix I, A, no. 14.
-/

public section

noncomputable section

open Complex Set
open scoped Real Nat ComplexConjugate

namespace TauCeti

/-! ### The regular wave -/

/-- Entire extension in the radius of the regular Coulomb wave (DLMF 33.2.4).
The factorial converts the regularized hypergeometric function to Kummer's `M`. -/
def coulombFComplex (ℓ : ℕ) (η : ℝ) (z : ℂ) : ℂ :=
  coulombC ℓ η * z ^ (ℓ + 1) * cexp (z * I) *
    (((2 * ℓ + 1)! : ℂ) *
      regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I))

/-- The Kummer formula for the regular wave at complex radius. -/
theorem coulombFComplex_def (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFComplex ℓ η z = coulombC ℓ η * z ^ (ℓ + 1) * cexp (z * I) *
      (((2 * ℓ + 1)! : ℂ) *
        regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I)) :=
  (rfl)

/-- The regular Coulomb wave `F_ℓ(η,ρ)` for real radius, including the origin. -/
def coulombF (ℓ : ℕ) (η ρ : ℝ) : ℂ := coulombFComplex ℓ η ρ

/-- The restriction of the entire wave to the real axis. -/
@[simp]
theorem coulombFComplex_ofReal (ℓ : ℕ) (η ρ : ℝ) :
    coulombFComplex ℓ η ρ = coulombF ℓ η ρ := (rfl)

/-- The defining Kummer formula for `F_ℓ` (DLMF 33.2.4, lower signs). -/
theorem coulombF_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = coulombC ℓ η * (ρ : ℂ) ^ (ℓ + 1) * cexp (ρ * I) *
      (((2 * ℓ + 1)! : ℂ) *
        regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * ρ * I)) := (rfl)

/-- The entire regular wave vanishes at the origin. -/
@[simp]
theorem coulombFComplex_zero (ℓ : ℕ) (η : ℝ) : coulombFComplex ℓ η 0 = 0 := by
  simp [coulombFComplex_def]

/-- The regular wave vanishes at the origin. -/
@[simp]
theorem coulombF_zero (ℓ : ℕ) (η : ℝ) : coulombF ℓ η 0 = 0 := by
  rw [← coulombFComplex_ofReal, ofReal_zero, coulombFComplex_zero]

/-- The regular wave is entire in the radius for each real Sommerfeld parameter. -/
theorem analyticOnNhd_coulombFComplex (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℂ (coulombFComplex ℓ η) univ := by
  intro z _
  rw [funext (coulombFComplex_def ℓ η)]
  refine AnalyticAt.mul (by fun_prop) (analyticAt_const.mul ?_)
  exact (analyticAt_regularizedHGFun_of_card_le (by simp) _).comp (by fun_prop)

/-- The real-radius regular wave is real analytic, including at the origin. -/
theorem analyticOnNhd_coulombF (ℓ : ℕ) (η : ℝ) : AnalyticOnNhd ℝ (coulombF ℓ η) univ := by
  rw [← funext (coulombFComplex_ofReal ℓ η)]
  exact fun ρ _ => (analyticOnNhd_coulombFComplex ℓ η ρ (mem_univ _)).restrictScalars.comp
    (ofRealCLM.analyticAt ρ)

/-- Schwarz reflection for the entire regular wave. -/
@[simp]
theorem coulombFComplex_conj (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFComplex ℓ η (conj z) = conj (coulombFComplex ℓ η z) := by
  rw [coulombFComplex_def, coulombFComplex_def, regularizedHGFun_singleton_eq_exp_mul]
  have ha : 2 * (ℓ : ℂ) + 2 - (ℓ + 1 + (η : ℂ) * I) = ℓ + 1 - η * I := by ring
  have he : cexp (conj z * I) * cexp (-(2 * conj z * I)) = cexp (-(conj z * I)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [ha]
  simp [← regularizedHGFun_map_conj, ← exp_conj, map_ofNat, sub_eq_add_neg, ← he]
  ring

/-- The regular Coulomb wave takes real values for real radius. -/
@[simp]
theorem conj_coulombF (ℓ : ℕ) (η ρ : ℝ) : conj (coulombF ℓ η ρ) = coulombF ℓ η ρ := by
  rw [← coulombFComplex_ofReal, ← coulombFComplex_conj, conj_ofReal]

/-- The regular wave in terms of Whittaker's `M` at `-2iz` (DLMF 33.2.3, lower signs). -/
theorem coulombFComplex_eq_whittakerM_neg (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFComplex ℓ η z = coulombC ℓ η * (2 : ℂ) ^ (-((ℓ : ℤ) + 1)) * I ^ (ℓ + 1) *
      whittakerM (-((η : ℂ) * I)) (ℓ + 1 / 2) (-2 * z * I) := by
  have hμ : (ℓ : ℂ) + 1 / 2 = ℓ + 1 - 1 / 2 := by ring
  have hb : 2 * ((ℓ : ℂ) + 1) = 2 * ℓ + 2 := by ring
  have hp : I ^ (ℓ + 1) * (-2 * z * I) ^ (ℓ + 1) = (2 * z) ^ (ℓ + 1) := by
    rw [← mul_pow, mul_left_comm, I_mul_I]
    ring
  have he : -(-2 * z * I / 2) = z * I := by ring
  have hs : z ^ (ℓ + 1) =
      (2 : ℂ) ^ (-((ℓ : ℤ) + 1)) * I ^ (ℓ + 1) * (-2 * z * I) ^ (ℓ + 1) := by
    rw [mul_assoc, hp, mul_pow, zpow_neg, ← Int.natCast_add_one, zpow_natCast,
      inv_mul_cancel_left₀ (by positivity)]
  rw [coulombFComplex_def, hμ, whittakerM_sub_half, hb, Gamma_two_mul_natCast_add_two,
    he, sub_neg_eq_add, hs]
  simp only [← Nat.cast_add_one, cpow_natCast]
  ring

/-- The regular wave in terms of Whittaker's `M` at `2iz` (DLMF 33.2.3, upper signs). -/
theorem coulombFComplex_eq_whittakerM (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombFComplex ℓ η z = coulombC ℓ η * (2 : ℂ) ^ (-((ℓ : ℤ) + 1)) * (-I) ^ (ℓ + 1) *
      whittakerM ((η : ℂ) * I) (ℓ + 1 / 2) (2 * z * I) := by
  have hn : (1 / 2 : ℂ) + (ℓ + 1 / 2) = ((ℓ + 1 : ℤ) : ℂ) := by push_cast; ring
  have h := congrArg conj (coulombFComplex_eq_whittakerM_neg ℓ η (conj z))
  rw [map_mul, ← whittakerM_conj _ _ (.inr ⟨_, hn⟩)] at h
  simpa [map_ofNat] using h

/-- The regular wave in terms of Whittaker's `M` at `-2iρ` (DLMF 33.2.3, lower signs). -/
theorem coulombF_eq_whittakerM_neg (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = coulombC ℓ η * (2 : ℂ) ^ (-((ℓ : ℤ) + 1)) * I ^ (ℓ + 1) *
      whittakerM (-((η : ℂ) * I)) (ℓ + 1 / 2) (-2 * ρ * I) :=
  (coulombFComplex_ofReal ℓ η ρ).symm.trans (coulombFComplex_eq_whittakerM_neg ℓ η ρ)

/-- The regular wave in terms of Whittaker's `M` at `2iρ` (DLMF 33.2.3, upper signs). -/
theorem coulombF_eq_whittakerM (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = coulombC ℓ η * (2 : ℂ) ^ (-((ℓ : ℤ) + 1)) * (-I) ^ (ℓ + 1) *
      whittakerM ((η : ℂ) * I) (ℓ + 1 / 2) (2 * ρ * I) :=
  (coulombFComplex_ofReal ℓ η ρ).symm.trans (coulombFComplex_eq_whittakerM ℓ η ρ)

/-- The entire free wave of order zero is the complex sine (DLMF 33.5.5). -/
theorem coulombFComplex_zero_zero (z : ℂ) : coulombFComplex 0 0 z = sin z := by
  have hz : 2 * z * I / 2 = z * I := by ring
  norm_num [coulombFComplex_eq_whittakerM, whittakerM_zero_half, hz, sinh_mul_I,
    Nat.doubleFactorial]
  ring_nf
  simp

/-- The free wave of order zero (DLMF 33.5.5). -/
theorem coulombF_zero_zero (ρ : ℝ) : coulombF 0 0 ρ = Real.sin ρ := by
  rw [← coulombFComplex_ofReal, coulombFComplex_zero_zero, ofReal_sin]

/-! ### The outgoing and incoming waves -/

/-- The Coulomb phase `θ_ℓ(η,ρ)` (DLMF 33.2.9), used at positive radius. -/
def coulombTheta (ℓ : ℕ) (η ρ : ℝ) : ℝ :=
  ρ - η * Real.log (2 * ρ) - ℓ * π / 2 + coulombPhase ℓ η

/-- The logarithmic and constant shifts of the free phase. -/
theorem coulombTheta_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombTheta ℓ η ρ = ρ - η * Real.log (2 * ρ) - ℓ * π / 2 + coulombPhase ℓ η := (rfl)

/-- At zero coupling only the angular momentum term shifts the phase. -/
@[simp]
theorem coulombTheta_zero_left (ℓ : ℕ) (ρ : ℝ) :
    coulombTheta ℓ 0 ρ = ρ - ℓ * π / 2 := by
  simp [coulombTheta_def]

/-- The outgoing Coulomb wave `H⁺_ℓ(η,ρ)` (DLMF 33.2.8), used for `ρ > 0`.
The value at zero is a junk value. -/
def coulombHPlus (ℓ : ℕ) (η ρ : ℝ) : ℂ :=
  cexp (coulombTheta ℓ η ρ * I) * (-2 * ρ * I) ^ ((ℓ : ℂ) + 1 + η * I) *
    kummerU (ℓ + 1 + η * I) (2 * ℓ + 2) (-2 * ρ * I)

/-- The Tricomi formula for the outgoing wave, with principal branches. -/
theorem coulombHPlus_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombHPlus ℓ η ρ =
      cexp (coulombTheta ℓ η ρ * I) * (-2 * ρ * I) ^ ((ℓ : ℂ) + 1 + η * I) *
        kummerU (ℓ + 1 + η * I) (2 * ℓ + 2) (-2 * ρ * I) := (rfl)

/-- The incoming Coulomb wave `H⁻_ℓ(η,ρ)` (DLMF 33.2.8), used for `ρ > 0`.
The value at zero is a junk value. -/
def coulombHMinus (ℓ : ℕ) (η ρ : ℝ) : ℂ :=
  cexp (-(coulombTheta ℓ η ρ * I)) * (2 * ρ * I) ^ ((ℓ : ℂ) + 1 - η * I) *
    kummerU (ℓ + 1 - η * I) (2 * ℓ + 2) (2 * ρ * I)

/-- The Tricomi formula for the incoming wave, with principal branches. -/
theorem coulombHMinus_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombHMinus ℓ η ρ =
      cexp (-(coulombTheta ℓ η ρ * I)) * (2 * ρ * I) ^ ((ℓ : ℂ) + 1 - η * I) *
        kummerU (ℓ + 1 - η * I) (2 * ℓ + 2) (2 * ρ * I) := (rfl)

/-- Conjugation interchanges the outgoing and incoming waves. -/
@[simp]
theorem conj_coulombHPlus (ℓ : ℕ) (η ρ : ℝ) :
    conj (coulombHPlus ℓ η ρ) = coulombHMinus ℓ η ρ := by
  have ha : arg (-2 * (ρ : ℂ) * I) ≠ π := by simp [arg_eq_pi_iff]
  rw [coulombHPlus_def, coulombHMinus_def, map_mul, ← kummerU_conj _ _ ha,
    map_mul, ← exp_conj]
  have hp := conj_cpow (-2 * (ρ : ℂ) * I) (conj ((ℓ : ℂ) + 1 + η * I)) ha
  rw [conj_conj] at hp
  rw [← hp]
  simp [map_ofNat, sub_eq_add_neg]

/-- Conjugation takes the incoming wave to the outgoing wave. -/
@[simp]
theorem conj_coulombHMinus (ℓ : ℕ) (η ρ : ℝ) :
    conj (coulombHMinus ℓ η ρ) = coulombHPlus ℓ η ρ := by
  rw [← conj_coulombHPlus, conj_conj]

/-- The outgoing wave takes the value `0` at the origin, by convention. -/
@[simp]
theorem coulombHPlus_zero (ℓ : ℕ) (η : ℝ) : coulombHPlus ℓ η 0 = 0 := by
  have h : (ℓ : ℂ) + 1 + η * I ≠ 0 :=
    ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η)
  simp [coulombHPlus_def, zero_cpow h]

/-- The incoming wave takes the value `0` at the origin, by convention. -/
@[simp]
theorem coulombHMinus_zero (ℓ : ℕ) (η : ℝ) : coulombHMinus ℓ η 0 = 0 := by
  rw [← conj_coulombHPlus, coulombHPlus_zero, map_zero]

/-- A simultaneous change of sign of the coupling and the radius takes the outgoing wave to
`(-1)^ℓ` times the incoming wave. -/
@[simp]
theorem coulombHPlus_neg_neg (ℓ : ℕ) (η ρ : ℝ) :
    coulombHPlus ℓ (-η) (-ρ) = (-1) ^ ℓ * coulombHMinus ℓ η ρ := by
  have hθ : (coulombTheta ℓ (-η) (-ρ) : ℂ) * I = ℓ * (-(π * I)) + -(coulombTheta ℓ η ρ * I) := by
    rw [coulombTheta_def, coulombTheta_def, mul_neg, Real.log_neg_eq_log, coulombPhase_neg]
    push_cast
    ring
  have hphase : cexp (coulombTheta ℓ (-η) (-ρ) * I) =
      (-1) ^ ℓ * cexp (-(coulombTheta ℓ η ρ * I)) := by
    rw [hθ, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_neg_pi_mul_I]
  have hz : -2 * ((-ρ : ℝ) : ℂ) * I = 2 * ρ * I := by push_cast; ring
  rw [coulombHPlus_def, coulombHMinus_def, hphase, hz, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-- Simultaneously negating the coupling and radius takes the incoming wave to
`(-1)^ℓ` times the outgoing wave. -/
@[simp]
theorem coulombHMinus_neg_neg (ℓ : ℕ) (η ρ : ℝ) :
    coulombHMinus ℓ (-η) (-ρ) = (-1) ^ ℓ * coulombHPlus ℓ η ρ := by
  simpa only [map_mul, map_pow, map_neg, map_one, conj_coulombHPlus, conj_coulombHMinus] using
    congrArg conj (coulombHPlus_neg_neg ℓ η ρ)

private theorem log_neg_two_mul_mul_I {ρ : ℝ} (hρ : 0 < ρ) :
    log (-2 * (ρ : ℂ) * I) = Real.log (2 * ρ) - π / 2 * I := by
  simpa only [ofReal_mul, ofReal_ofNat, mul_neg, neg_mul] using
    log_ofReal_mul_neg_I (mul_pos zero_lt_two hρ)

-- The argument of -2iρ is -π/2. Its contribution to the imaginary power
-- is the positive exponential factor in the outgoing wave.
private theorem exp_coulombTheta_mul_I_mul_cpow (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    cexp (coulombTheta ℓ η ρ * I) * (-2 * ρ * I) ^ ((η : ℂ) * I) =
      (-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) * cexp (ρ * I) := by
  rw [cpow_def_of_ne_zero (by simp [hρ.ne']), log_neg_two_mul_mul_I hρ]
  rw [← exp_neg_pi_div_two_mul_I, ← exp_natCast_mul,
    ← exp_add, ← exp_add, ← exp_add, coulombTheta_def]
  push_cast
  congr 1
  linear_combination -((π : ℂ) * η / 2) * I_mul_I

/-- The outgoing wave in terms of Whittaker's `W` (DLMF 33.2.7, upper signs). -/
theorem coulombHPlus_eq_whittakerW (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ = (-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
      whittakerW (-(η * I)) (ℓ + 1 / 2) (-2 * ρ * I) := by
  have hz : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
  have he : -(-2 * (ρ : ℂ) * I) / 2 = ρ * I := by ring
  have ha : 1 / 2 + ((ℓ : ℂ) + 1 / 2) = ℓ + 1 := by ring
  have hb : 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 := by ring
  rw [coulombHPlus_def, whittakerW_def, ha, hb, he, sub_neg_eq_add, cpow_add _ _ hz,
    mul_comm (_ ^ ((ℓ : ℂ) + 1)), ← mul_assoc, exp_coulombTheta_mul_I_mul_cpow ℓ η hρ]
  ring

/-- The incoming wave in terms of Whittaker's `W` (DLMF 33.2.7, lower signs). -/
theorem coulombHMinus_eq_whittakerW (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHMinus ℓ η ρ = I ^ ℓ * cexp ((π * η / 2 : ℝ) - (coulombPhase ℓ η : ℂ) * I) *
      whittakerW (η * I) (ℓ + 1 / 2) (2 * ρ * I) := by
  have ha : arg (-2 * (ρ : ℂ) * I) ≠ π := by simp [arg_eq_pi_iff]
  rw [← conj_coulombHPlus, coulombHPlus_eq_whittakerW ℓ η hρ, map_mul,
    ← whittakerW_conj _ _ ha]
  simp [map_ofNat, ← exp_conj, sub_eq_add_neg]

/-! ### Continuation in the logarithm of the radius -/

/-- The outgoing wave on the logarithmic plane, with `w = log ρ`. The clockwise
quarter-turn is applied to the logarithmic coordinate before evaluating `W`. -/
def coulombHPlusLog (ℓ : ℕ) (η : ℝ) (w : ℂ) : ℂ :=
  (-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
    whittakerWLog (-(η * I)) (ℓ + 1 / 2) (Real.log 2 + w - π / 2 * I)

/-- The translated Whittaker formula for the outgoing wave. -/
theorem coulombHPlusLog_def (ℓ : ℕ) (η : ℝ) (w : ℂ) :
    coulombHPlusLog ℓ η w =
      (-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        whittakerWLog (-(η * I)) (ℓ + 1 / 2) (Real.log 2 + w - π / 2 * I) := (rfl)

/-- The incoming wave on the logarithmic plane, with the opposite quarter-turn. -/
def coulombHMinusLog (ℓ : ℕ) (η : ℝ) (w : ℂ) : ℂ :=
  I ^ ℓ * cexp ((π * η / 2 : ℝ) - (coulombPhase ℓ η : ℂ) * I) *
    whittakerWLog (η * I) (ℓ + 1 / 2) (Real.log 2 + w + π / 2 * I)

/-- The translated Whittaker formula for the incoming wave. -/
theorem coulombHMinusLog_def (ℓ : ℕ) (η : ℝ) (w : ℂ) :
    coulombHMinusLog ℓ η w =
      I ^ ℓ * cexp ((π * η / 2 : ℝ) - (coulombPhase ℓ η : ℂ) * I) *
        whittakerWLog (η * I) (ℓ + 1 / 2) (Real.log 2 + w + π / 2 * I) := (rfl)

/-- Conjugation interchanges the two continuations and reflects the logarithmic coordinate. -/
@[simp]
theorem coulombHMinusLog_conj (ℓ : ℕ) (η : ℝ) (w : ℂ) :
    coulombHMinusLog ℓ η (conj w) = conj (coulombHPlusLog ℓ η w) := by
  rw [coulombHMinusLog_def, coulombHPlusLog_def, map_mul, ← whittakerWLog_conj]
  simp [-ofNat_log, map_ofNat, ← exp_conj, sub_eq_add_neg]

/-- Reflecting the logarithmic coordinate takes the outgoing wave to the conjugate
of the incoming wave. -/
@[simp]
theorem coulombHPlusLog_conj (ℓ : ℕ) (η : ℝ) (w : ℂ) :
    coulombHPlusLog ℓ η (conj w) = conj (coulombHMinusLog ℓ η w) := by
  simpa only [conj_conj] using (congrArg conj (coulombHMinusLog_conj ℓ η (conj w))).symm

/-- Agreement of the outgoing continuation with the wave at positive radius. -/
theorem coulombHPlusLog_log (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlusLog ℓ η (log ρ) = coulombHPlus ℓ η ρ := by
  have hn : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
  rw [coulombHPlusLog_def, coulombHPlus_eq_whittakerW ℓ η hρ,
    ← whittakerWLog_log _ _ hn, log_neg_two_mul_mul_I hρ,
    Real.log_mul (by norm_num) hρ.ne', ofReal_add, ofReal_log hρ.le]

/-- Agreement of the incoming continuation with the wave at positive radius. -/
theorem coulombHMinusLog_log (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHMinusLog ℓ η (log ρ) = coulombHMinus ℓ η ρ := by
  rw [← conj_coulombHPlus, ← coulombHPlusLog_log ℓ η hρ, ← coulombHMinusLog_conj,
    ← ofReal_log hρ.le, conj_ofReal]

/-- The outgoing wave is entire in the logarithm of the radius. -/
theorem differentiable_coulombHPlusLog (ℓ : ℕ) (η : ℝ) :
    Differentiable ℂ (coulombHPlusLog ℓ η) := by
  rw [funext (coulombHPlusLog_def ℓ η)]
  exact (differentiable_const _).mul (differentiable_whittakerWLog.comp
    (f := fun w : ℂ => (-(η * I), (ℓ : ℂ) + 1 / 2, Real.log 2 + w - π / 2 * I)) (by fun_prop))

/-- The incoming wave is entire in the logarithm of the radius. -/
theorem differentiable_coulombHMinusLog (ℓ : ℕ) (η : ℝ) :
    Differentiable ℂ (coulombHMinusLog ℓ η) := by
  rw [funext (coulombHMinusLog_def ℓ η)]
  exact (differentiable_const _).mul (differentiable_whittakerWLog.comp
    (f := fun w : ℂ => (η * I, (ℓ : ℂ) + 1 / 2, Real.log 2 + w + π / 2 * I)) (by fun_prop))

/-- The principal continuation of the outgoing wave is analytic on the slit plane. -/
theorem analyticOnNhd_coulombHPlusLog_comp_log (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℂ (coulombHPlusLog ℓ η ∘ log) slitPlane :=
  fun z hz => ((differentiable_coulombHPlusLog ℓ η).analyticAt (log z)).comp
    (analyticAt_clog hz)

/-- The principal continuation of the incoming wave is analytic on the slit plane. -/
theorem analyticOnNhd_coulombHMinusLog_comp_log (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℂ (coulombHMinusLog ℓ η ∘ log) slitPlane :=
  fun z hz => ((differentiable_coulombHMinusLog ℓ η).analyticAt (log z)).comp
    (analyticAt_clog hz)

/-- The outgoing wave is real analytic at every positive radius. -/
theorem analyticOnNhd_coulombHPlus (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℝ (coulombHPlus ℓ η) (Ioi 0) := by
  refine AnalyticOnNhd.congr isOpen_Ioi ?_ (f := fun ρ : ℝ => coulombHPlusLog ℓ η (log ρ))
    (fun _ hρ => coulombHPlusLog_log ℓ η hρ)
  exact fun ρ hρ => (analyticOnNhd_coulombHPlusLog_comp_log ℓ η ρ
    (ofReal_mem_slitPlane.mpr hρ)).restrictScalars.comp (ofRealCLM.analyticAt ρ)

/-- The incoming wave is real analytic at every positive radius. -/
theorem analyticOnNhd_coulombHMinus (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℝ (coulombHMinus ℓ η) (Ioi 0) := by
  refine AnalyticOnNhd.congr isOpen_Ioi ?_ (f := fun ρ : ℝ => coulombHMinusLog ℓ η (log ρ))
    (fun _ hρ => coulombHMinusLog_log ℓ η hρ)
  exact fun ρ hρ => (analyticOnNhd_coulombHMinusLog_comp_log ℓ η ρ
    (ofReal_mem_slitPlane.mpr hρ)).restrictScalars.comp (ofRealCLM.analyticAt ρ)

/-- The derivative of the outgoing wave at a positive radius, through its Whittaker form
(DLMF 33.2.7): the constant `(−i)^ℓ e^{πη/2 + iσ_ℓ(η)}` times `−2i W'_{−iη,ℓ+½}(−2iρ)`. -/
theorem hasDerivAt_coulombHPlus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (coulombHPlus ℓ η)
      ((-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        (deriv (whittakerW (-(η * I)) ((ℓ : ℂ) + 1 / 2)) (-2 * ρ * I) * (-2 * I))) ρ := by
  have hz : -2 * (ρ : ℂ) * I ∈ slitPlane := by simp [mem_slitPlane_iff, hρ.ne']
  have hlin : HasDerivAt (fun z : ℂ => -2 * z * I) (-2 * I) (ρ : ℂ) := by
    simpa using ((hasDerivAt_id (ρ : ℂ)).const_mul (-2)).mul_const I
  have hW := (((analyticOnNhd_whittakerW (-(η * I)) ((ℓ : ℂ) + 1 / 2) _
    hz).differentiableAt.hasDerivAt.comp (ρ : ℂ) hlin).const_mul
      ((-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I))).comp_ofReal
  refine hW.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hρ] with x hx
  exact coulombHPlus_eq_whittakerW ℓ η hx

/-- At a positive radius the derivative of the incoming wave is the conjugate of the derivative
of the outgoing wave. -/
theorem hasDerivAt_coulombHMinus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (coulombHMinus ℓ η) (conj (deriv (coulombHPlus ℓ η) ρ)) ρ := by
  have h := (hasDerivAt_coulombHPlus ℓ η hρ).star
  rw [← (hasDerivAt_coulombHPlus ℓ η hρ).deriv] at h
  simp only [Complex.star_def, conj_coulombHPlus] at h
  exact h

/-! ### The irregular wave and the free case -/

/-- The irregular Coulomb wave `G_ℓ(η,ρ)` at positive radius, the average of the
outgoing and incoming waves. The value at zero is a junk value. -/
def coulombG (ℓ : ℕ) (η ρ : ℝ) : ℂ := (coulombHPlus ℓ η ρ + coulombHMinus ℓ η ρ) / 2

/-- The decomposition of `G_ℓ` into outgoing and incoming waves. -/
theorem coulombG_def (ℓ : ℕ) (η ρ : ℝ) :
    coulombG ℓ η ρ = (coulombHPlus ℓ η ρ + coulombHMinus ℓ η ρ) / 2 := (rfl)

/-- The irregular wave takes the value `0` at the origin, by convention. -/
@[simp]
theorem coulombG_zero (ℓ : ℕ) (η : ℝ) : coulombG ℓ η 0 = 0 := by
  simp [coulombG_def]

/-- Negating both the charge parameter and the radius multiplies the irregular wave by `(-1)^ℓ`. -/
@[simp]
theorem coulombG_neg_neg (ℓ : ℕ) (η ρ : ℝ) :
    coulombG ℓ (-η) (-ρ) = (-1) ^ ℓ * coulombG ℓ η ρ := by
  rw [coulombG_def, coulombG_def, coulombHPlus_neg_neg, coulombHMinus_neg_neg]
  ring

/-- The irregular wave is the real part of the outgoing wave. -/
theorem coulombG_eq_re_coulombHPlus (ℓ : ℕ) (η ρ : ℝ) :
    coulombG ℓ η ρ = (coulombHPlus ℓ η ρ).re := by
  rw [coulombG_def, ← conj_coulombHPlus, ← Complex.re_eq_add_conj]

/-- The irregular wave takes real values. -/
@[simp]
theorem conj_coulombG (ℓ : ℕ) (η ρ : ℝ) : conj (coulombG ℓ η ρ) = coulombG ℓ η ρ := by
  rw [coulombG_eq_re_coulombHPlus, conj_ofReal]

/-- The irregular wave is real analytic at every positive radius. -/
theorem analyticOnNhd_coulombG (ℓ : ℕ) (η : ℝ) :
    AnalyticOnNhd ℝ (coulombG ℓ η) (Ioi 0) := by
  rw [funext (coulombG_def ℓ η)]
  exact fun ρ hρ => ((analyticOnNhd_coulombHPlus ℓ η ρ hρ).add
    (analyticOnNhd_coulombHMinus ℓ η ρ hρ)).div_const

/-- At a positive radius the derivative of the irregular wave is the average of the derivatives
of the outgoing and incoming waves. -/
theorem hasDerivAt_coulombG (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (coulombG ℓ η)
      ((deriv (coulombHPlus ℓ η) ρ + deriv (coulombHMinus ℓ η) ρ) / 2) ρ := by
  rw [funext (coulombG_def ℓ η)]
  exact (((hasDerivAt_coulombHPlus ℓ η hρ).differentiableAt.hasDerivAt).add
    (hasDerivAt_coulombHMinus ℓ η hρ).differentiableAt.hasDerivAt).div_const 2

/-- The free outgoing wave of order zero (DLMF 33.5.5). -/
theorem coulombHPlus_zero_zero {ρ : ℝ} (hρ : ρ ≠ 0) :
    coulombHPlus 0 0 ρ = cexp (ρ * I) := by
  have hz : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ]
  have hu := kummerU_add_one 1 hz
  norm_num at hu
  norm_num [coulombHPlus_def, hu, cpow_neg]
  field_simp
  simp

/-- The free incoming wave of order zero (DLMF 33.5.5). -/
theorem coulombHMinus_zero_zero {ρ : ℝ} (hρ : ρ ≠ 0) :
    coulombHMinus 0 0 ρ = cexp (-(ρ * I)) := by
  rw [← conj_coulombHPlus, coulombHPlus_zero_zero hρ, ← exp_conj]
  simp

/-- The free irregular wave of order zero (DLMF 33.5.5). -/
theorem coulombG_zero_zero {ρ : ℝ} (hρ : ρ ≠ 0) : coulombG 0 0 ρ = Real.cos ρ := by
  rw [coulombG_eq_re_coulombHPlus, coulombHPlus_zero_zero hρ, exp_ofReal_mul_I_re]

end TauCeti
