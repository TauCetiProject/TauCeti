/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# The connection formula between `𝐌` and Tricomi's `U`

With Olver's regularized Kummer function `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` and
Tricomi's function `U`, this file proves the connection formula DLMF 13.2.41,

`𝐌(a, b, z) = e^{∓πia} U(a, b, z) / Γ(b - a) + e^{±πi(b-a)} e^z U(b - a, b, e^{±πi} z) / Γ(a)`,

which writes the solution `𝐌` recessive at `0` through the two solutions recessive at `∞` in
the half-planes `Re z > 0` and `Re z < 0`. Here `U(b - a, b, e^{±πi} z)` is the value
`Complex.kummerULog (b - a) b (log z ± πi)` of Tricomi's function on the logarithmic plane, so
both signs hold for all complex `a`, `b` and every `z ≠ 0`, with Mathlib's convention
`1 / Γ(-n) = 0`. In the logarithmic coordinate `z = e^w` both sides are entire in `w`, and the
identity holds for every `w`.

## Main results

* `Complex.regularizedHGFun_exp_eq_kummerULog_add`: DLMF 13.2.41 on the logarithmic plane, both
  signs, for all `a`, `b`, `w`;
* `Complex.regularizedHGFun_eq_kummerU_add`: DLMF 13.2.41 on the principal branch, both signs,
  for every `z ≠ 0`.

## Implementation notes

For `b ∉ ℤ` both values of `U` are `π / sin πb` times Tricomi's bracket
`Complex.kummerUBracket` (DLMF 13.2.42). Multiplied by `sin πb`, the identity becomes one between
brackets that holds for every `b`: Kummer's transformation (DLMF 13.2.39) turns the bracket at
`(b - a, b, w ± πi)` into the regularized pair at `e^w`, the terms in
`e^{(1-b)w} 𝐌(a - b + 1, 2 - b, e^w)` cancel since `e^{±πi} = -1`, and the coefficient of
`𝐌(a, b, e^w)` is `sin πb / π` by the reflection formula `1 / (Γ(x) Γ(1 - x)) = sin πx / π`. The
integers follow by continuity in `b`. The two signs are handled at once through a sign
`ε ∈ ℤˣ`.

The statement is adapted from `regularizedHGFun_eq_kummerU_connection` and
`kummerUConnectionOnLog_half_turn` in `DLMF/Confluent/BasicProperties/Wronskians.lean` of
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>; there the continuation
`U(b - a, b, e^{±πi} z)` is the principal value at `-z`, so that each sign is stated on one
closed half of the slit plane, while here it is the value on the logarithmic plane and both signs
hold for every `z ≠ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, 13.2.39, 13.2.41 and 13.2.42,
  <https://dlmf.nist.gov/13.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, §10.3, pp. 257–258.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (9.12.4), p. 270.
-/

public section

noncomputable section

open scoped Real

namespace Complex

/-- The trigonometric identity behind the coefficient of `𝐌` in DLMF 13.2.41: for `ε = ±1`,
`e^{-επia} sin(π(b - a)) + e^{επi(b-a)} sin(πa) = sin(πb)`. -/
private theorem exp_mul_sin_add_exp_mul_sin (a b : ℂ) (s : ℤˣ) :
    exp (-((s : ℂ) * a * π * I)) * sin (π * (b - a)) +
      exp ((s : ℂ) * (b - a) * π * I) * sin (π * a) = sin (π * b) := by
  have hsin (x : ℂ) : sin (π * x) = (exp (-(x * π * I)) - exp (x * π * I)) * I / 2 := by
    rw [sin]
    ring_nf
  have hba : exp ((b - a) * π * I) = exp (b * π * I) / exp (a * π * I) := by
    rw [← exp_sub]
    ring_nf
  have hab : exp (-((b - a) * π * I)) = exp (a * π * I) / exp (b * π * I) := by
    rw [← exp_sub]
    ring_nf
  have := exp_ne_zero (a * π * I)
  rw [hsin, hsin, hsin, hab, hba]
  rcases Int.units_eq_one_or s with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
      neg_neg, neg_mul, exp_neg, hba] <;>
    field_simp <;>
    ring

/-- The bracket form of DLMF 13.2.41 with the sign `ε = ±1`, valid for every `b`:
`sin(πb) 𝐌(a, b, e^w) = π (e^{-επia} F(a, b, w) / Γ(b - a) +
e^{επi(b-a)} e^{e^w} F(b - a, b, w + επi) / Γ(a))`. -/
private theorem sin_mul_regularizedHGFun_exp_eq_kummerUBracket (a b w : ℂ) (s : ℤˣ) :
    sin (π * b) * regularizedHGFun {a} {b} (exp w) =
      π * (exp (-((s : ℂ) * a * π * I)) * (Gamma (b - a))⁻¹ * kummerUBracket a b w +
        exp ((s : ℂ) * (b - a) * π * I) * (Gamma a)⁻¹ * exp (exp w) *
          kummerUBracket (b - a) b (w + (s : ℂ) * π * I)) := by
  set ε : ℂ := ((s : ℤ) : ℂ)
  have hε : exp (ε * π * I) = -1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [ε, h, exp_neg]
  -- Kummer's transformation at the point `-e^w = exp (w + επi)`
  have hexp : exp (w + ε * π * I) = -exp w := by rw [exp_add, hε, mul_neg_one]
  have h₁ := regularizedHGFun_singleton_eq_exp_mul a b (exp w)
  have h₂ := regularizedHGFun_singleton_eq_exp_mul (a - b + 1) (2 - b) (exp w)
  rw [show 2 - b - (a - b + 1) = 1 - a by ring] at h₂
  -- the reflection formula for `1 / Γ` and the phases
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hr₁ : π * ((Gamma (b - a))⁻¹ * (Gamma (a - b + 1))⁻¹) = sin (π * (b - a)) := by
    rw [show a - b + 1 = 1 - (b - a) by ring, inv_Gamma_mul_inv_Gamma_one_sub]
    field_simp
  have hr₂ : π * ((Gamma a)⁻¹ * (Gamma (1 - a))⁻¹) = sin (π * a) := by
    rw [inv_Gamma_mul_inv_Gamma_one_sub]
    field_simp
  have hp : exp (-(ε * a * π * I)) + exp (ε * (b - a) * π * I) *
      exp ((1 - b) * (ε * π * I)) = 0 := by
    rw [← exp_add, show ε * (b - a) * π * I + (1 - b) * (ε * π * I) =
      -(ε * a * π * I) + ε * π * I by ring, exp_add, hε]
    ring
  have ht := exp_mul_sin_add_exp_mul_sin a b s
  rw [kummerUBracket_def, kummerUBracket_def, hexp, show b - a - b + 1 = 1 - a by ring,
    mul_add (1 - b), exp_add]
  set α := exp (-(ε * a * π * I))
  set β := exp (ε * (b - a) * π * I)
  linear_combination π * β * (Gamma a)⁻¹ * (Gamma (1 - a))⁻¹ * h₁ -
    π * β * (Gamma (b - a))⁻¹ * (Gamma a)⁻¹ * exp ((1 - b) * w) *
      exp ((1 - b) * (ε * π * I)) * h₂ +
    π * (Gamma (b - a))⁻¹ * (Gamma a)⁻¹ * exp ((1 - b) * w) *
      regularizedHGFun {a - b + 1} {2 - b} (exp w) * hp -
    α * regularizedHGFun {a} {b} (exp w) * hr₁ - β * regularizedHGFun {a} {b} (exp w) * hr₂ -
    regularizedHGFun {a} {b} (exp w) * ht

/-- DLMF 13.2.41 on the logarithmic plane with the sign `ε = ±1`, for all `a`, `b` and `w`. -/
private theorem regularizedHGFun_exp_eq_kummerULog_add_units (a b w : ℂ) (s : ℤˣ) :
    regularizedHGFun {a} {b} (exp w) =
      exp (-((s : ℂ) * a * π * I)) * (Gamma (b - a))⁻¹ * kummerULog a b w +
        exp ((s : ℂ) * (b - a) * π * I) * (Gamma a)⁻¹ * exp (exp w) *
          kummerULog (b - a) b (w + (s : ℂ) * π * I) := by
  have hG : Continuous fun c : ℂ => (Gamma (c - a))⁻¹ := by
    simpa only [Function.comp_def, one_div] using
      differentiable_one_div_Gamma.continuous.comp (continuous_sub_right a)
  -- both sides are continuous in `b`; it suffices to prove the identity off the integers
  refine congrFun (eq_of_forall_ne_intCast (f := fun c => regularizedHGFun {a} {c} (exp w))
    (g := fun c => exp (-((s : ℂ) * a * π * I)) * (Gamma (c - a))⁻¹ * kummerULog a c w +
      exp ((s : ℂ) * (c - a) * π * I) * (Gamma a)⁻¹ * exp (exp w) *
        kummerULog (c - a) c (w + (s : ℂ) * π * I)) (by fun_prop) (by fun_prop)
    fun c hc => ?_) b
  have : sin (π * c) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hc n hn.symm)
  have h := sin_mul_regularizedHGFun_exp_eq_kummerUBracket a c w s
  rw [kummerULog_eq_div_sin a hc, kummerULog_eq_div_sin (c - a) hc]
  field_simp
  linear_combination (norm := ring_nf) h

/-- **The connection formula** DLMF 13.2.41 on the logarithmic plane `z = e^w`, both signs, for
all complex `a`, `b` and `w`:
`𝐌(a, b, e^w) = e^{∓πia} U(a, b, e^w) / Γ(b - a) +
e^{±πi(b-a)} e^{e^w} U(b - a, b, e^{w±πi}) / Γ(a)`,
with `U(a, b, e^w) = Complex.kummerULog a b w`. -/
theorem regularizedHGFun_exp_eq_kummerULog_add (a b w : ℂ) :
    regularizedHGFun {a} {b} (exp w) =
        exp (-(a * π * I)) * (Gamma (b - a))⁻¹ * kummerULog a b w +
          exp ((b - a) * π * I) * (Gamma a)⁻¹ * exp (exp w) *
            kummerULog (b - a) b (w + π * I) ∧
      regularizedHGFun {a} {b} (exp w) =
        exp (a * π * I) * (Gamma (b - a))⁻¹ * kummerULog a b w +
          exp (-((b - a) * π * I)) * (Gamma a)⁻¹ * exp (exp w) *
            kummerULog (b - a) b (w - π * I) := by
  constructor
  · simpa only [Units.val_one, Int.cast_one, one_mul] using
      regularizedHGFun_exp_eq_kummerULog_add_units a b w 1
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_neg, ← sub_eq_add_neg] using regularizedHGFun_exp_eq_kummerULog_add_units a b w (-1)

/-- **The connection formula** DLMF 13.2.41, both signs, for all complex `a`, `b` and every
`z ≠ 0`: `𝐌(a, b, z) = e^{∓πia} U(a, b, z) / Γ(b - a) +
e^{±πi(b-a)} e^z U(b - a, b, e^{±πi} z) / Γ(a)`, where `U(b - a, b, e^{±πi} z)` is Tricomi's
function on the logarithmic plane at `log z ± πi`. -/
theorem regularizedHGFun_eq_kummerU_add (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedHGFun ({a} : Multiset ℂ) ({b} : Multiset ℂ) z =
        cexp (-(a * π * I)) * (Gamma (b - a))⁻¹ * kummerU a b z +
          cexp ((b - a) * π * I) * (Gamma a)⁻¹ * cexp z *
            kummerULog (b - a) b (Complex.log z + π * I) ∧
      regularizedHGFun ({a} : Multiset ℂ) ({b} : Multiset ℂ) z =
        cexp (a * π * I) * (Gamma (b - a))⁻¹ * kummerU a b z +
          cexp (-((b - a) * π * I)) * (Gamma a)⁻¹ * cexp z *
            kummerULog (b - a) b (Complex.log z - π * I) := by
  simpa only [exp_log hz, ← kummerU_def] using regularizedHGFun_exp_eq_kummerULog_add a b (log z)

end Complex
