/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The modulus–phase forms of the Airy functions and their identities

With the moduli `M = Real.airyModulus`, `N = Real.airyDerivModulus` and the phases
`θ = Real.airyPhase`, `φ = Real.airyDerivPhase`, the Airy functions on the real line are
(DLMF 9.8.1, 9.8.2, 9.8.5, 9.8.6)

`Ai = M sin θ`,  `Bi = M cos θ`,  `Ai′ = N sin φ`,  `Bi′ = N cos φ`.

The phase `θ` was defined by `θ(0) = π/6` and `M² θ′ = −1/π`. Since `−1/π` is the Wronskian
`Ai′ Bi − Ai Bi′`, the derivative of `θ` is that of the angle of the point `(Bi, Ai)`, so the
two functions `(Ai cos θ − Bi sin θ)/M` and `(Ai sin θ + Bi cos θ)/M` have derivative `0`; their
values at `0` are `0` and `1`. The same argument gives the forms of `Ai′`, `Bi′`.

The forms give `tan θ = Ai/Bi` and `tan φ = Ai′/Bi′`, so each phase is the arctangent of the
quotient up to an integer multiple of `π` (DLMF 9.8.4, 9.8.8), and the identities DLMF 9.8.13
and 9.8.15–9.8.19 for the moduli and phases.

## Main results

* `TauCeti.real_airyAi_eq_modulus_mul_sin`, `TauCeti.real_airyBi_eq_modulus_mul_cos`,
  `TauCeti.deriv_real_airyAi_eq_derivModulus_mul_sin`,
  `TauCeti.deriv_real_airyBi_eq_derivModulus_mul_cos`: the four modulus–phase forms.
* `TauCeti.tan_airyPhase`, `TauCeti.tan_airyDerivPhase`: `tan θ = Ai/Bi`, `tan φ = Ai′/Bi′`.
* `TauCeti.exists_int_airyPhase_eq_arctan_add`,
  `TauCeti.exists_int_airyDerivPhase_eq_arctan_add`: `θ = arctan (Ai/Bi) + mπ` where
  `Bi ≠ 0`, and `φ = arctan (Ai′/Bi′) + mπ` where `Bi′ ≠ 0` (DLMF 9.8.4, 9.8.8).
* `Real.airyPhase_pos`: `θ > 0` on `ℝ`.
* `Real.airyDerivPhase_neg`: `φ < 0` on `[0, ∞)`.
* `Real.airyPhase_eq_arctan`, `Real.airyDerivPhase_eq_arctan`: `θ = arctan (Ai/Bi)` and
  `φ = arctan (Ai′/Bi′)` on `[0, ∞)`.
* `Real.tendsto_airyPhase_atTop`, `Real.tendsto_airyDerivPhase_atTop`: `θ → 0` and `φ → 0` at `+∞`.
* `TauCeti.airyModulus_mul_airyDerivModulus_mul_sin_sub`: `M N sin (θ − φ) = 1/π`
  (DLMF 9.8.13); `TauCeti.airyModulus_mul_airyDerivModulus_mul_cos_sub`:
  `M N cos (θ − φ) = M M′`.
* `TauCeti.airyDerivModulus_sq_eq_deriv_airyModulus_sq_add`: `N² = M′² + 1/(π² M²)`, and
  `TauCeti.airyDerivModulus_sq_eq_deriv_airyModulus_sq_add_mul`: `N² = M′² + M² θ′²`
  (DLMF 9.8.15).
* `TauCeti.sq_mul_airyModulus_sq_eq_deriv_airyDerivModulus_sq_add`:
  `x² M² = N′² + x²/(π² N²)`, and
  `TauCeti.sq_mul_airyModulus_sq_eq_deriv_airyDerivModulus_sq_add_mul`:
  `x² M² = N′² + N² φ′²` (DLMF 9.8.16).
* `TauCeti.tan_airyPhase_sub_airyDerivPhase`, `TauCeti.tan_airyPhase_sub_airyDerivPhase'`:
  `tan (θ − φ) = 1/(π M M′) = −M θ′/M′` (DLMF 9.8.17).
* `TauCeti.hasDerivAt_deriv_airyModulus`: `M′′ = x M + 1/(π² M³)`, and
  `TauCeti.airyModulus_sq_differential_equation`: `w = M²` satisfies `w′′′ − 4 x w′ − 2 w = 0`
  (DLMF 9.8.18).
* `TauCeti.airyPhase_differential_equation`:
  `θ′² + θ′′′/(2 θ′) − (3/4) (θ′′/θ′)² = −x` (DLMF 9.8.19).

## References

* NIST Digital Library of Mathematical Functions, §9.8, <https://dlmf.nist.gov/9.8>.

The statements and the proofs of the identities are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Airy/ModulusPhase/ModulusPhaseCoefficients.lean` (`Real.airyAi_eq_modulus_sin`,
`Real.airyBi_eq_modulus_cos`, `Real.airyAiDeriv_eq_modulus_sin`, `Real.airyBiDeriv_eq_modulus_cos`,
`airyPhase_atan_branch`, `airy_modulus_phase_wronskian'`, `airy_modulus_phase_cos`) and
`DLMF/Airy/ModulusPhase/Representations.lean` (`airyDerivPhase_atan_branch`,
`airy_derivModulus_identity`, `airy_modulus_identity`, `airy_phase_difference_tan`,
`airy_modulus_ode`, `airy_phase_ode`). The proof of the four forms through real functions with
derivative `0` replaces the complex exponential of the source. The phase limits use the quotient
limits from `DLMF/Airy/Products.lean` (`tendsto_airyAi_div_airyBi`,
`tendsto_airyAiDeriv_div_airyBiDeriv`).
-/

public section

noncomputable section

open scoped Real

namespace TauCeti

/-! ### The modulus–phase forms -/

/-- `Ai = M sin θ` and `Bi = M cos θ`: the two forms hold at `0`, and `M² θ′ = −1/π` is the
Wronskian `Ai′ Bi − Ai Bi′`. -/
private theorem real_airyAi_airyBi_eq_modulus_mul (x : ℝ) :
    Real.airyAi x = Real.airyModulus x * Real.sin (Real.airyPhase x) ∧
      Real.airyBi x = Real.airyModulus x * Real.cos (Real.airyPhase x) := by
  rw [Real.airyModulus_def]
  refine eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt (x₀ := 0)
    (fun t => (Real.differentiable_airyAi t).hasDerivAt)
    (fun t => (Real.differentiable_airyBi t).hasDerivAt) Real.hasDerivAt_airyPhase
    (fun t => ?_) (fun t => ?_) ?_ ?_ x
  · rw [← Real.airyModulus_sq]
    exact (pow_pos (Real.airyModulus_pos t) 2).ne'
  · have hM := (Real.airyModulus_pos t).ne'
    rw [← Real.airyModulus_sq, ← neg_sub, Real.wronskian_airyAi_airyBi t]
    field_simp
  · rw [← Real.airyModulus_def, airyModulus_zero, airyPhase_zero, Real.sin_pi_div_six]
    ring
  · rw [← Real.airyModulus_def, airyModulus_zero, airyPhase_zero, Real.cos_pi_div_six,
      realAiryBi_zero]
    ring

/-- `Ai′ = N sin φ` and `Bi′ = N cos φ`: the two forms hold at `0`, and `N² φ′ = x/π` is `x`
times the Wronskian `Ai Bi′ − Ai′ Bi`. -/
private theorem deriv_real_airyAi_airyBi_eq_derivModulus_mul (x : ℝ) :
    deriv Real.airyAi x = Real.airyDerivModulus x * Real.sin (Real.airyDerivPhase x) ∧
      deriv Real.airyBi x = Real.airyDerivModulus x * Real.cos (Real.airyDerivPhase x) := by
  rw [Real.airyDerivModulus_def]
  refine eq_sqrt_mul_sin_and_eq_sqrt_mul_cos_of_hasDerivAt (x₀ := 0)
    Real.hasDerivAt_deriv_airyAi Real.hasDerivAt_deriv_airyBi Real.hasDerivAt_airyDerivPhase
    (fun t => ?_) (fun t => ?_) ?_ ?_ x
  · rw [← Real.airyDerivModulus_sq]
    exact (pow_pos (Real.airyDerivModulus_pos t) 2).ne'
  · have hN := (Real.airyDerivModulus_pos t).ne'
    have hW : π * (Real.airyAi t * deriv Real.airyBi t - deriv Real.airyAi t * Real.airyBi t) =
        1 := by
      rw [Real.wronskian_airyAi_airyBi, mul_inv_cancel₀ Real.pi_ne_zero]
    rw [← Real.airyDerivModulus_sq]
    field_simp
    linear_combination -t * hW
  · rw [← Real.airyDerivModulus_def, airyDerivModulus_zero, airyDerivPhase_zero, Real.sin_neg,
      Real.sin_pi_div_six]
    ring
  · rw [← Real.airyDerivModulus_def, airyDerivModulus_zero, airyDerivPhase_zero, Real.cos_neg,
      Real.cos_pi_div_six, deriv_realAiryBi_zero]
    ring

/-- **DLMF 9.8.1**: `Ai(x) = M(x) sin θ(x)` for every real `x`. -/
theorem real_airyAi_eq_modulus_mul_sin (x : ℝ) :
    Real.airyAi x = Real.airyModulus x * Real.sin (Real.airyPhase x) :=
  (real_airyAi_airyBi_eq_modulus_mul x).1

/-- **DLMF 9.8.2**: `Bi(x) = M(x) cos θ(x)` for every real `x`. -/
theorem real_airyBi_eq_modulus_mul_cos (x : ℝ) :
    Real.airyBi x = Real.airyModulus x * Real.cos (Real.airyPhase x) :=
  (real_airyAi_airyBi_eq_modulus_mul x).2

/-- **DLMF 9.8.5**: `Ai′(x) = N(x) sin φ(x)` for every real `x`. -/
theorem deriv_real_airyAi_eq_derivModulus_mul_sin (x : ℝ) :
    deriv Real.airyAi x = Real.airyDerivModulus x * Real.sin (Real.airyDerivPhase x) :=
  (deriv_real_airyAi_airyBi_eq_derivModulus_mul x).1

/-- **DLMF 9.8.6**: `Bi′(x) = N(x) cos φ(x)` for every real `x`. -/
theorem deriv_real_airyBi_eq_derivModulus_mul_cos (x : ℝ) :
    deriv Real.airyBi x = Real.airyDerivModulus x * Real.cos (Real.airyDerivPhase x) :=
  (deriv_real_airyAi_airyBi_eq_derivModulus_mul x).2

/-- `tan θ = Ai/Bi`. At a zero of `Bi` both sides are the junk value `0`. -/
theorem tan_airyPhase (x : ℝ) :
    Real.tan (Real.airyPhase x) = Real.airyAi x / Real.airyBi x := by
  rw [Real.tan_eq_sin_div_cos, real_airyAi_eq_modulus_mul_sin x, real_airyBi_eq_modulus_mul_cos x,
    mul_div_mul_left _ _ (Real.airyModulus_pos x).ne']

/-- `tan φ = Ai′/Bi′`. At a zero of `Bi′` both sides are the junk value `0`. -/
theorem tan_airyDerivPhase (x : ℝ) :
    Real.tan (Real.airyDerivPhase x) = deriv Real.airyAi x / deriv Real.airyBi x := by
  rw [Real.tan_eq_sin_div_cos, deriv_real_airyAi_eq_derivModulus_mul_sin x,
    deriv_real_airyBi_eq_derivModulus_mul_cos x,
    mul_div_mul_left _ _ (Real.airyDerivModulus_pos x).ne']

/-- **DLMF 9.8.4**: where `Bi(x) ≠ 0`, the phase is `θ(x) = arctan (Ai(x)/Bi(x)) + mπ` for an
integer `m`. The integer depends on `x`: `θ` is continuous, and the arctangent jumps at the
zeros of `Bi`. -/
theorem exists_int_airyPhase_eq_arctan_add {x : ℝ} (hx : Real.airyBi x ≠ 0) :
    ∃ m : ℤ, Real.airyPhase x = Real.arctan (Real.airyAi x / Real.airyBi x) + m * π := by
  rw [← tan_airyPhase]
  refine Real.exists_int_eq_arctan_tan_add fun h => hx ?_
  rw [real_airyBi_eq_modulus_mul_cos, h, mul_zero]

/-- **DLMF 9.8.8**: where `Bi′(x) ≠ 0`, the phase is `φ(x) = arctan (Ai′(x)/Bi′(x)) + mπ` for
an integer `m`. -/
theorem exists_int_airyDerivPhase_eq_arctan_add {x : ℝ} (hx : deriv Real.airyBi x ≠ 0) :
    ∃ m : ℤ, Real.airyDerivPhase x =
      Real.arctan (deriv Real.airyAi x / deriv Real.airyBi x) + m * π := by
  rw [← tan_airyDerivPhase]
  refine Real.exists_int_eq_arctan_tan_add fun h => hx ?_
  rw [deriv_real_airyBi_eq_derivModulus_mul_cos, h, mul_zero]

/-- `θ(x) > 0` for every real `x`. -/
theorem _root_.Real.airyPhase_pos (x : ℝ) : 0 < Real.airyPhase x := by
  have h0 : 0 < Real.airyPhase 0 := by rw [airyPhase_zero]; positivity
  rcases le_total x 0 with hx | hx
  · exact h0.trans_le (strictAnti_airyPhase.antitone hx)
  refine isPreconnected_Ici.lt_of_ne differentiable_airyPhase.continuous.continuousOn
    ?_ ⟨0, Set.self_mem_Ici, h0⟩ (Set.mem_Ici.mpr hx)
  intro y hy hy0
  refine (Real.airyAi_pos hy).ne' ?_
  rw [real_airyAi_eq_modulus_mul_sin, hy0, Real.sin_zero, mul_zero]

end TauCeti

namespace Real

open Filter Set TauCeti
open scoped Topology

/-- `φ(x) < 0` for `x ≥ 0`. -/
theorem airyDerivPhase_neg {x : ℝ} (hx : 0 ≤ x) : airyDerivPhase x < 0 := by
  have h0 : airyDerivPhase 0 < 0 := by
    rw [airyDerivPhase_zero, neg_lt_zero]
    positivity
  -- `φ` is continuous and has no zero on `[0, ∞)`, since `Ai′ = N sin φ < 0` there.
  refine isPreconnected_Ici.gt_of_ne differentiable_airyDerivPhase.continuous.continuousOn
    ?_ ⟨0, self_mem_Ici, h0⟩ (mem_Ici.mpr hx)
  intro y hy hy0
  refine (deriv_airyAi_neg hy).ne ?_
  rw [deriv_real_airyAi_eq_derivModulus_mul_sin, hy0, sin_zero, mul_zero]

/-- `θ(x) = arctan (Ai(x)/Bi(x))` for `x ≥ 0`: the integer in DLMF 9.8.4 is `0` there. -/
theorem airyPhase_eq_arctan {x : ℝ} (hx : 0 ≤ x) :
    airyPhase x = arctan (airyAi x / airyBi x) := by
  rw [← tan_airyPhase, arctan_tan]
  · linarith [airyPhase_pos x, pi_pos]
  · linarith [airyPhase_le_pi_div_six_iff.2 hx, pi_pos]

/-- `φ(x) = arctan (Ai′(x)/Bi′(x))` for `x ≥ 0`: the integer in DLMF 9.8.8 is `0` there. -/
theorem airyDerivPhase_eq_arctan {x : ℝ} (hx : 0 ≤ x) :
    airyDerivPhase x = arctan (deriv airyAi x / deriv airyBi x) := by
  rw [← tan_airyDerivPhase, arctan_tan]
  · linarith [neg_pi_div_six_le_airyDerivPhase x, pi_pos]
  · linarith [airyDerivPhase_neg hx, pi_pos]

/-- `θ(x) → 0` as `x → +∞`. -/
theorem tendsto_airyPhase_atTop : Tendsto airyPhase atTop (𝓝 0) := by
  have h := (continuous_arctan.tendsto' 0 0 arctan_zero).comp
    (tendsto_airyAi_atTop.div_atTop tendsto_airyBi_atTop)
  exact h.congr' ((eventually_ge_atTop 0).mono fun x hx ↦ (airyPhase_eq_arctan hx).symm)

/-- `φ(x) → 0` as `x → +∞`. -/
theorem tendsto_airyDerivPhase_atTop : Tendsto airyDerivPhase atTop (𝓝 0) := by
  -- `Ai′ → 0` and `Bi′ → ∞`.
  have h := (continuous_arctan.tendsto' 0 0 arctan_zero).comp
    (tendsto_deriv_airyAi_atTop.div_atTop tendsto_deriv_airyBi_atTop)
  exact h.congr' ((eventually_ge_atTop 0).mono fun x hx ↦ (airyDerivPhase_eq_arctan hx).symm)

end Real

namespace TauCeti

/-! ### Identities between the moduli and the phases -/

/-- `M M′ = Ai Ai′ + Bi Bi′`. -/
theorem airyModulus_mul_deriv_airyModulus (x : ℝ) :
    Real.airyModulus x * deriv Real.airyModulus x =
      Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x := by
  rw [(Real.hasDerivAt_airyModulus x).deriv, mul_div_cancel₀ _ (Real.airyModulus_pos x).ne']

/-- **DLMF 9.8.13**: `M N sin (θ − φ) = 1/π`. -/
theorem airyModulus_mul_airyDerivModulus_mul_sin_sub (x : ℝ) :
    Real.airyModulus x * Real.airyDerivModulus x *
      Real.sin (Real.airyPhase x - Real.airyDerivPhase x) = π⁻¹ := by
  rw [Real.sin_sub, ← Real.wronskian_airyAi_airyBi x, real_airyAi_eq_modulus_mul_sin x,
    real_airyBi_eq_modulus_mul_cos x, deriv_real_airyAi_eq_derivModulus_mul_sin x,
    deriv_real_airyBi_eq_derivModulus_mul_cos x]
  ring

/-- `M N cos (θ − φ) = M M′`, the companion of DLMF 9.8.13. -/
theorem airyModulus_mul_airyDerivModulus_mul_cos_sub (x : ℝ) :
    Real.airyModulus x * Real.airyDerivModulus x *
        Real.cos (Real.airyPhase x - Real.airyDerivPhase x) =
      Real.airyModulus x * deriv Real.airyModulus x := by
  rw [Real.cos_sub, airyModulus_mul_deriv_airyModulus, real_airyAi_eq_modulus_mul_sin x,
    real_airyBi_eq_modulus_mul_cos x, deriv_real_airyAi_eq_derivModulus_mul_sin x,
    deriv_real_airyBi_eq_derivModulus_mul_cos x]
  ring

/-- **DLMF 9.8.15**: `N² = M′² + 1/(π² M²)`. -/
theorem airyDerivModulus_sq_eq_deriv_airyModulus_sq_add (x : ℝ) :
    Real.airyDerivModulus x ^ 2 =
      deriv Real.airyModulus x ^ 2 + (π ^ 2 * Real.airyModulus x ^ 2)⁻¹ := by
  have hM := (Real.airyModulus_pos x).ne'
  have h := Real.airyModulus_sq_mul_airyDerivModulus_sq x
  rw [← airyModulus_mul_deriv_airyModulus] at h
  have hπ : π ^ 2 * π⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow]
  field_simp
  linear_combination π ^ 2 * h + hπ

/-- **DLMF 9.8.15**: `N² = M′² + M² θ′²`. -/
theorem airyDerivModulus_sq_eq_deriv_airyModulus_sq_add_mul (x : ℝ) :
    Real.airyDerivModulus x ^ 2 =
      deriv Real.airyModulus x ^ 2 + Real.airyModulus x ^ 2 * deriv Real.airyPhase x ^ 2 := by
  have hM := (Real.airyModulus_pos x).ne'
  rw [airyDerivModulus_sq_eq_deriv_airyModulus_sq_add, (Real.hasDerivAt_airyPhase x).deriv]
  field_simp

/-- **DLMF 9.8.16**: `x² M² = N′² + x²/(π² N²)`. -/
theorem sq_mul_airyModulus_sq_eq_deriv_airyDerivModulus_sq_add (x : ℝ) :
    x ^ 2 * Real.airyModulus x ^ 2 =
      deriv Real.airyDerivModulus x ^ 2 + x ^ 2 / (π ^ 2 * Real.airyDerivModulus x ^ 2) := by
  have hN := (Real.airyDerivModulus_pos x).ne'
  have h := Real.airyModulus_sq_mul_airyDerivModulus_sq x
  have h' := Real.airyDerivModulus_mul_deriv_airyDerivModulus x
  rw [airyModulus_mul_deriv_airyModulus] at h'
  have hπ : π ^ 2 * π⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow]
  rw [← mul_left_cancel_iff_of_pos (pow_pos (Real.airyDerivModulus_pos x) 2)]
  field_simp
  linear_combination x ^ 2 * π ^ 2 * h - π ^ 2 *
    (Real.airyDerivModulus x * deriv Real.airyDerivModulus x +
      x * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x)) * h' +
    x ^ 2 * hπ

/-- **DLMF 9.8.16**: `x² M² = N′² + N² φ′²`. -/
theorem sq_mul_airyModulus_sq_eq_deriv_airyDerivModulus_sq_add_mul (x : ℝ) :
    x ^ 2 * Real.airyModulus x ^ 2 = deriv Real.airyDerivModulus x ^ 2 +
      Real.airyDerivModulus x ^ 2 * deriv Real.airyDerivPhase x ^ 2 := by
  have hN := (Real.airyDerivModulus_pos x).ne'
  rw [sq_mul_airyModulus_sq_eq_deriv_airyDerivModulus_sq_add,
    (Real.hasDerivAt_airyDerivPhase x).deriv]
  field_simp

/-- **DLMF 9.8.17**: `tan (θ − φ) = 1/(π M M′)`. At a zero of `M′` both sides are the junk
value `0`. -/
theorem tan_airyPhase_sub_airyDerivPhase (x : ℝ) :
    Real.tan (Real.airyPhase x - Real.airyDerivPhase x) =
      (π * Real.airyModulus x * deriv Real.airyModulus x)⁻¹ := by
  have hMN : Real.airyModulus x * Real.airyDerivModulus x ≠ 0 :=
    (mul_pos (Real.airyModulus_pos x) (Real.airyDerivModulus_pos x)).ne'
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left _ _ hMN,
    airyModulus_mul_airyDerivModulus_mul_sin_sub, airyModulus_mul_airyDerivModulus_mul_cos_sub,
    mul_assoc, mul_inv, div_eq_mul_inv]

/-- **DLMF 9.8.17**: `tan (θ − φ) = −M θ′/M′`. At a zero of `M′` both sides are the junk value
`0`. -/
theorem tan_airyPhase_sub_airyDerivPhase' (x : ℝ) :
    Real.tan (Real.airyPhase x - Real.airyDerivPhase x) =
      -(Real.airyModulus x * deriv Real.airyPhase x) / deriv Real.airyModulus x := by
  have hM := (Real.airyModulus_pos x).ne'
  rw [tan_airyPhase_sub_airyDerivPhase, (Real.hasDerivAt_airyPhase x).deriv]
  field_simp

/-! ### Differential equations of the modulus and the phase -/

/-- The derivative of `M²` is `2 (Ai Ai′ + Bi Bi′)`. -/
theorem hasDerivAt_airyModulus_sq (x : ℝ) :
    HasDerivAt (fun t => Real.airyModulus t ^ 2)
      (2 * (Real.airyAi x * deriv Real.airyAi x + Real.airyBi x * deriv Real.airyBi x)) x := by
  rw [funext Real.airyModulus_sq]
  exact (((Real.differentiable_airyAi x).hasDerivAt.pow 2).add
    ((Real.differentiable_airyBi x).hasDerivAt.pow 2)).congr_deriv (by ring)

/-- The derivative of `Ai Ai′ + Bi Bi′` is `N² + x M²`, by Airy's equation. -/
theorem hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv (x : ℝ) :
    HasDerivAt
      (fun t => Real.airyAi t * deriv Real.airyAi t + Real.airyBi t * deriv Real.airyBi t)
      (Real.airyDerivModulus x ^ 2 + x * Real.airyModulus x ^ 2) x := by
  rw [Real.airyDerivModulus_sq, Real.airyModulus_sq]
  exact (((Real.differentiable_airyAi x).hasDerivAt.mul (Real.hasDerivAt_deriv_airyAi x)).add
    ((Real.differentiable_airyBi x).hasDerivAt.mul (Real.hasDerivAt_deriv_airyBi x))).congr_deriv
      (by ring)

/-- **DLMF 9.8.18**: `M′′ = x M + 1/(π² M³)`. -/
theorem hasDerivAt_deriv_airyModulus (x : ℝ) :
    HasDerivAt (deriv Real.airyModulus)
      (x * Real.airyModulus x + (π ^ 2 * Real.airyModulus x ^ 3)⁻¹) x := by
  have hM := (Real.airyModulus_pos x).ne'
  rw [funext fun t => (Real.hasDerivAt_airyModulus t).deriv]
  refine ((hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv x).div
    (Real.hasDerivAt_airyModulus x) hM).congr_deriv ?_
  have h := Real.airyModulus_sq_mul_airyDerivModulus_sq x
  have hπ : π ^ 2 * π⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow]
  field_simp
  linear_combination π ^ 2 * h + hπ

/-- **DLMF 9.8.18**: `w = M²` satisfies `w′′′ − 4 x w′ − 2 w = 0`. -/
theorem airyModulus_sq_differential_equation (x : ℝ) :
    deriv^[3] (fun t => Real.airyModulus t ^ 2) x -
      4 * x * deriv (fun t => Real.airyModulus t ^ 2) x - 2 * Real.airyModulus x ^ 2 = 0 := by
  have h1 : deriv (fun t => Real.airyModulus t ^ 2) = fun t =>
      2 * (Real.airyAi t * deriv Real.airyAi t + Real.airyBi t * deriv Real.airyBi t) :=
    funext fun t => (hasDerivAt_airyModulus_sq t).deriv
  have h2 : deriv (fun t =>
      2 * (Real.airyAi t * deriv Real.airyAi t + Real.airyBi t * deriv Real.airyBi t)) =
        fun t => 2 * (Real.airyDerivModulus t ^ 2 + t * Real.airyModulus t ^ 2) :=
    funext fun t => ((hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv t).const_mul 2).deriv
  have h3 : HasDerivAt
      (fun t => 2 * (Real.airyDerivModulus t ^ 2 + t * Real.airyModulus t ^ 2)) _ x :=
    (((Real.hasDerivAt_airyDerivModulus x).pow 2).add
      ((hasDerivAt_id' x).mul (hasDerivAt_airyModulus_sq x))).const_mul 2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1, h2]
  rw [h3.deriv]
  have hN := (Real.airyDerivModulus_pos x).ne'
  field_simp
  ring

/-- **DLMF 9.8.19**: `θ′² + θ′′′/(2 θ′) − (3/4) (θ′′/θ′)² = −x`. -/
theorem airyPhase_differential_equation (x : ℝ) :
    deriv Real.airyPhase x ^ 2 + deriv^[3] Real.airyPhase x / (2 * deriv Real.airyPhase x) -
      3 / 4 * (deriv^[2] Real.airyPhase x / deriv Real.airyPhase x) ^ 2 = -x := by
  have hM (t : ℝ) : π * Real.airyModulus t ^ 2 ≠ 0 :=
    (mul_pos Real.pi_pos (pow_pos (Real.airyModulus_pos t) 2)).ne'
  have h1 : deriv Real.airyPhase = fun t => -(π * Real.airyModulus t ^ 2)⁻¹ :=
    funext fun t => (Real.hasDerivAt_airyPhase t).deriv
  have h2 : deriv (fun t => -(π * Real.airyModulus t ^ 2)⁻¹) = fun t =>
      π * (2 * (Real.airyAi t * deriv Real.airyAi t + Real.airyBi t * deriv Real.airyBi t)) /
        (π * Real.airyModulus t ^ 2) ^ 2 :=
    funext fun t => ((((hasDerivAt_airyModulus_sq t).const_mul π).inv (hM t)).neg.congr_deriv
      (by ring)).deriv
  have h3 : HasDerivAt (fun t =>
      π * (2 * (Real.airyAi t * deriv Real.airyAi t + Real.airyBi t * deriv Real.airyBi t)) /
        (π * Real.airyModulus t ^ 2) ^ 2) _ x :=
    (((hasDerivAt_airyAi_mul_deriv_add_airyBi_mul_deriv x).const_mul 2).const_mul π).div
      (((hasDerivAt_airyModulus_sq x).const_mul π).pow 2) (pow_ne_zero 2 (hM x))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1, h2]
  rw [h3.deriv]
  have h := Real.airyModulus_sq_mul_airyDerivModulus_sq x
  have hM' := (Real.airyModulus_pos x).ne'
  have hπ : π ^ 2 * π⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.pi_ne_zero, one_pow]
  field_simp
  linear_combination -4 * Real.airyModulus x ^ 2 * (π ^ 2 * h + hπ)

end TauCeti
