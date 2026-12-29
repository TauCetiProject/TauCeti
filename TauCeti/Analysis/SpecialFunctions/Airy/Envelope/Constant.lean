/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Envelope
import TauCeti.Analysis.SpecialFunctions.Airy.Envelope.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Monotone
import TauCeti.Analysis.SpecialFunctions.Airy.Product.Bound
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive

/-!
# Olver's constant `λ` for the Airy functions

Olver's error bounds for the Airy-function approximation of the solutions of a differential
equation near a simple turning point are stated with the weight function `E` and the modulus
function `M` of `TauCeti.Analysis.SpecialFunctions.Airy.Envelope`, and with the constant

`λ = sup_x π |x|^{1/2} M(x)²`.

This file proves the bounds on which the error estimates rest: `λ` is finite, with
`1 ≤ λ ≤ 4/3`, and

`π |x|^{1/2} E M |Ai| ≤ 1`,  `π |x|^{1/2} E⁻¹ M |Bi| ≤ 1`

on the real line. Olver's numerical value is `λ = 1.04…`; the bound `4/3` proved here is enough for
the two weighted bounds, which need only `λ ≤ √2` on `[c, ∞)`.

## Main definitions

* `TauCeti.airyEnvConstant`: the constant `λ`.

## Main results

* `Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt`,
  `TauCeti.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt_one`: `π |x|^{1/2} M² < 4/3` on `ℝ`, and
  `π |x|^{1/2} M² < 1` for `x ≤ 0`.
* `Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_le_airyEnvConstant`,
  `TauCeti.one_le_airyEnvConstant`, `TauCeti.airyEnvConstant_le`: `λ` is an upper bound of the set
  it is defined from, and `1 ≤ λ ≤ 4/3`.
* `Real.pi_mul_airyWeight_mul_airyEnvModulus_mul_abs_airyAi_le_one`,
  `Real.pi_mul_inv_airyWeight_mul_airyEnvModulus_mul_abs_airyBi_le_one`: the two weighted bounds
  above.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 11, §2.4.
-/

public section

open Asymptotics Filter Set Topology
open Real

namespace TauCeti

variable {x : ℝ}

/-! ### Pointwise bounds -/

/-- `π |x|^{1/2} M(x)² < 1` for `x ≤ 0`. The left side tends to `1` as `x → −∞`. -/
theorem pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt_one (hx : x ≤ 0) :
    π * √|x| * airyEnvModulus x ^ 2 < 1 := by
  have h := Real.neg_mul_airyModulus_pow_four_lt x
  have hM : airyEnvModulus x ^ 4 ≤ Real.airyModulus x ^ 4 :=
    pow_le_pow_left₀ (airyEnvModulus_pos x).le (Real.airyEnvModulus_le_airyModulus x) 4
  have h' : -x * airyEnvModulus x ^ 4 < (π ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left hM (neg_nonneg.2 hx)).trans_lt h
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg x), abs_of_nonpos hx, one_pow, ← pow_mul,
    mul_assoc]
  exact (mul_lt_mul_of_pos_left h' (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

/-- `π |x|^{1/2} M(x)² < 4/3` for every real `x`. -/
theorem _root_.Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt (x : ℝ) :
    π * √|x| * airyEnvModulus x ^ 2 < 4 / 3 := by
  rcases le_total x 0 with hx | hx
  · exact (pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt_one hx).trans (by norm_num)
  · have h := Real.sqrt_mul_airyAi_mul_airyBi_lt hx
    rw [lt_div_iff₀ (by positivity)] at h
    rw [airyEnvModulus_of_ge (airyCrossing_neg.le.trans hx), abs_of_nonneg hx, Real.sq_sqrt
      (by have := Real.airyAi_pos hx; have := Real.airyBi_pos hx; positivity)]
    linarith

/-! ### The constant `λ` -/

/-- Olver's constant `λ = sup_x π |x|^{1/2} M(x)²` (Olver, Chapter 11, (2.13)), which controls the
error bounds of the Airy approximation at a turning point. -/
noncomputable def airyEnvConstant : ℝ :=
  sSup (range fun x : ℝ ↦ π * √|x| * airyEnvModulus x ^ 2)

/-- The defining supremum of the constant `λ`. -/
theorem airyEnvConstant_def :
    airyEnvConstant = sSup (range fun x : ℝ ↦ π * √|x| * airyEnvModulus x ^ 2) := (rfl)

/-- The function whose supremum is `λ` is bounded above. -/
theorem bddAbove_range_pi_mul_sqrt_abs_mul_airyEnvModulus_sq :
    BddAbove (range fun x : ℝ ↦ π * √|x| * airyEnvModulus x ^ 2) :=
  ⟨4 / 3, forall_mem_range.2 fun x ↦ (Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt x).le⟩

/-- `π |x|^{1/2} M(x)² ≤ λ` for every real `x`. -/
theorem _root_.Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_le_airyEnvConstant (x : ℝ) :
    π * √|x| * airyEnvModulus x ^ 2 ≤ airyEnvConstant :=
  le_csSup bddAbove_range_pi_mul_sqrt_abs_mul_airyEnvModulus_sq (mem_range_self x)

/-- `λ ≤ 4/3`. -/
theorem airyEnvConstant_le : airyEnvConstant ≤ 4 / 3 :=
  csSup_le (range_nonempty _) <| forall_mem_range.2 fun x ↦
    (Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt x).le

/-- `1 ≤ λ`, since `π |x|^{1/2} M(x)² → 1` as `x → −∞`. -/
theorem one_le_airyEnvConstant : 1 ≤ airyEnvConstant := by
  have h := ((isEquivalent_iff_tendsto_one ((eventually_lt_atBot 0).mono fun x hx ↦ by
    have : 0 < -x := neg_pos.2 hx
    positivity)).1 isEquivalent_airyEnvModulus_atBot).pow 2
  rw [one_pow] at h
  refine le_of_tendsto h ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
  refine (Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_le_airyEnvConstant x).trans_eq' ?_
  have hx' : 0 < -x := neg_pos.2 hx
  have hq : ((-x) ^ (-(1 / 4 : ℝ))) ^ 2 = (√(-x))⁻¹ := by
    rw [← Real.rpow_mul_natCast hx'.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hx'.le]
    norm_num
  simp only [Pi.div_apply, div_pow, mul_pow, inv_pow, hq, Real.sq_sqrt Real.pi_pos.le,
    abs_of_neg hx]
  field_simp

/-- The constant `λ` is positive. -/
theorem airyEnvConstant_pos : 0 < airyEnvConstant := one_pos.trans_le one_le_airyEnvConstant

/-! ### The two weighted bounds -/

/-- Right of the crossing point, `π |x|^{1/2} √2 Ai Bi ≤ 1`. -/
private theorem pi_mul_sqrt_abs_mul_sqrt_two_mul_le_one (hx : airyCrossing ≤ x) :
    π * √|x| * (√2 * (Real.airyAi x * Real.airyBi x)) ≤ 1 := by
  have h := Real.pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt x
  have hA := airyAi_pos_of_airyCrossing_le hx
  have hB := hA.trans_le (airyAi_le_airyBi hx)
  rw [airyEnvModulus_of_ge hx, Real.sq_sqrt (by positivity)] at h
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  have h0 : 0 ≤ π * √|x| * (Real.airyAi x * Real.airyBi x) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

/-- `π E M |x|^{1/2} |Ai| ≤ 1` on the real line (Olver, Chapter 11, (2.14)). -/
theorem _root_.Real.pi_mul_airyWeight_mul_airyEnvModulus_mul_abs_airyAi_le_one (x : ℝ) :
    π * airyWeight x * airyEnvModulus x * √|x| * |Real.airyAi x| ≤ 1 := by
  rcases le_total x airyCrossing with hx | hx
  · have h := pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt_one (hx.trans airyCrossing_neg.le)
    have hA := abs_airyAi_le_envAi x
    rw [envAi_def, airyWeight_of_le hx, div_one] at hA
    rw [airyWeight_of_le hx]
    have := mul_le_mul_of_nonneg_left hA
      (by have := (airyEnvModulus_pos x).le; positivity : 0 ≤ π * airyEnvModulus x * √|x|)
    linarith
  · have h := pi_mul_sqrt_abs_mul_sqrt_two_mul_le_one hx
    have hB := envBi_of_ge hx
    rw [envBi_def] at hB
    rw [abs_of_pos (airyAi_pos_of_airyCrossing_le hx), mul_assoc π, hB]
    linarith

/-- `π E⁻¹ M |x|^{1/2} |Bi| ≤ 1` on the real line (Olver, Chapter 11, (2.15)). -/
theorem _root_.Real.pi_mul_inv_airyWeight_mul_airyEnvModulus_mul_abs_airyBi_le_one (x : ℝ) :
    π * (airyWeight x)⁻¹ * airyEnvModulus x * √|x| * |Real.airyBi x| ≤ 1 := by
  rcases le_total x airyCrossing with hx | hx
  · have h := pi_mul_sqrt_abs_mul_airyEnvModulus_sq_lt_one (hx.trans airyCrossing_neg.le)
    have hB := abs_airyBi_le_envBi x
    rw [envBi_def, airyWeight_of_le hx, one_mul] at hB
    rw [airyWeight_of_le hx, inv_one]
    have := mul_le_mul_of_nonneg_left hB
      (by have := (airyEnvModulus_pos x).le; positivity : 0 ≤ π * airyEnvModulus x * √|x|)
    linarith
  · have h := pi_mul_sqrt_abs_mul_sqrt_two_mul_le_one hx
    have hA := envAi_of_ge hx
    rw [envAi_def, div_eq_inv_mul] at hA
    rw [abs_of_pos ((airyAi_pos_of_airyCrossing_le hx).trans_le (airyAi_le_airyBi hx)),
      mul_assoc π, hA]
    linarith

end TauCeti
