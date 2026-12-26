/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions

import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LargeArgument

/-!
# The expansions of Weber's functions in the adjacent sectors

The large-argument expansion DLMF 12.9.1 of Weber's function `U(a, z)` holds in
`|arg z| ≤ 3π/4 − δ`, and that of `V(a, z)`, DLMF 12.9.2, in `|arg z| ≤ π/4 − δ`. Each involves a
single exponential. This file proves the expansions DLMF 12.9.3 and 12.9.4, which continue them to
sectors beyond these. There both exponentials `e^{∓z²/4}` occur and exchange dominance:

* `U(a, z) ∼ e^{−z²/4} z^{−a−½} ∑ (−1)^s (½ + a)_{2s} / (s! (2z²)^s)
  ± i √(2π)/Γ(½ + a) e^{∓iπa} e^{z²/4} z^{a−½} ∑ (½ − a)_{2s} / (s! (2z²)^s)`
  in `π/4 + δ ≤ ± ph z ≤ 5π/4 − δ`;
* `V(a, z) ∼ √(2/π) e^{z²/4} z^{a−½} ∑ (½ − a)_{2s} / (s! (2z²)^s)
  ± i/Γ(½ − a) e^{−z²/4} z^{−a−½} ∑ (−1)^s (½ + a)_{2s} / (s! (2z²)^s)`
  in `−π/4 + δ ≤ ± ph z ≤ 3π/4 − δ`.

The sectors for `U` cross the negative axis, the cut of the principal powers. So the statements are
in the logarithmic coordinate `w`, `z = e^w`: the power `z^c` is `e^{cw}`, the phase `ph z` is
`Im w` without reduction modulo `2π`, and `z → ∞` is `Re w → +∞`. The remainder after `N` terms of
both sums is bounded by the sum of the moduli of the two exponential factors times
`|z|^{−2N} = e^{−2N Re w}`. All constants are entire in `a`, and the statements hold at the zeros of
the reciprocal Gamma factors as well, where one of the two exponentials drops out.

The connection formula DLMF 12.2.19 expresses `U(a, z)` by `U(a, −z)` and `U(−a, ∓iz)`, and
DLMF 12.2.20 expresses `V(a, z)` by `U(a, z)` and `U(−a, ∓iz)`. In the sectors above all of these
arguments lie in the principal sector of DLMF 12.9.1.

## Main results

* `TauCeti.isBigO_parabolicCylinderU_adjacent_sub_sum`: the expansions DLMF 12.9.3 of `U`.
* `TauCeti.isBigO_parabolicCylinderV_adjacent_sub_sum`: the expansions DLMF 12.9.4 of `V`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.9(i)](https://dlmf.nist.gov/12.9.i),
  equations 12.9.3 and 12.9.4.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.52, pp. 348–349. The proof for `U` follows this derivation from the principal
  sector by the connection formula.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §10.6,
  equations (10.6.7) and (10.6.8), pp. 292–293.
-/

public section

open Asymptotics Bornology Complex Filter Set
open scoped Nat Real

namespace TauCeti

/-! ### The principal sector in the logarithmic coordinate -/

/-- The factor `e^{−z²/4} z^{−a−½}` of the expansion of `U`, at `z = e^w`. -/
private noncomputable def weberFactor (a w : ℂ) : ℂ := cexp (-cexp (2 * w) / 4 - (a + 1 / 2) * w)

/-- The truncated sum of the expansion of `U`, at `z = e^w`. -/
private noncomputable def weberSum (a : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ s ∈ Finset.range N, (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s) *
    cexp (-(2 * s) * w)

/-- The expansion DLMF 12.9.1 of `U`, at `z = e^w` and solved for `U`. -/
private theorem isBigO_parabolicCylinderU_exp_sub (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun w => parabolicCylinderU a (cexp w) - weberFactor a w * weberSum a N w)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 4 - δ}]
        fun w => ‖weberFactor a w‖ * Real.exp (-(2 * N) * w.re) := by
  have hlog {w : ℂ} (hw : |w.im| ≤ 3 * π / 4 - δ) : log (cexp w) = w := by
    have := abs_le.1 hw
    exact log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hexp : Tendsto cexp (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 4 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}) :=
    tendsto_exp_comap_re_atTop.inf <| tendsto_principal_principal.2 fun w hw => by
      rw [mem_ofPred_eq, ← log_im, hlog hw]
      exact hw
  refine ((isBigO_refl (weberFactor a) _).norm_right.mul
    ((isBigO_parabolicCylinderU_sub_sum a hδ N).comp_tendsto hexp)).congr' ?_ ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    have hfactor : weberFactor a w * (cexp (cexp w ^ 2 / 4) * cexp w ^ (a + 1 / 2)) = 1 := by
      rw [cpow_def_of_ne_zero (exp_ne_zero w), hlog hw, weberFactor, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_natCast_mul, Nat.cast_ofNat, ← Complex.exp_zero]
      ring_nf
    have hsum : ∑ s ∈ Finset.range N, (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) /
        (s ! * (2 * cexp w ^ 2) ^ s) = weberSum a N w := by
      rw [weberSum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, ← pow_mul, ← Complex.exp_natCast_mul, neg_mul, Complex.exp_neg, ← mul_assoc,
        ← div_div, div_eq_mul_inv _ (cexp _)]
      norm_cast
    simp only [Function.comp_apply]
    rw [hsum, mul_sub, ← mul_assoc, hfactor, one_mul]
  · refine Eventually.of_forall fun w => ?_
    simp only [Function.comp_apply]
    rw [norm_exp, ← Real.exp_mul, mul_comm w.re]

/-- The expansion of `U(a, e^{−iη} z)` at `z = e^w`, in the sector `|ph z − η| ≤ 3π/4 − δ`. -/
private theorem isBigO_parabolicCylinderU_exp_sub_mul_I_sub (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (η : ℝ) :
    (fun w => parabolicCylinderU a (cexp (w - η * I)) -
        weberFactor a (w - η * I) * weberSum a N (w - η * I))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im - η| ≤ 3 * π / 4 - δ}]
        fun w => ‖weberFactor a (w - η * I)‖ * Real.exp (-(2 * N) * w.re) := by
  have hshift : Tendsto (fun w : ℂ => w - η * I)
      (comap re atTop ⊓ 𝓟 {w | |w.im - η| ≤ 3 * π / 4 - δ})
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 4 - δ}) := by
    refine Tendsto.inf (tendsto_comap_iff.2 ?_) (tendsto_principal_principal.2 fun w hw => ?_)
    · simpa [Function.comp_def] using tendsto_comap (f := re) (x := atTop)
    · simpa using hw
  simpa [Function.comp_def] using (isBigO_parabolicCylinderU_exp_sub a hδ N).comp_tendsto hshift

/-! ### Rotation by a half turn and by a quarter turn -/

section Rotation

variable {σ : ℝ}

private theorem cexp_sign_mul_pi_mul_I (hσ : σ = 1 ∨ σ = -1) : cexp (σ * π * I) = -1 := by
  rcases hσ with rfl | rfl
  · simp
  · simp [Complex.exp_neg]

private theorem cexp_sign_mul_pi_div_two_mul_I (hσ : σ = 1 ∨ σ = -1) :
    cexp (σ * (π / 2) * I) = σ * I := by
  rcases hσ with rfl | rfl
  · simp [exp_pi_div_two_mul_I]
  · simp [Complex.exp_neg, exp_pi_div_two_mul_I]

private theorem sign_mul_I_mul_cexp (hσ : σ = 1 ∨ σ = -1) (c : ℂ) :
    σ * I * cexp c = cexp (σ * (π / 2) * I + c) := by
  rw [Complex.exp_add, cexp_sign_mul_pi_div_two_mul_I hσ]

/-- The expansion of `U(a, −z)` at `z = e^w`, in terms of the exponential factor at `z`. -/
private theorem isBigO_parabolicCylinderU_neg_exp_sub (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hσ : σ = 1 ∨ σ = -1) :
    (fun w => parabolicCylinderU a (-cexp w) -
        σ * I * cexp (σ * I * π * a) * weberFactor a w * weberSum a N w)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im - σ * π| ≤ 3 * π / 4 - δ}]
        fun w => ‖weberFactor a w‖ * Real.exp (-(2 * N) * w.re) := by
  have hπ := cexp_sign_mul_pi_mul_I hσ
  have hz (w : ℂ) : cexp (w - (σ * π : ℝ) * I) = -cexp w := by
    rw [Complex.exp_sub, ofReal_mul, hπ, div_neg, div_one]
  have hfactor (w : ℂ) : weberFactor a (w - (σ * π : ℝ) * I) =
      σ * I * cexp (σ * I * π * a) * weberFactor a w := by
    have hsq : cexp (2 * (w - (σ * π : ℝ) * I)) = cexp (2 * w) := by
      rw [two_mul, Complex.exp_add, hz, neg_mul_neg, ← Complex.exp_add, ← two_mul]
    rw [weberFactor, weberFactor, hsq, sign_mul_I_mul_cexp hσ, ← Complex.exp_add]
    push_cast
    ring_nf
  have hsum (w : ℂ) : weberSum a N (w - (σ * π : ℝ) * I) = weberSum a N w := by
    rw [weberSum, weberSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [show -(2 * s : ℂ) * (w - (σ * π : ℝ) * I) = -(2 * s) * w + (2 * s : ℕ) * (σ * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_natCast_mul, hπ, pow_mul, neg_one_sq, one_pow,
      mul_one]
  have h := isBigO_parabolicCylinderU_exp_sub_mul_I_sub a hδ N (σ * π)
  simp only [hz, hfactor, hsum] at h
  refine h.trans (IsBigO.of_bound ‖(σ * I * cexp (σ * I * π * a) : ℂ)‖ (.of_forall fun w => ?_))
  rw [norm_mul (_ * _ * _) (weberFactor a w), mul_assoc, norm_mul, norm_norm]

/-- The expansion of `U(−a, ∓iz)` at `z = e^w`, in terms of the exponential factor
`e^{z²/4} z^{a−½}`. -/
private theorem isBigO_parabolicCylinderU_neg_mul_I_exp_sub (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hσ : σ = 1 ∨ σ = -1) :
    (fun w => parabolicCylinderU (-a) (-σ * I * cexp w) -
        cexp (-σ * I * π * (a / 2 - 1 / 4)) * cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) *
          ∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s) *
            cexp (-(2 * s) * w))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im - σ * (π / 2)| ≤ 3 * π / 4 - δ}]
        fun w => ‖cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w)‖ * Real.exp (-(2 * N) * w.re) := by
  have hπ := cexp_sign_mul_pi_mul_I hσ
  have hz (w : ℂ) : cexp (w - (σ * (π / 2) : ℝ) * I) = -σ * I * cexp w := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg]
    push_cast
    rw [cexp_sign_mul_pi_div_two_mul_I hσ]
    rcases hσ with rfl | rfl <;> simp [mul_comm]
  have hfactor (w : ℂ) : weberFactor (-a) (w - (σ * (π / 2) : ℝ) * I) =
      cexp (-σ * I * π * (a / 2 - 1 / 4)) * cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) := by
    have hsq : cexp (2 * (w - (σ * (π / 2) : ℝ) * I)) = -cexp (2 * w) := by
      rw [show 2 * (w - (σ * (π / 2) : ℝ) * I) = 2 * w - σ * π * I by push_cast; ring,
        Complex.exp_sub, hπ, div_neg, div_one]
    rw [weberFactor, hsq, ← Complex.exp_add]
    push_cast
    ring_nf
  have hsum (w : ℂ) : weberSum (-a) N (w - (σ * (π / 2) : ℝ) * I) =
      ∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s) *
        cexp (-(2 * s) * w) := by
    rw [weberSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsign : (-1 : ℂ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [show -(2 * s : ℂ) * (w - (σ * (π / 2) : ℝ) * I) = -(2 * s) * w + s * (σ * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_natCast_mul, hπ, ← sub_eq_add_neg]
    linear_combination (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s) *
      cexp (-(2 * s) * w) * hsign
  have h := isBigO_parabolicCylinderU_exp_sub_mul_I_sub (-a) hδ N (σ * (π / 2))
  simp only [hz, hfactor, hsum] at h
  refine h.trans (IsBigO.of_bound ‖cexp (-σ * I * π * (a / 2 - 1 / 4))‖ (.of_forall fun w => ?_))
  rw [norm_mul (cexp _) (cexp _), mul_assoc, norm_mul, norm_norm]

end Rotation

/-! ### The adjacent sectors -/

/-- **The expansions of `U` in the adjacent sectors** (DLMF 12.9.3): for every complex `a`, every
sign `σ = ±1`, every `δ > 0` and every `N`, as `z = e^w → ∞` in `π/4 + δ ≤ σ Im w ≤ 5π/4 − δ`,
`U(a, z)` is
`e^{−z²/4} z^{−a−½} ∑_{s<N} (−1)^s (½ + a)_{2s} / (s! 2^s) z^{−2s}
+ σ i √(2π)/Γ(½ + a) e^{−σiπa} e^{z²/4} z^{a−½} ∑_{s<N} (½ − a)_{2s} / (s! 2^s) z^{−2s}`
up to `O((|e^{−z²/4} z^{−a−½}| + |e^{z²/4} z^{a−½}|) |z|^{−2N})`, where `z^c` is `e^{cw}`. -/
theorem isBigO_parabolicCylinderU_adjacent_sub_sum (a : ℂ) {σ δ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 < δ) (N : ℕ) :
    (fun w : ℂ => parabolicCylinderU a (cexp w) -
        cexp (-cexp (2 * w) / 4 - (a + 1 / 2) * w) *
          ∑ s ∈ Finset.range N, (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) /
            (s ! * 2 ^ s) * cexp (-(2 * s) * w) -
        σ * I * √(2 * π) / Gamma (1 / 2 + a) * cexp (-σ * I * π * a) *
          cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) *
          ∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s) *
            cexp (-(2 * s) * w))
      =O[comap re atTop ⊓ 𝓟 {w | π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 5 * π / 4 - δ}]
        fun w => (‖cexp (-cexp (2 * w) / 4 - (a + 1 / 2) * w)‖ +
          ‖cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w)‖) * Real.exp (-(2 * N) * w.re) := by
  have hσ' : (-σ : ℂ) = 1 ∨ (-σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hsub₁ : {w : ℂ | π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 5 * π / 4 - δ} ⊆
      {w | |w.im - σ * π| ≤ 3 * π / 4 - δ} := fun w ⟨hw₁, hw₂⟩ => by
    rw [mem_ofPred_eq, abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hsub₂ : {w : ℂ | π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 5 * π / 4 - δ} ⊆
      {w | |w.im - σ * (π / 2)| ≤ 3 * π / 4 - δ} := fun w ⟨hw₁, hw₂⟩ => by
    rw [mem_ofPred_eq, abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have h₁ := (isBigO_parabolicCylinderU_neg_exp_sub a hδ N hσ).mono
    (inf_le_inf_left _ (principal_mono.2 hsub₁))
  have h₂ := (isBigO_parabolicCylinderU_neg_mul_I_exp_sub a hδ N hσ).mono
    (inf_le_inf_left _ (principal_mono.2 hsub₂))
  refine ((h₁.const_mul_left (-σ * I * cexp (-σ * I * π * a))).add_add
    (h₂.const_mul_left (√(2 * π) / Gamma (1 / 2 + a) * cexp (-σ * I * π * (a / 2 - 1 / 4))))
      ).congr (fun w => ?_) fun w => ?_
  · -- the constants: `(−σi)(σi) = 1` and `e^{−σiπ(a/2 − ¼)}² = σi e^{−σiπa}`
    have hE : cexp (-σ * I * π * a) * cexp (σ * I * π * a) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      ring_nf
    have hsq : cexp (-σ * I * π * (a / 2 - 1 / 4)) * cexp (-σ * I * π * (a / 2 - 1 / 4)) =
        σ * I * cexp (-σ * I * π * a) := by
      rw [sign_mul_I_mul_cexp hσ, ← Complex.exp_add]
      ring_nf
    have hσI : (-σ * I) * (σ * I) = (1 : ℂ) := by rcases hσ with rfl | rfl <;> simp
    rw [parabolicCylinderU_eq_neg_add_rotation a (cexp w) (-σ) hσ', ← weberFactor,
      ← weberSum]
    generalize (∑ s ∈ Finset.range N, _ : ℂ) = T
    linear_combination (-weberFactor a w * weberSum a N w) *
        (cexp (-σ * I * π * a) * cexp (σ * I * π * a) * hσI + hE) -
      √(2 * π) / Gamma (1 / 2 + a) * cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) * T * hsq
  · simp only [weberFactor, norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_nonneg _), add_mul]

/-- **The expansions of `V` in the adjacent sectors** (DLMF 12.9.4): for every complex `a`, every
sign `σ = ±1`, every `δ > 0` and every `N`, as `z = e^w → ∞` in `−π/4 + δ ≤ σ Im w ≤ 3π/4 − δ`,
`V(a, z)` is
`√(2/π) e^{z²/4} z^{a−½} ∑_{s<N} (½ − a)_{2s} / (s! 2^s) z^{−2s}
+ σ i/Γ(½ − a) e^{−z²/4} z^{−a−½} ∑_{s<N} (−1)^s (½ + a)_{2s} / (s! 2^s) z^{−2s}`
up to `O((|e^{−z²/4} z^{−a−½}| + |e^{z²/4} z^{a−½}|) |z|^{−2N})`. Here `z^c` is `e^{cw}`, which is
the principal power, as `|Im w| < π`. -/
theorem isBigO_parabolicCylinderV_adjacent_sub_sum (a : ℂ) {σ δ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 < δ) (N : ℕ) :
    (fun w : ℂ => parabolicCylinderV a (cexp w) -
        √(2 / π) * cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) *
          ∑ s ∈ Finset.range N, (ascPochhammer ℂ (2 * s)).eval (1 / 2 - a) / (s ! * 2 ^ s) *
            cexp (-(2 * s) * w) -
        σ * I / Gamma (1 / 2 - a) * cexp (-cexp (2 * w) / 4 - (a + 1 / 2) * w) *
          ∑ s ∈ Finset.range N, (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) /
            (s ! * 2 ^ s) * cexp (-(2 * s) * w))
      =O[comap re atTop ⊓ 𝓟 {w | -π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 3 * π / 4 - δ}]
        fun w => (‖cexp (-cexp (2 * w) / 4 - (a + 1 / 2) * w)‖ +
          ‖cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w)‖) * Real.exp (-(2 * N) * w.re) := by
  have hσ' : (-σ : ℂ) = 1 ∨ (-σ : ℂ) = -1 := by rcases hσ with rfl | rfl <;> simp
  have hsub₁ : {w : ℂ | -π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 3 * π / 4 - δ} ⊆
      {w | |w.im| ≤ 3 * π / 4 - δ} := fun w ⟨hw₁, hw₂⟩ => by
    rw [mem_ofPred_eq, abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hsub₂ : {w : ℂ | -π / 4 + δ ≤ σ * w.im ∧ σ * w.im ≤ 3 * π / 4 - δ} ⊆
      {w | |w.im - σ * (π / 2)| ≤ 3 * π / 4 - δ} := fun w ⟨hw₁, hw₂⟩ => by
    rw [mem_ofPred_eq, abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have h₁ := (isBigO_parabolicCylinderU_exp_sub a hδ N).mono
    (inf_le_inf_left _ (principal_mono.2 hsub₁))
  have h₂ := (isBigO_parabolicCylinderU_neg_mul_I_exp_sub a hδ N hσ).mono
    (inf_le_inf_left _ (principal_mono.2 hsub₂))
  refine ((h₁.const_mul_left (σ * I / Gamma (1 / 2 - a))).add_add
    (h₂.const_mul_left (√(2 / π) * cexp (σ * I * π * (a / 2 - 1 / 4))))
      ).congr (fun w => ?_) fun w => ?_
  · have hE : cexp (σ * I * π * (a / 2 - 1 / 4)) * cexp (-σ * I * π * (a / 2 - 1 / 4)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      ring_nf
    rw [parabolicCylinderV_eq_add_rotation a (cexp w) (-σ) hσ', neg_neg, ← weberFactor,
      ← weberSum]
    generalize (∑ s ∈ Finset.range N, _ : ℂ) = T
    linear_combination -√(2 / π) * cexp (cexp (2 * w) / 4 + (a - 1 / 2) * w) * T * hE
  · simp only [weberFactor, norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_nonneg _), add_mul]

end TauCeti
