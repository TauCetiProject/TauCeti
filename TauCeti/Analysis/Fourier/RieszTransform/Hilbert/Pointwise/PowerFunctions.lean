/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Affine
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.OneSided
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinInvOneSub
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Hilbert transform of power functions

For `0 < a < 1` and `x ≠ 0`, with the kernel `1 / (π (x - t))` of
`TauCeti.HasHilbertTransformAt`,

* `H |t|^{-a} (x) = tan (π a / 2) sign x |x|^{-a}`,
* `H (sign t |t|^{-a}) (x) = -cot (π a / 2) |x|^{-a}`.

Both functions are homogeneous, so a dilation reduces the claim to `x = 1`. There the function
`1_{t ≥ 0} / (1 + t)` has transform `0` (`TauCeti.hasHilbertTransformAt_indicator_inv_one_add`).
Twice this function has the value `1` at `t = 1`, as do both power functions, so after subtracting
it the integral converges absolutely. The integral over `(0, ∞)` is the compensated Mellin integral
`-π cot (π a)` (`TauCeti.integral_inv_one_sub_mul_rpow_neg_sub`), and the integral over `(-∞, 0)` is
`± π / sin (π a)`.

The formulas are stated for `0 ≤ a ≤ 1`. At `a = 0` and `a = 1` they carry no information: for all
sufficiently small `ε > 0` the truncated integrand is not integrable, at infinity for `a = 0` and at
`0` for `a = 1`. So the truncated integrals are `0` for small `ε` by the convention for Bochner
integrals, and so is the principal value. The right sides are `0` as well, with `cot 0 = 0` and
`tan (π / 2) = 0`.

## Main results

* `TauCeti.hasHilbertTransformAt_abs_rpow_neg`: the two transforms.

## References

* NIST *Digital Library of Mathematical Functions*, 5.9.16 and Table 1.14.5,
  <https://dlmf.nist.gov/5.9> and <https://dlmf.nist.gov/1.14>.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace TauCeti

variable {a : ℝ}

/-! ### The transform at `1` -/

/-- The transform at `1` of a function that is `y ^ (-a)` at `y > 0` and `σ y ^ (-a)` at `-y`,
for `0 < a < 1`. -/
private theorem hasHilbertTransformAt_one_of_rpow_neg_of_pos_of_lt_one (ha : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {σ : ℝ} (hf : ∀ y, 0 < y → f y = y ^ (-a))
    (hf' : ∀ y, 0 < y → f (-y) = σ * y ^ (-a)) :
    HasHilbertTransformAt f (-Real.cot (π * a) + σ / Real.sin (π * a)) 1 := by
  set h : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun t ↦ (1 + t)⁻¹
  set g : ℝ → ℝ := f - (2 : ℝ) • h
  have hG := integrableOn_inv_one_sub_mul_rpow_neg_sub ha ha1
  have hN : IntegrableOn (fun y : ℝ ↦ σ * (y ^ (-a) / (y + 1))) (Ioi 0) :=
    (integrableOn_rpow_neg_div_add a 1 ha ha1 one_pos).const_mul σ
  have hpos : EqOn (fun y ↦ (1 - y)⁻¹ * g y)
      (fun y ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹)) (Ioi 0) := fun y (hy : 0 < y) ↦ by
    simp [g, h, hf y hy, indicator_of_mem (mem_Ici.2 hy.le)]
  have hneg : EqOn (fun y ↦ (1 - -y)⁻¹ * g (-y))
      (fun y ↦ σ * (y ^ (-a) / (y + 1))) (Ioi 0) := fun y (hy : 0 < y) ↦ by
    have : -y ∉ Ici (0 : ℝ) := by simpa using hy
    simp only [g, h, Pi.sub_apply, Pi.smul_apply, indicator_of_notMem this, hf' y hy, smul_zero,
      sub_zero, sub_neg_eq_add, add_comm 1 y]
    ring
  have hgi : Integrable fun y ↦ (1 - y)⁻¹ * g y := by
    have h1 := hG.congr_fun hpos.symm measurableSet_Ioi
    have h2 := (hN.congr_fun hneg.symm measurableSet_Ioi).comp_neg
    simp only [neg_neg, Set.neg_Ioi, neg_zero] at h2
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (h2.congr_set_ae Iio_ae_eq_Iic.symm).union h1
  have hval : ∫ y, (1 - y)⁻¹ * g y = -(π * Real.cot (π * a)) + σ * (π / Real.sin (π * a)) := by
    rw [integral_eq_setIntegral_Ioi_add_comp_neg hgi,
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ congrArg₂ (· + ·) (hpos hy) (hneg hy),
      integral_add hG hN, integral_inv_one_sub_mul_rpow_neg_sub ha ha1, integral_const_mul,
      integral_rpow_neg_div_add a 1 ha ha1 one_pos, Real.one_rpow, mul_one]
  have h1 : HasHilbertTransformAt h 0 1 := by
    simpa using hasHilbertTransformAt_indicator_inv_one_add (x := 1) one_ne_zero (by norm_num)
  have h2 {ε : ℝ} (hε : 0 < ε) :
      IntegrableOn (fun y ↦ (1 - y)⁻¹ • ((2 : ℝ) • h) y) {y : ℝ | ε < |1 - y|} := by
    have := (integrableOn_inv_sub_smul_indicator_inv_one_add hε 1).smul (2 : ℝ)
    simpa only [IntegrableOn, h, Pi.smul_def, smul_comm (2 : ℝ)] using this
  have key := (Integrable.hasHilbertTransformAt_of_inv_sub_smul (f := g) hgi).add
    (h1.const_smul (2 : ℝ)) (.of_forall fun _ ↦ hgi.integrableOn)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ h2 hε)
  rw [sub_add_cancel] at key
  simp only [smul_eq_mul, hval, mul_zero, add_zero] at key
  convert key using 1
  field_simp

/-- For `a ≤ 0` (at infinity) and for `1 ≤ a` (at `0`), the truncated integral at `1` with
`ε = 1 / 2` of a function that is `y ^ (-a)` for `y > 0` does not converge absolutely. -/
private theorem not_integrableOn_inv_one_sub_smul_of_rpow_neg (ha : a ≤ 0 ∨ 1 ≤ a) {f : ℝ → ℝ}
    (hf : ∀ y, 0 < y → f y = y ^ (-a)) :
    ¬IntegrableOn (fun y ↦ (1 - y)⁻¹ • f y) {y : ℝ | 1 / 2 < |1 - y|} := by
  intro h
  rcases ha with ha | ha
  · refine not_integrableOn_Ioi_inv (a := 2) (Integrable.mono' (h.mono_set (s := Ioi 2) ?_).norm
      measurable_inv.aestronglyMeasurable ?_)
    · intro y (hy : 2 < y)
      rw [mem_ofPred_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 2 < y)
      have h0 : 0 < y := two_pos.trans hy
      have h1 : 0 < y - 1 := by linarith
      have hn : ‖(1 - y)⁻¹ • f y‖ = (y - 1)⁻¹ * y ^ (-a) := by
        rw [hf y h0, norm_smul, norm_inv, norm_sub_rev, Real.norm_of_nonneg h1.le,
          Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
      rw [hn, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
      calc y⁻¹ ≤ (y - 1)⁻¹ := by gcongr; linarith
        _ ≤ (y - 1)⁻¹ * y ^ (-a) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by linarith))
  · refine not_integrableOn_Ioo_of_rpow_le_mul (C := 1) (neg_le_neg ha) one_half_pos ?_
      (h.mono_set (s := Ioo 0 (1 / 2)) ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y ⟨h0, h1⟩
      rw [hf y h0, one_mul, smul_eq_mul]
      exact le_mul_of_one_le_left (Real.rpow_nonneg h0.le _)
        ((one_le_inv₀ (by linarith)).2 (by linarith))
    · intro y ⟨h0, h1⟩
      rw [mem_ofPred_eq, abs_of_pos (by linarith)]
      linarith

/-- The transform at `1` of a function that is `y ^ (-a)` at `y > 0` and `σ y ^ (-a)` at `-y`. For
`a = 0` and `a = 1` both sides are `0` by convention. -/
private theorem hasHilbertTransformAt_one_of_rpow_neg (ha : 0 ≤ a) (ha1 : a ≤ 1) {f : ℝ → ℝ}
    {σ : ℝ} (hf : ∀ y, 0 < y → f y = y ^ (-a)) (hf' : ∀ y, 0 < y → f (-y) = σ * y ^ (-a)) :
    HasHilbertTransformAt f (-Real.cot (π * a) + σ / Real.sin (π * a)) 1 := by
  by_cases h : 0 < a ∧ a < 1
  · exact hasHilbertTransformAt_one_of_rpow_neg_of_pos_of_lt_one h.1 h.2 hf hf'
  have ha' : a = 0 ∨ a = 1 := by
    rcases ha.eq_or_lt with h0 | h0
    · exact .inl h0.symm
    · exact .inr (ha1.antisymm (not_lt.1 fun h1 ↦ h ⟨h0, h1⟩))
  have hs : Real.sin (π * a) = 0 := by rcases ha' with rfl | rfl <;> simp
  rw [Real.cot_eq_cos_div_sin, hs, div_zero, div_zero, neg_zero, add_zero]
  exact hasHilbertTransformAt_zero_of_not_integrableOn one_half_pos
    (not_integrableOn_inv_one_sub_smul_of_rpow_neg (ha'.imp le_of_eq ge_of_eq) hf)

/-! ### The main theorem -/

/-- **The Hilbert transform of power functions.** For `0 < a < 1` and `x ≠ 0`,
`H |t|^{-a} (x) = tan (π a / 2) sign x |x|^{-a}` and
`H (sign t |t|^{-a}) (x) = -cot (π a / 2) |x|^{-a}`. For `a = 0` and `a = 1` the truncated
integrands are not integrable for sufficiently small `ε > 0`, and all values are `0` by
convention. -/
theorem hasHilbertTransformAt_abs_rpow_neg (ha : 0 ≤ a) (ha1 : a ≤ 1) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt (fun t : ℝ ↦ |t| ^ (-a))
        (Real.tan (π * a / 2) * Real.sign x * |x| ^ (-a)) x ∧
      HasHilbertTransformAt (fun t : ℝ ↦ Real.sign t * |t| ^ (-a))
        (-Real.cot (π * a / 2) * |x| ^ (-a)) x := by
  have htan : -Real.cot (π * a) + 1 / Real.sin (π * a) = Real.tan (π * a / 2) := by
    rw [neg_add_eq_sub, Real.one_div_sin_sub_cot, sub_div, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos]
  have hcot : -Real.cot (π * a) + -1 / Real.sin (π * a) = -Real.cot (π * a / 2) := by
    rw [← Real.one_div_sin_add_cot, neg_div]
    ring
  have hsign : Real.sign x * Real.sign x = 1 := by
    rw [← abs_mul_abs_self, Real.abs_sign_of_ne_zero hx, one_mul]
  have he := hasHilbertTransformAt_one_of_rpow_neg (f := fun t ↦ |t| ^ (-a)) (σ := 1) ha ha1
    (fun y hy ↦ by rw [abs_of_pos hy]) (fun y hy ↦ by rw [abs_neg, abs_of_pos hy, one_mul])
  have ho := hasHilbertTransformAt_one_of_rpow_neg (f := fun t ↦ Real.sign t * |t| ^ (-a))
    (σ := -1) ha ha1 (fun y hy ↦ by rw [abs_of_pos hy, Real.sign_of_pos hy, one_mul])
    (fun y hy ↦ by rw [abs_neg, abs_of_pos hy, Real.sign_of_neg (neg_lt_zero.2 hy)])
  rw [htan] at he
  rw [hcot] at ho
  -- the dilation by `x` carries the transforms at `1` to the transforms at `x`
  have hdil {f : ℝ → ℝ} {L : ℝ} (h : HasHilbertTransformAt (fun t ↦ f (x * t)) L 1) :
      HasHilbertTransformAt f (Real.sign x * L) x := by
    have h' := (hasHilbertTransformAt_comp_mul_add_iff (f := f) (L := Real.sign x * L) (b := 0)
      (x := 1) hx).1 (by simpa only [add_zero, smul_eq_mul, ← mul_assoc, hsign, one_mul] using h)
    rwa [mul_one, add_zero] at h'
  constructor
  · have hf : (fun t ↦ |x * t| ^ (-a)) = |x| ^ (-a) • fun t ↦ |t| ^ (-a) := by
      ext t
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg t)]
    convert hdil (f := fun t ↦ |t| ^ (-a)) (hf ▸ he.const_smul (|x| ^ (-a))) using 1
    rw [smul_eq_mul]
    ring
  · have hf : (fun t ↦ Real.sign (x * t) * |x * t| ^ (-a)) =
        (Real.sign x * |x| ^ (-a)) • fun t ↦ Real.sign t * |t| ^ (-a) := by
      ext t
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg t),
        Real.sign_mul, mul_mul_mul_comm]
    convert hdil (f := fun t ↦ Real.sign t * |t| ^ (-a))
      (hf ▸ ho.const_smul (Real.sign x * |x| ^ (-a))) using 1
    rw [smul_eq_mul]
    linear_combination (Real.cot (π * a / 2) * |x| ^ (-a) : ℝ) * hsign

end TauCeti
