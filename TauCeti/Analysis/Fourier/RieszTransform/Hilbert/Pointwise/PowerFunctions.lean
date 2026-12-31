/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Integrable
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.OneSided
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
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
it the integral converges absolutely. The substitution `t ↦ 1 / t` on `(0, 1)` writes the integral
over `(0, ∞)` as a difference of two of Gauss' integrals for the digamma function `ψ`, with value
`ψ(a) - ψ(1 - a) = -π cot (π a)`, and the integral over `(-∞, 0)` is `± π / sin (π a)`.

The formulas are stated for `0 ≤ a ≤ 1`. At `a = 0` and `a = 1` they carry no information: the
truncated integrals diverge, so they are `0` by the convention for Bochner integrals, and the right
sides are `0` as well, with `cot 0 = 0` and `tan (π / 2) = 0`.

## Main results

* `TauCeti.hasHilbertTransformAt_abs_rpow_neg`: the two transforms.

## References

* NIST *Digital Library of Mathematical Functions*, 5.9.16 and Table 1.14.5,
  <https://dlmf.nist.gov/5.9> and <https://dlmf.nist.gov/1.14>.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

variable {a : ℝ}

/-! ### Gauss' integral -/

/-- The real integrand of Gauss' integral for the digamma function, as a complex number. -/
private theorem ofReal_inv_sub_rpow_neg_div_sub_one (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (((x⁻¹ - x ^ (-a)) / (x - 1) : ℝ) : ℂ) =
      ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(a : ℂ))) / ((x : ℂ) - 1) := by
  push_cast [Complex.ofReal_cpow hx]
  rfl

/-- The real integrand of Gauss' integral for the digamma function is integrable. -/
private theorem integrableOn_inv_sub_rpow_neg_div_sub_one (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (x⁻¹ - x ^ (-a)) / (x - 1)) (Ioi 1) := by
  have h := Complex.integrableOn_inv_sub_cpow_neg_div_sub_one (s := (a : ℂ)) (by simpa using ha)
  refine IntegrableOn.congr_fun h.re (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
  rw [← ofReal_inv_sub_rpow_neg_div_sub_one a (zero_le_one.trans hx.le)]
  exact Complex.ofReal_re _

/-- The difference of Gauss' integrals for `ψ(a)` and `ψ(1 - a)` is `-π cot (π a)`, by Euler's
reflection formula. -/
private theorem integral_inv_sub_rpow_neg_div_sub_one_sub (ha : 0 < a) (ha1 : a < 1) :
    (∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-a)) / (x - 1)) -
      ∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-(1 - a))) / (x - 1) = -(π * Real.cot (π * a)) := by
  have hG {s : ℝ} (hs : 0 < s) : ((∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-s)) / (x - 1) : ℝ) : ℂ) =
      Complex.digamma s + Real.eulerMascheroniConstant := by
    rw [Complex.digamma_add_eulerMascheroniConstant_eq_integral (by simpa using hs),
      ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦
      ofReal_inv_sub_rpow_neg_div_sub_one s (zero_le_one.trans hx.le)
  have hne (n : ℤ) : (a : ℂ) ≠ n := by
    intro h
    have h' : a = n := by exact_mod_cast h
    rw [h'] at ha ha1
    have h0 : 0 < n := by exact_mod_cast ha
    have h1 : n < 1 := by exact_mod_cast ha1
    omega
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, hG ha, hG (sub_pos.2 ha1)]
  push_cast
  rw [Complex.digamma_one_sub hne]
  ring

/-! ### The absolutely convergent integral over the half-line -/

/-- For `x > 1` the integrand of the half-line integral, in terms of Gauss' integrand. -/
private theorem inv_one_sub_mul_eq {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (1 - x)⁻¹ * (x ^ (-a) - 2 * (1 + x)⁻¹) =
      (x⁻¹ - x ^ (-a)) / (x - 1) + x ^ (-1 : ℝ) / (x + 1) := by
  have h1 : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
  have h2 : 1 - x ≠ 0 := (sub_neg.2 hx).ne
  have h3 : x ≠ 0 := by linarith
  have h4 : 1 + x ≠ 0 := by linarith
  have h5 : x + 1 ≠ 0 := by linarith
  rw [Real.rpow_neg_one]
  field_simp
  ring

/-- For `x > 1` the integrand of the half-line integral after the substitution `x ↦ 1 / x`, in
terms of Gauss' integrand. -/
private theorem inv_sq_mul_inv_one_sub_inv_mul_eq {x : ℝ} (hx : 1 < x) (a : ℝ) :
    x ^ (-2 : ℝ) * ((1 - x⁻¹)⁻¹ * (x⁻¹ ^ (-a) - 2 * (1 + x⁻¹)⁻¹)) =
      -((x⁻¹ - x ^ (-(1 - a))) / (x - 1) + x ^ (-1 : ℝ) / (x + 1)) := by
  have h0 : 0 < x := one_pos.trans hx
  have h1 : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
  have h5 : x + 1 ≠ 0 := by linarith
  have h6 : 1 - x⁻¹ = (x - 1) / x := by field_simp
  have h7 : 1 + x⁻¹ = (x + 1) / x := by field_simp
  rw [Real.rpow_neg_one, h6, h7, Real.inv_rpow h0.le, Real.rpow_neg h0.le a, inv_inv,
    show -(1 - a) = a + -1 by ring, Real.rpow_add h0, Real.rpow_neg_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  field_simp
  ring

/-- The common remainder of the two identities above is integrable. -/
private theorem integrableOn_rpow_neg_one_div_add_one :
    IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ) / (x + 1)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  have h0 : 0 < x := one_pos.trans hx
  rw [Real.norm_of_nonneg (by positivity), show (-2 : ℝ) = -1 + -1 by norm_num,
    Real.rpow_add h0, Real.rpow_neg_one, div_eq_mul_inv]
  gcongr
  linarith

/-- Subtracting `2 / (1 + y)` from `y ^ (-a)` cancels the singularity of `1 / (1 - y)` at `1`, and
the integral over the half-line converges absolutely to `-π cot (π a)`. -/
private theorem integrableOn_and_integral_inv_one_sub_mul (ha : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹)) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹) = -(π * Real.cot (π * a)) := by
  set G : ℝ → ℝ := fun y ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹) with hG
  have hR := integrableOn_rpow_neg_one_div_add_one
  have hJ := integrableOn_inv_sub_rpow_neg_div_sub_one ha
  have hJ' := integrableOn_inv_sub_rpow_neg_div_sub_one (sub_pos.2 ha1)
  have h1 : IntegrableOn G (Ioi 1) :=
    (hJ.add hR).congr_fun (fun x hx ↦ (inv_one_sub_mul_eq hx a).symm) measurableSet_Ioi
  -- the substitution `y = 1 / x` carries `(0, 1)` to `(1, ∞)`
  have hsub : EqOn
      (fun x : ℝ ↦ (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Ioo 0 1).indicator G (x ^ (-1 : ℝ)))
      ((Ioi 1).indicator fun x ↦
        -((x⁻¹ - x ^ (-(1 - a))) / (x - 1) + x ^ (-1 : ℝ) / (x + 1))) (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [Real.rpow_neg_one]
    by_cases h : 1 < x
    · rw [indicator_of_mem (show x⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.2 hx, inv_lt_one_of_one_lt₀ h⟩),
        indicator_of_mem (mem_Ioi.2 h), ← inv_sq_mul_inv_one_sub_inv_mul_eq h a, smul_eq_mul]
      norm_num [hG]
    · rw [indicator_of_notMem (show x⁻¹ ∉ Ioo (0 : ℝ) 1 from fun h' ↦ h ((inv_lt_one₀ hx).1 h'.2)),
        indicator_of_notMem (by simpa using h), smul_zero]
  have hI : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)
  have hI' : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 Ioo_subset_Ioi_self
  have h0 : IntegrableOn G (Ioo 0 1) := by
    have h : IntegrableOn ((Ioi (1 : ℝ)).indicator fun x ↦
        -((x⁻¹ - x ^ (-(1 - a))) / (x - 1) + x ^ (-1 : ℝ) / (x + 1))) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).2 (hJ'.add hR).neg).integrableOn
    have h' := (integrableOn_Ioi_comp_rpow_iff ((Ioo (0 : ℝ) 1).indicator G)
      (by norm_num : (-1 : ℝ) ≠ 0)).1 (h.congr_fun hsub.symm measurableSet_Ioi)
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, inter_comm, hI'] at h'
    exact h'
  have hv0 : ∫ y in Ioo (0 : ℝ) 1, G y =
      -((∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-(1 - a))) / (x - 1)) +
        ∫ x in Ioi (1 : ℝ), x ^ (-1 : ℝ) / (x + 1)) := by
    have h := integral_comp_rpow_Ioi ((Ioo (0 : ℝ) 1).indicator G) (by norm_num : (-1 : ℝ) ≠ 0)
    rw [setIntegral_congr_fun measurableSet_Ioi hsub, setIntegral_indicator measurableSet_Ioi,
      setIntegral_indicator measurableSet_Ioo, hI, hI', integral_neg, integral_add hJ' hR] at h
    exact h.symm
  have hU : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have h0' : IntegrableOn G (Ioc 0 1) := h0.congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨hU ▸ h0'.union h1, ?_⟩
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0' h1,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, hv0,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ inv_one_sub_mul_eq hx a,
    integral_add hJ hR, ← integral_inv_sub_rpow_neg_div_sub_one_sub ha ha1]
  ring

/-! ### The transform at `1` -/

/-- The truncated integrals at `1` of the one-sided reciprocal converge absolutely. -/
private theorem integrableOn_inv_one_sub_smul_indicator_inv_one_add {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (1 - y)⁻¹ • (Ici (0 : ℝ)).indicator (fun t ↦ (1 + t)⁻¹) y)
      {y : ℝ | ε < |1 - y|} := by
  have hS : MeasurableSet {y : ℝ | ε < |1 - y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (1 + 2 / ε)).integrableOn
    (((measurable_const.sub measurable_id).inv.smul
      ((measurable_const.add measurable_id).inv.indicator
        measurableSet_Ici)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with y (hy : ε < |1 - y|)
  by_cases h : y ∈ Ici (0 : ℝ)
  · have h0 : 0 ≤ y := h
    have hpos : 0 < |1 - y| := hε.trans hy
    rw [indicator_of_mem h, smul_eq_mul, norm_mul, norm_inv, norm_inv, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + y), ← mul_inv, ← div_eq_mul_inv,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    -- `1 + y ≤ 2 + |1 - y| ≤ (1 + 2 / ε) |1 - y|`
    have h2 : 2 ≤ 2 / ε * |1 - y| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    have h3 : 1 + y ≤ (1 + 2 / ε) * |1 - y| := by linarith [neg_abs_le (1 - y)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 + y)]
  · rw [indicator_of_notMem h, smul_zero, norm_zero]
    positivity

/-- The transform at `1` of a function that is `y ^ (-a)` at `y > 0` and `σ y ^ (-a)` at `-y`,
for `0 < a < 1`. -/
private theorem hasHilbertTransformAt_one_of_rpow_neg_of_pos_of_lt_one (ha : 0 < a) (ha1 : a < 1)
    {f : ℝ → ℝ} {σ : ℝ} (hf : ∀ y, 0 < y → f y = y ^ (-a))
    (hf' : ∀ y, 0 < y → f (-y) = σ * y ^ (-a)) :
    HasHilbertTransformAt f (-Real.cot (π * a) + σ / Real.sin (π * a)) 1 := by
  set h : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun t ↦ (1 + t)⁻¹
  set g : ℝ → ℝ := f - (2 : ℝ) • h
  obtain ⟨hG, hGv⟩ := integrableOn_and_integral_inv_one_sub_mul ha ha1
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
      integral_add hG hN, hGv, integral_const_mul, integral_rpow_neg_div_add a 1 ha ha1 one_pos,
      Real.one_rpow, mul_one]
  have h1 : HasHilbertTransformAt h 0 1 := by
    simpa using hasHilbertTransformAt_indicator_inv_one_add (x := 1) one_ne_zero (by norm_num)
  have key := (hasHilbertTransformAt_of_integrable_inv_sub_smul (f := g) hgi).add
    (h1.const_smul (2 : ℝ)) (.of_forall fun _ ↦ hgi.integrableOn)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ by
      simpa only [Pi.smul_apply, smul_comm _ (2 : ℝ)] using!
        (integrableOn_inv_one_sub_smul_indicator_inv_one_add hε).smul (2 : ℝ))
  rw [sub_add_cancel] at key
  simp only [smul_eq_mul, hval, mul_zero, add_zero] at key
  convert key using 1
  field_simp

/-- For `a ≤ 0` (at infinity) and for `1 ≤ a` (at `0`), no truncated integral at `1` with
`ε < 1` of a function that is `y ^ (-a)` for `y > 0` converges absolutely. -/
private theorem not_integrableOn_inv_one_sub_smul_of_rpow_neg (ha : a ≤ 0 ∨ 1 ≤ a) {f : ℝ → ℝ}
    (hf : ∀ y, 0 < y → f y = y ^ (-a)) {ε : ℝ} (hε1 : ε < 1) :
    ¬IntegrableOn (fun y ↦ (1 - y)⁻¹ • f y) {y : ℝ | ε < |1 - y|} := by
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
      rw [hf y h0, norm_smul, norm_inv, norm_inv, norm_sub_rev, Real.norm_of_nonneg h0.le,
        Real.norm_of_nonneg h1.le, Real.norm_of_nonneg (by positivity)]
      calc y⁻¹ ≤ (y - 1)⁻¹ := by gcongr; linarith
        _ ≤ (y - 1)⁻¹ * y ^ (-a) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by linarith))
  · refine mt (intervalIntegral.integrableOn_Ioo_rpow_iff (lt_min one_pos (sub_pos.2 hε1))).1
      (not_lt.2 (neg_le_neg ha)) (Integrable.mono' (h.mono_set (s := Ioo 0 (min 1 (1 - ε))) ?_).norm
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
    · intro y hy
      obtain ⟨hy1, hyε⟩ := lt_min_iff.1 hy.2
      rw [mem_ofPred_eq, abs_of_pos (by linarith)]
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have h0 : 0 < y := hy.1
      have h1 : 0 < 1 - y := sub_pos.2 (hy.2.trans_le (min_le_left _ _))
      rw [hf y h0, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
        Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ h1).2 (by linarith))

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
  refine hasHilbertTransformAt_zero_of_not_integrableOn ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos (α := ℝ)))] with ε hε
  exact not_integrableOn_inv_one_sub_smul_of_rpow_neg (ha'.imp le_of_eq ge_of_eq) hf hε

/-! ### Dilation and the main theorem -/

/-- The transform of `f` at `x ≠ 0` from the transform of the dilate `f (x ·)` at `1`. -/
private theorem hasHilbertTransformAt_of_comp_mul_left {f : ℝ → ℝ} {L x : ℝ} (hx : x ≠ 0)
    (h : HasHilbertTransformAt (fun y ↦ f (x * y)) L 1) :
    HasHilbertTransformAt f (Real.sign x * L) x := by
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [hasHilbertTransformAt_iff_tendsto] at h ⊢
  have hlim : Tendsto (fun ε ↦ |x|⁻¹ * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).const_mul |x|⁻¹,
      eventually_mem_nhdsWithin.mono fun ε hε ↦ mul_pos (inv_pos.2 hx') hε⟩
  refine ((h.comp hlim).const_mul (Real.sign x)).congr fun ε ↦ ?_
  have hset (y : ℝ) : |x|⁻¹ * ε < |1 - y| ↔ ε < |x - x * y| := by
    rw [inv_mul_lt_iff₀ hx', ← abs_mul, mul_sub, mul_one]
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hS' : MeasurableSet {y : ℝ | |x|⁻¹ * ε < |1 - y|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hsub (g : ℝ → ℝ) : ∫ y, g y = |x| * ∫ y, g (x * y) := by
    rw [Measure.integral_comp_mul_left, abs_inv, smul_eq_mul, mul_inv_cancel_left₀ hx'.ne']
  have hsign : Real.sign x = |x| * x⁻¹ := by
    rw [← Real.self_mul_sign, mul_right_comm, mul_inv_cancel₀ hx, one_mul]
  simp only [Function.comp_apply, hilbertTruncated_def, smul_eq_mul]
  rw [← integral_indicator hS, ← integral_indicator hS',
    hsub ({y : ℝ | ε < |x - y|}.indicator _), mul_left_comm]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : ε < |x - x * y|
  · rw [indicator_of_mem (show y ∈ {y : ℝ | |x|⁻¹ * ε < |1 - y|} from (hset y).2 hy),
      indicator_of_mem (show x * y ∈ {y : ℝ | ε < |x - y|} from hy), hsign,
      show x - x * y = x * (1 - y) by ring, mul_inv]
    ring
  · rw [indicator_of_notMem (show y ∉ {y : ℝ | |x|⁻¹ * ε < |1 - y|} from
        fun h ↦ hy ((hset y).1 h)),
      indicator_of_notMem (show x * y ∉ {y : ℝ | ε < |x - y|} from hy), mul_zero, mul_zero]

/-- **The Hilbert transform of power functions.** For `0 < a < 1` and `x ≠ 0`,
`H |t|^{-a} (x) = tan (π a / 2) sign x |x|^{-a}` and
`H (sign t |t|^{-a}) (x) = -cot (π a / 2) |x|^{-a}`. For `a = 0` and `a = 1` the truncated integrals
diverge and all values are `0` by convention. -/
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
  constructor
  · have h := hasHilbertTransformAt_of_comp_mul_left (f := fun t ↦ |t| ^ (-a)) hx
      (L := |x| ^ (-a) * Real.tan (π * a / 2)) (by
        simpa only [abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg _)] using!
          he.const_smul (|x| ^ (-a)))
    convert h using 1
    ring
  · have h := hasHilbertTransformAt_of_comp_mul_left (f := fun t ↦ Real.sign t * |t| ^ (-a)) hx
      (L := Real.sign x * |x| ^ (-a) * -Real.cot (π * a / 2)) (by
        have := ho.const_smul (Real.sign x * |x| ^ (-a))
        simpa only [abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg _), Real.sign_mul,
          mul_mul_mul_comm] using! this)
    convert h using 1
    linear_combination (Real.cot (π * a / 2) * |x| ^ (-a) : ℝ) * hsign

end TauCeti
