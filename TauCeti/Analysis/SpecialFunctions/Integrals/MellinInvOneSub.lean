/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational

/-!
# The compensated Mellin integral of `1 / (1 - y)`

For `0 < a < 1` the Mellin integral `∫₀^∞ y ^ (-a) / (1 - y) dy` exists only as a principal value at
`y = 1`, where it is `-π cot (π a)`. Subtracting `2 / (1 + y)` from `y ^ (-a)`, which has the same
value at `y = 1` and whose own principal value is `0`, gives an absolutely convergent integral with
the same value:

`∫₀^∞ (y ^ (-a) - 2 / (1 + y)) / (1 - y) dy = -π cot (π a)`.

The substitution `y ↦ 1 / y` on `(0, 1)` writes the left side as the difference of Gauss' integrals
for `ψ(a)` and `ψ(1 - a)`, where `ψ` is the digamma function
(`Real.integral_inv_sub_rpow_neg_div_sub_one_sub`).

## Main results

* `TauCeti.integrableOn_inv_one_sub_mul_rpow_neg_sub`: the integral converges absolutely.
* `TauCeti.integral_inv_one_sub_mul_rpow_neg_sub`: its value.

## References

* NIST *Digital Library of Mathematical Functions*, 5.9.16 and Table 1.14.5,
  <https://dlmf.nist.gov/5.9> and <https://dlmf.nist.gov/1.14>.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

variable {a : ℝ}

/-- For `x > 1` the compensated integrand, in terms of Gauss' integrand. -/
private theorem inv_one_sub_mul_eq {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (1 - x)⁻¹ * (x ^ (-a) - 2 * (1 + x)⁻¹) =
      (x⁻¹ - x ^ (-a)) / (x - 1) + 1 / (x * (x + 1)) := by
  have h1 : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
  have h2 : 1 - x ≠ 0 := (sub_neg.2 hx).ne
  have h3 : x ≠ 0 := by linarith
  have h4 : 1 + x ≠ 0 := by linarith
  have h5 : x + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `x > 1` the compensated integrand after the substitution `x ↦ 1 / x`, in terms of Gauss'
integrand. -/
private theorem inv_sq_mul_inv_one_sub_inv_mul_eq {x : ℝ} (hx : 1 < x) (a : ℝ) :
    (x ^ 2)⁻¹ * ((1 - x⁻¹)⁻¹ * (x⁻¹ ^ (-a) - 2 * (1 + x⁻¹)⁻¹)) =
      -((x⁻¹ - x ^ (-(1 - a))) / (x - 1) + 1 / (x * (x + 1))) := by
  have h0 : 0 < x := one_pos.trans hx
  have h1 : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
  have h2 : x + 1 ≠ 0 := by linarith
  have h3 : 1 - x⁻¹ = (x - 1) / x := by field_simp
  have h4 : 1 + x⁻¹ = (x + 1) / x := by field_simp
  have hpow : x⁻¹ ^ (-a) = x * x ^ (-(1 - a)) := by
    rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le, neg_neg, neg_sub, Real.rpow_sub_one h0.ne',
      mul_div_cancel₀ _ h0.ne']
  rw [h3, h4, hpow]
  field_simp
  ring

/-- The integral converges absolutely on `(1, ∞)` and, by the substitution `y = 1 / x`, on
`(0, 1]`; both parts are expressed through Gauss' integral. -/
private theorem integrableOn_and_integral_inv_one_sub_mul (ha : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹)) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹) = -(π * Real.cot (π * a)) := by
  set G : ℝ → ℝ := fun y ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹)
  have hR := integrableOn_Ioi_one_div_mul_add (c := 1) (r := 1) one_pos (by norm_num)
  have hJ := Real.integrableOn_inv_sub_rpow_neg_div_sub_one ha
  have hJ' := Real.integrableOn_inv_sub_rpow_neg_div_sub_one (sub_pos.2 ha1)
  have h1 : IntegrableOn G (Ioi 1) :=
    (hJ.add hR).congr_fun (fun x hx ↦ (inv_one_sub_mul_eq hx a).symm) measurableSet_Ioi
  -- the substitution `y = 1 / x` carries `(0, 1)` to `(1, ∞)`
  have hsub : EqOn
      (fun x : ℝ ↦ (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Ioo 0 1).indicator G (x ^ (-1 : ℝ)))
      ((Ioi 1).indicator fun x ↦
        -((x⁻¹ - x ^ (-(1 - a))) / (x - 1) + 1 / (x * (x + 1)))) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hw : |(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [abs_neg, abs_one, one_mul, ← Real.rpow_natCast, ← Real.rpow_neg hx.le]
      norm_num
    simp only [hw, Real.rpow_neg_one, smul_eq_mul]
    by_cases h : 1 < x
    · rw [indicator_of_mem (show x⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.2 hx, inv_lt_one_of_one_lt₀ h⟩),
        indicator_of_mem (mem_Ioi.2 h), ← inv_sq_mul_inv_one_sub_inv_mul_eq h a]
    · rw [indicator_of_notMem (show x⁻¹ ∉ Ioo (0 : ℝ) 1 from fun h' ↦ h ((inv_lt_one₀ hx).1 h'.2)),
        indicator_of_notMem (by simpa using h), mul_zero]
  have hI : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)
  have hI' : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 Ioo_subset_Ioi_self
  have h0 : IntegrableOn G (Ioc 0 1) := by
    have h := (integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet (t := Ioi 0)).2
      ((hJ'.add hR).neg.mono_set inter_subset_left)
    have h' := (integrableOn_Ioi_comp_rpow_iff ((Ioo (0 : ℝ) 1).indicator G)
      (by norm_num : (-1 : ℝ) ≠ 0)).1 (h.congr_fun hsub.symm measurableSet_Ioi)
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet, inter_comm, hI'] at h'
    exact h'.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hv0 := integral_comp_rpow_Ioi ((Ioo (0 : ℝ) 1).indicator G) (by norm_num : (-1 : ℝ) ≠ 0)
  rw [setIntegral_congr_fun measurableSet_Ioi hsub, setIntegral_indicator measurableSet_Ioi,
    setIntegral_indicator measurableSet_Ioo, hI, hI', integral_neg, integral_add hJ' hR] at hv0
  have hU : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  refine ⟨hU ▸ h0.union h1, ?_⟩
  rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0 h1,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hv0,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ inv_one_sub_mul_eq hx a,
    integral_add hJ hR, ← Real.integral_inv_sub_rpow_neg_div_sub_one_sub ha ha1]
  ring

/-- For `0 < a < 1`, subtracting `2 / (1 + y)` from `y ^ (-a)` cancels the singularity of
`1 / (1 - y)` at `1`, and the quotient is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_one_sub_mul_rpow_neg_sub (ha : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹)) (Ioi 0) :=
  (integrableOn_and_integral_inv_one_sub_mul ha ha1).1

/-- **The compensated Mellin integral of `1 / (1 - y)`.** For `0 < a < 1`,
`∫₀^∞ (y ^ (-a) - 2 / (1 + y)) / (1 - y) dy = -π cot (π a)`. -/
theorem integral_inv_one_sub_mul_rpow_neg_sub (ha : 0 < a) (ha1 : a < 1) :
    ∫ y in Ioi (0 : ℝ), (1 - y)⁻¹ * (y ^ (-a) - 2 * (1 + y)⁻¹) = -(π * Real.cot (π * a)) :=
  (integrableOn_and_integral_inv_one_sub_mul ha ha1).2

end TauCeti
