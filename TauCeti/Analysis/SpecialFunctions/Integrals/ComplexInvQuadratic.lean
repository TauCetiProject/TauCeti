/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.SqrtDeriv

/-!
# Reciprocals of quadratics over `[0, 1]` at a complex parameter

With principal square roots, logarithms and arctangents,

`∫₀¹ du/(a² + 1 − u²) = ln((1 + b)/a)/b`, `b = (1 + a²)^{1/2}`, for `Re a > 0`
(`Complex.integral_inv_sq_add_one_sub_sq`), and

`∫₀¹ du/(a² − 1 + u²) = arctan(c⁻¹)/c`, `c = (a² − 1)^{1/2}`, for `Re a > 1`
(`Complex.integral_inv_sq_sub_one_add_sq`).

Both follow from the fundamental theorem of calculus, with the antiderivatives
`ln((b + u)/(b² − u²)^{1/2})/b` and `−(i/2) ln((c + iu)/(c − iu))/c`; the half-plane hypotheses
keep every logarithm and square root on its principal branch. These are the elementary integrals
behind the Laplace transforms of the Struve functions `𝐇₀` and `𝐋₀`.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/IntegralRelations.lean` (`integral_recip_one_add_sq_sub_sq`,
`integral_recip_sq_sub_one_add_sq_arctan`).
-/

public section

open MeasureTheory Set TauCeti

namespace Complex

/-- `∫₀¹ du/(a² + 1 − u²) = ln((1 + b)/a)/b` with `b = (1 + a²)^{1/2}`, for `Re a > 0`. -/
theorem integral_inv_sq_add_one_sub_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ u in (0 : ℝ)..1, (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹ =
      log ((1 + sqrt (1 + a ^ 2)) / a) / sqrt (1 + a ^ 2) := by
  set b := sqrt (1 + a ^ 2)
  have ha2 := sq_mem_slitPlane_of_re_pos ha
  have hQ (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
    rw [uIcc_of_le zero_le_one] at hu
    exact add_ofReal_mem_slitPlane ha2 (by nlinarith [hu.1, hu.2])
  set r : ℝ → ℂ := fun u => sqrt (a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ))
  have hrre (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < (r u).re := (sqrt_re_pos_iff _).2 (hQ u hu)
  have hrne (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : r u ≠ 0 := fun h => by
    simpa [h] using hrre u hu
  have hb2 : b ^ 2 = 1 + a ^ 2 := sq_sqrt _
  have hr2 (u : ℝ) : r u ^ 2 = b ^ 2 - (u : ℂ) ^ 2 := by
    simp only [r, sq_sqrt, hb2]; push_cast; ring
  have hr0 : r 0 = b := by
    simp only [r, b]; congr 1; push_cast; ring
  have hr1 : r 1 = a := by
    simp only [r]
    rw [one_pow, sub_self, ofReal_zero, add_zero]
    simpa only [Complex.sqrt] using sq_cpow_two_inv ha
  have hden (u : ℝ) : a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ) = r u ^ 2 := by
    rw [hr2, hb2]; push_cast; ring
  have hbre : 0 < b.re := by rw [← hr0]; exact hrre 0 (by simp)
  have hbne : b ≠ 0 := fun h => by simp [h] at hbre
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun u : ℝ => log ((b + u) / r u) / b)
      (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹ u := by
    have hu' := hu
    rw [uIcc_of_le zero_le_one] at hu'
    have hpre : 0 < (b + u).re := by simp only [add_re, ofReal_re]; linarith [hu'.1]
    have hpne : b + (u : ℂ) ≠ 0 := fun h => by simp [h] at hpre
    have hq : HasDerivAt (fun u : ℝ => a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ)) (-(2 * u : ℝ)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_sub 1).ofReal_comp.const_add (a ^ 2)
    have hr : HasDerivAt r (-(2 * u : ℝ) / (2 * r u)) u := hq.csqrt (hQ u hu)
    have hp : HasDerivAt (fun u : ℝ => b + (u : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_add b
    have hlog := ((hp.div hr (hrne u hu)).clog_real
      (div_mem_slitPlane_of_re_pos (hrre u hu) hpre)).div_const b
    convert hlog using 1
    have hrn := hrne u hu
    rw [hden]
    simp only [Pi.div_apply]
    push_cast
    field_simp
    linear_combination -hr2 u
  have hcont : ContinuousOn (fun u : ℝ => (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ)).continuousOn.inv₀
      fun u hu => by rw [hden]; exact pow_ne_zero 2 (hrne u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hr0, hr1]
  simp [div_self hbne, add_comm]

/-- `∫₀¹ du/(a² − 1 + u²) = arctan(c⁻¹)/c` with `c = (a² − 1)^{1/2}`, for `Re a > 1`. -/
theorem integral_inv_sq_sub_one_add_sq {a : ℂ} (ha : 1 < a.re) :
    ∫ u in (0 : ℝ)..1, (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹ =
      arctan (sqrt (a ^ 2 - 1))⁻¹ / sqrt (a ^ 2 - 1) := by
  set c := sqrt (a ^ 2 - 1)
  have hc1 := sq_sub_one_mem_slitPlane_of_one_lt_re ha
  have hcre : 0 < c.re := (sqrt_re_pos_iff _).2 hc1
  have hcne : c ≠ 0 := fun h => by simp [h] at hcre
  have hc2 : c ^ 2 = a ^ 2 - 1 := sq_sqrt _
  have hNre (u : ℝ) : 0 < (c + u * I).re := by simpa using hcre
  have hDre (u : ℝ) : 0 < (c - u * I).re := by simpa using hcre
  have hNne (u : ℝ) : c + u * I ≠ 0 := fun h => by simpa [h] using hNre u
  have hDne (u : ℝ) : c - u * I ≠ 0 := fun h => by simpa [h] using hDre u
  have hden (u : ℝ) : a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ) = (c + u * I) * (c - u * I) := by
    push_cast
    linear_combination -hc2 + (u : ℂ) ^ 2 * I_sq
  have hderiv (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => -I / 2 * log ((c + u * I) / (c - u * I)) / c)
        (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹ u := by
    have hN : HasDerivAt (fun u : ℝ => c + u * I) I u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add c
    have hD : HasDerivAt (fun u : ℝ => c - u * I) (-I) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_sub c
    have hlog := (((hN.div hD (hDne u)).clog_real
      (div_mem_slitPlane_of_re_pos (hDre u) (hNre u))).const_mul (-I / 2)).div_const c
    convert hlog using 1
    have := hNne u
    have := hDne u
    rw [hden]
    simp only [Pi.div_apply]
    field_simp
    linear_combination 2 * c * I_sq
  have hcont : ContinuousOn (fun u : ℝ => (a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ))⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun u : ℝ => a ^ 2 - 1 + ((u ^ 2 : ℝ) : ℂ)).continuousOn.inv₀
      fun u _ => by rw [hden]; exact mul_ne_zero (hNne u) (hDne u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  -- `Complex.arctan` is defined by `arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I))`; the
  -- endpoint `u = 0` contributes `log 1 = 0`, and at `u = 1` the quotient of `c ± i` equals the
  -- quotient of `1 ± c⁻¹ i`.
  rw [arctan]
  simp [hcne]
  congr 1
  field_simp

end Complex
