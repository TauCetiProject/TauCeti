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
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Reciprocals of quadratics at a complex parameter

With principal square roots, logarithms and arctangents,

`∫₀¹ du/(a² + 1 − u²) = ln((1 + b)/a)/b`, `b = (1 + a²)^{1/2}`, for `Re a > 0`
(`Complex.integral_inv_sq_add_one_sub_sq`), and

`∫ₓʸ du/(c² + u²) = (arctan(y/c) − arctan(x/c))/c` for `Re c ≠ 0`
(`Complex.integral_inv_sq_add_sq_of_re_ne_zero`).

The first is a specialization of `Complex.integral_inv_sq_sub_sq_of_re_pos` to `[0, 1]`.
Both follow from the fundamental theorem of calculus, with the antiderivatives
`ln((b + u)/(b² − u²)^{1/2})/b` and `−(i/2) ln((c + iu)/(c − iu))/c`; the domain hypotheses
keep every logarithm and square root on its principal branch. These are the elementary integrals
behind the Laplace transforms of the Struve functions `𝐇₀` and `𝐋₀`.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Struve/Representations/IntegralRelations.lean` (`integral_recip_one_add_sq_sub_sq`,
`integral_recip_sq_sub_one_add_sq_arctan`).
-/

public section

open MeasureTheory Set TauCeti

namespace Complex

/-- Integrate `1/(b² − u²)` between real endpoints where the radicand stays
in the slit plane. -/
theorem integral_inv_sq_sub_sq_of_re_pos {b : ℂ} (hbre : 0 < b.re) {x y : ℝ}
    (hQ : ∀ u ∈ uIcc x y, b ^ 2 - (u : ℂ) ^ 2 ∈ slitPlane) :
    ∫ u in x..y, (b ^ 2 - (u : ℂ) ^ 2)⁻¹ =
      (log ((b + y) / sqrt (b ^ 2 - (y : ℂ) ^ 2)) -
        log ((b + x) / sqrt (b ^ 2 - (x : ℂ) ^ 2))) / b := by
  set r : ℝ → ℂ := fun u => sqrt (b ^ 2 - (u : ℂ) ^ 2)
  have hrre (u : ℝ) (hu : u ∈ uIcc x y) : 0 < (r u).re := (sqrt_re_pos_iff _).2 (hQ u hu)
  have hrne (u : ℝ) (hu : u ∈ uIcc x y) : r u ≠ 0 := fun h => by
    simpa [h] using hrre u hu
  have hr2 (u : ℝ) : r u ^ 2 = b ^ 2 - (u : ℂ) ^ 2 := sq_sqrt _
  have hbne : b ≠ 0 := fun h => by simp [h] at hbre
  have hderiv (u : ℝ) (hu : u ∈ uIcc x y) : HasDerivAt (fun u : ℝ => log ((b + u) / r u) / b)
      (b ^ 2 - (u : ℂ) ^ 2)⁻¹ u := by
    have hprod : (b + u) * (b - u) = r u ^ 2 := by rw [hr2, sq_sub_sq]
    have hpne : b + (u : ℂ) ≠ 0 := by
      apply left_ne_zero_of_mul (b := b - u)
      rw [hprod]
      exact pow_ne_zero 2 (hrne u hu)
    have hslit : (b + u) / r u ∈ slitPlane := by
      rcases le_total 0 u with h | h
      · exact div_mem_slitPlane_of_re_pos (hrre u hu) (by
          rw [add_re, ofReal_re]; exact add_pos_of_pos_of_nonneg hbre h)
      have hinv : ((b + u) / r u)⁻¹ = (b - u) / r u := by
        rw [inv_div, div_eq_div_iff hpne (hrne u hu), ← sq, mul_comm (b - u), hprod]
      rw [← inv_mem_slitPlane_iff, hinv]
      exact div_mem_slitPlane_of_re_pos (hrre u hu) (by
        rw [sub_re, ofReal_re]; exact sub_pos.mpr (h.trans_lt hbre))
    have hq : HasDerivAt (fun u : ℝ => b ^ 2 - (u : ℂ) ^ 2) (-(2 * (u : ℂ))) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.pow 2).const_sub (b ^ 2)
    have hr : HasDerivAt r (-(2 * (u : ℂ)) / (2 * r u)) u := by
      simpa only [r, Complex.sqrt, one_div] using hq.cpow_half (hQ u hu)
    have hp : HasDerivAt (fun u : ℝ => b + (u : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_add b
    have hlog := ((hp.div hr (hrne u hu)).clog_real hslit).div_const b
    convert hlog using 1
    have hrn := hrne u hu
    rw [← hr2 u]
    simp only [Pi.div_apply]
    field_simp
    linear_combination -hr2 u
  have hcont : ContinuousOn (fun u : ℝ => (b ^ 2 - (u : ℂ) ^ 2)⁻¹) (uIcc x y) :=
    (by fun_prop : Continuous fun u : ℝ => b ^ 2 - (u : ℂ) ^ 2).continuousOn.inv₀
      fun u hu => by rw [← hr2 u]; exact pow_ne_zero 2 (hrne u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]

/-- `∫₀¹ du/(a² + 1 − u²) = ln((1 + b)/a)/b` with `b = (1 + a²)^{1/2}`, for `Re a > 0`. -/
theorem integral_inv_sq_add_one_sub_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ u in (0 : ℝ)..1, (a ^ 2 + 1 - ((u ^ 2 : ℝ) : ℂ))⁻¹ =
      log ((1 + sqrt (1 + a ^ 2)) / a) / sqrt (1 + a ^ 2) := by
  set b := sqrt (1 + a ^ 2)
  have hb2 : b ^ 2 = 1 + a ^ 2 := sq_sqrt _
  have ha2 := sq_mem_slitPlane_of_re_pos ha
  have hb : 0 < b.re := (sqrt_re_pos_iff _).2 (by
    rw [add_comm]
    simpa using add_ofReal_mem_slitPlane ha2 (show (0 : ℝ) ≤ 1 by norm_num))
  have hbne : b ≠ 0 := fun h => by simp [h] at hb
  have hQ (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : b ^ 2 - (u : ℂ) ^ 2 ∈ slitPlane := by
    rw [uIcc_of_le zero_le_one] at hu
    rw [show b ^ 2 - (u : ℂ) ^ 2 = a ^ 2 + ((1 - u ^ 2 : ℝ) : ℂ) by
      rw [hb2]; push_cast; ring]
    exact add_ofReal_mem_slitPlane ha2 (by nlinarith [hu.1, hu.2])
  have h := integral_inv_sq_sub_sq_of_re_pos hb hQ
  have hr0 : sqrt (b ^ 2) = b := by simpa only [Complex.sqrt] using sq_cpow_two_inv hb
  have hr1 : sqrt (b ^ 2 - 1) = a := by
    rw [hb2, add_sub_cancel_left]
    simpa only [Complex.sqrt] using sq_cpow_two_inv ha
  simp only [ofReal_one, ofReal_zero, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero,
    add_zero, hr0, hr1, div_self hbne, log_one] at h
  simpa only [ofReal_pow, hb2, add_comm] using h

/-- The integral of `1/(c² + u²)` between real endpoints for `Re c ≠ 0`. -/
theorem integral_inv_sq_add_sq_of_re_ne_zero {c : ℂ} (hcre : c.re ≠ 0) (x y : ℝ) :
    ∫ u in x..y, (c ^ 2 + (u : ℂ) ^ 2)⁻¹ = (arctan (y / c) - arctan (x / c)) / c := by
  have hcne : c ≠ 0 := fun h => by simp [h] at hcre
  have hNne (u : ℝ) : c + u * I ≠ 0 := ne_of_apply_ne re (by simpa using hcre)
  have hDne (u : ℝ) : c - u * I ≠ 0 := ne_of_apply_ne re (by simpa using hcre)
  have hslit (u : ℝ) : (c + u * I) / (c - u * I) ∈ slitPlane := by
    rcases hcre.lt_or_gt with h | h
    · apply div_mem_slitPlane_of_re_neg <;> simpa using h
    · apply div_mem_slitPlane_of_re_pos <;> simpa using h
  have hden (u : ℝ) : c ^ 2 + (u : ℂ) ^ 2 = (c + u * I) * (c - u * I) := by
    linear_combination (u : ℂ) ^ 2 * I_sq
  have hderiv (u : ℝ) (_ : u ∈ uIcc x y) :
      HasDerivAt (fun u : ℝ => -I / 2 * log ((c + u * I) / (c - u * I)) / c)
        (c ^ 2 + (u : ℂ) ^ 2)⁻¹ u := by
    have hN : HasDerivAt (fun u : ℝ => c + u * I) I u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_add c
    have hD : HasDerivAt (fun u : ℝ => c - u * I) (-I) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.mul_const I).const_sub c
    have hlog := (((hN.div hD (hDne u)).clog_real (hslit u)).const_mul (-I / 2)).div_const c
    convert hlog using 1
    have := hNne u
    have := hDne u
    rw [hden]
    simp only [Pi.div_apply]
    field_simp
    linear_combination 2 * c * I_sq
  have hcont : ContinuousOn (fun u : ℝ => (c ^ 2 + (u : ℂ) ^ 2)⁻¹) (uIcc x y) :=
    (by fun_prop : Continuous fun u : ℝ => c ^ 2 + (u : ℂ) ^ 2).continuousOn.inv₀
      fun u _ => by rw [hden]; exact mul_ne_zero (hNne u) (hDne u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hat (u : ℝ) : arctan (u / c) = -I / 2 * log ((c + u * I) / (c - u * I)) := by
    rw [arctan]
    congr 2
    field_simp
  rw [hat, hat, sub_div]

end Complex
