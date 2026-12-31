/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.LaplaceTransform.BoundedVariation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integrated inversion of an improper Laplace transform

Let `f : ℝ → E` take values in a complex Banach space and let its improper Laplace integral
converge at some point `s₀`, with transform `F`. On a vertical line `Re s = x` with `x > 0` and
`x > Re s₀`, the symmetric truncations of the inverse Laplace integral of `F(s) / s` converge at
every real `t`:

`(2π)⁻¹ ∫_{-T}^{T} e^{(x+iy)t} F(x+iy) / (x+iy) dy ⟶ ∫₀^t f(u) du` for `t ≥ 0`, and `⟶ 0` for
`t < 0`.

Neither absolute convergence of the Laplace integral nor any regularity of `f` is assumed. The line
has to lie to the right of `0` even if the Laplace integral converges further to the left: for
`f(t) = e^{-t}` and `-1 < x < 0` the limit at `t > 0` is `-e^{-t}`, which differs from
`∫₀^t f(u) du = 1 - e^{-t}` by the residue of `e^{ts} F(s) / s` at `s = 0`.

## Main results

* `TauCeti.ImproperLaplaceConvergent.tendsto_bromwich_div`: the integrated inversion formula.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), Theorem 27.1, p. 179.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {s₀ : ℂ}

/-- If the improper Laplace integral of `f` converges at `s₀`, then for `Re s > max (Re s₀) 0` the
Laplace integral of the primitive `t ↦ ∫₀^t f(u) du` converges absolutely at `s`, and its value is
the transform of `f` divided by `s`. -/
private theorem hasLaplace_intervalIntegral (hf : ImproperLaplaceConvergent f s₀) {s : ℂ}
    (hs₀ : s₀.re < s.re) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) s (s⁻¹ • improperLaplace f s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hs₀ hs)
  obtain ⟨hr₀, hr⟩ := max_lt_iff.mp hr
  have hfr := (hf.of_re_lt (s := r) hr₀).hasImproperLaplace
  obtain ⟨C, hC⟩ := hfr.exists_norm_intervalIntegral_le_mul_exp hr
  obtain ⟨G, hG, hF⟩ := hfr.locallyIntegrableOn.exists_hasLaplace_primitive (s₀ := 0) (s := s)
    (c := 0) (by simpa using hC) (by simpa using hrs)
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_smul, sub_zero, zero_add] at hG hF
  rwa [hF.improperLaplace_eq, inv_smul_smul₀ (ne_zero_of_re_pos hs)]

/-- **The integrated inversion formula.** If the improper Laplace integral of `f` converges at `s₀`,
then on every line `Re s = x` with `x > Re s₀` and `x > 0`, and for every real `t`, the symmetric
truncations of the inverse Laplace integral of `s ↦ improperLaplace f s / s` converge to
`∫₀^t f(u) du` if `t ≥ 0` and to `0` if `t < 0`. -/
theorem ImproperLaplaceConvergent.tendsto_bromwich_div (hf : ImproperLaplaceConvergent f s₀)
    {x : ℝ} (hs₀ : s₀.re < x) (hx : 0 < x) (t : ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * π : ℂ)⁻¹ • ∫ y in -T..T, cexp ((x + y * I) * t) •
        (((x : ℂ) + y * I)⁻¹ • improperLaplace f (x + y * I)))
      atTop (𝓝 (if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0)) := by
  have hloc := hf.hasImproperLaplace.locallyIntegrableOn
  have hint (a b : ℝ) : IntervalIntegrable ((Ioi 0).indicator f) volume a b := by
    rw [intervalIntegrable_iff, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
    exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      fun u hu ↦ ⟨le_of_lt hu.1, hu.2.2⟩
  -- the primitive of `f`, extended by `0` to the negative half-line, is a primitive on `ℝ`
  set Φ : ℝ → E := (Ioi 0).indicator fun u ↦ ∫ v in (0 : ℝ)..u, f v with hΦ
  have hΦ_eq : Φ = fun u ↦ ∫ v in (0 : ℝ)..u, (Ioi 0).indicator f v := by
    ext u
    rcases le_or_gt u 0 with hu | hu
    · rw [hΦ, indicator_of_notMem (notMem_Ioi.mpr hu), intervalIntegral.integral_zero_ae]
      refine .of_forall fun v hv ↦ indicator_of_notMem (notMem_Ioi.mpr ?_) f
      exact (uIoc_of_ge hu ▸ hv).2
    · rw [hΦ, indicator_of_mem (mem_Ioi.mpr hu)]
      refine (intervalIntegral.integral_congr_ae (.of_forall fun v hv ↦ ?_)).symm
      exact indicator_of_mem (uIoc_of_le hu.le ▸ hv).1 f
  have hΦt : Φ t = if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hΦ, indicator_of_notMem (notMem_Ioi.mpr ht.le), ite_eq_right ht.not_ge]
    · simp [hΦ]
    · rw [hΦ, indicator_of_mem (mem_Ioi.mpr ht), ite_eq_left ht.le]
  have hsmul (s : ℂ) : (fun u : ℝ ↦ cexp (-s * u) • Φ u) =
      (Ioi 0).indicator fun u : ℝ ↦ cexp (-s * u) • ∫ v in (0 : ℝ)..u, f v :=
    (indicator_smul _ _ _).symm
  have hL (y : ℝ) := hasLaplace_intervalIntegral hf (s := x + y * I) (by simpa) (by simpa)
  have hcont : Continuous Φ := hΦ_eq ▸ intervalIntegral.continuous_primitive hint 0
  have hexp : Integrable fun u : ℝ ↦ Real.exp (-x * u) • Φ u := by
    have h := (integrable_indicator_iff measurableSet_Ioi).mpr (hL 0).integrableOn
    rw [← hsmul] at h
    refine h.congr (.of_forall fun u ↦ ?_)
    simp [← Complex.coe_smul]
  have hbv : BoundedVariationOn Φ (Icc (t - 1) (t + 1)) := by
    have h := (hint (min 0 (t - 1)) (max 0 (t + 1)))
      |>.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) (by simp)
      |>.boundedVariationOn
    rw [hΦ_eq]
    exact h.mono (Icc_subset_uIcc.trans' (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))
  have hlim := tendsto_truncated_laplaceInv_of_boundedVariationOn hexp one_pos hbv
  rw [hcont.continuousWithinAt.leftLim_eq, hcont.continuousWithinAt.rightLim_eq, ← two_smul ℝ,
    inv_smul_smul₀ two_ne_zero, hΦt] at hlim
  refine hlim.congr fun T ↦ ?_
  simp only [hsmul, integral_indicator measurableSet_Ioi, (hL _).integral_eq]
  rw [← Complex.coe_smul]
  simp

end TauCeti
