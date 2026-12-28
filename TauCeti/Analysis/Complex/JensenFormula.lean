/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Integrability.PosLog
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Jensen's inequality at a zero of the centre, and relative zero counts

Mathlib's `AnalyticOnNhd.sum_divisor_le` bounds the number of zeros of `f` in `closedBall c r` by
`log (M / ‖f c‖) / log (R / r)` when `f` is analytic on `closedBall c R`, bounded by `M ≥ 1` on
`sphere c R`, and nonzero at the centre. This file removes the last hypothesis: if `f` vanishes to
finite order `m` at `c`, with trailing coefficient `a = meromorphicTrailingCoeffAt f c`, then the
number of zeros in `closedBall c r` is at most `m + (log (M / ‖a‖) - m log R) / log (R / r)`.
For `m = 0` the trailing coefficient is `f c` and this is Mathlib's bound.

At a centre where `f` does not vanish, the file also counts zeros under a bound
`‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R` relative to the value at the centre. The hypothesis `1 ≤ M`
of Mathlib's bound is then automatic, by the maximum modulus principle
(`DiffContOnCl.one_le_of_forall_mem_sphere_norm_le_mul`).

The value `‖a‖` cannot simply replace `‖f c‖` in Mathlib's bound: for `f z = z`, `c = 0`,
`r = 1/4`, `R = 1/2` and `M = 1` there is one zero in `closedBall 0 (1/4)` while
`log (M / ‖a‖) / log (R / r) = 0`. Here the bound is `1 + log 2 / log 2 = 2`.

When `f` is holomorphic and zero-free on a closed disc, the mean value property of Jensen's
formula replaces the circle average of `log ‖f‖` by `log ‖f c‖`, so the boundary `L¹` norm of
`log ‖f‖` is determined by the mean of `log⁺ ‖f‖`.

Exponentiating the sub-mean-value inequality for `log ‖f‖` with Jensen's inequality for `exp`
gives the sub-mean-value inequality for `‖f‖ ^ p`, for every `p ≥ 0`, on circles and, after
polar integration, on discs. For `p < 1` this does not follow from the mean value property of `f`
and Hölder's inequality.

## Main results

* `AnalyticOnNhd.sum_divisor_le_analyticOrderNatAt_add` — Jensen's bound for the number of zeros
  of `f` in a disc about a point where `f` has finite order.
* `AnalyticOnNhd.sum_divisor_le_log_div_log`: at most `log M / log (R / r)` zeros in
  `closedBall z₀ r` under a relative bound `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`, with
  `f z₀ ≠ 0`.
* `AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset`: the same count for any closed
  disc contained in `closedBall z₀ r`, not necessarily centred at `z₀`.
* `AnalyticOnNhd.finsum_analyticOrderNatAt_le_log_div_log`: the same count written as a sum over
  the zeros `ρ` with `‖ρ - z₀‖ ≤ r`, each weighted by its order `analyticOrderNatAt f ρ`.
* `AnalyticOnNhd.sum_divisor_half_le`: at most `log M / log 2` zeros in `closedBall z₀ (R / 2)`
  under the same bound.
* `AnalyticOnNhd.le_circleAverage_log_norm`: Jensen's inequality from below, the circle average of
  `log ‖f‖` is at least `k * log r + log ‖τ‖`, where `k` is the order of `f` at the centre and `τ`
  its trailing coefficient there.
* `AnalyticOnNhd.log_norm_le_circleAverage_log_norm`: sub-mean-value inequality
  `Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r` when `f` is analytic near
  `closedBall c |r|` and `f c ≠ 0` (the order-zero case, valid also at `r = 0`).
* `AnalyticOnNhd.exists_forall_le_circleAverage_log_norm`: for `f` analytic on `ball c R` and
  `s > 0`, a uniform lower bound for these averages on the circles with radii in `[s, R)`.
* `AnalyticOnNhd.circleAverage_abs_log_norm_of_ne_zero`: for `f` holomorphic and zero-free on a
  closed disc about `c`, the circle average of `|log ‖f‖|` is twice that of `log⁺ ‖f‖` minus
  `log ‖f c‖`.
* `AnalyticOnNhd.norm_rpow_le_circleAverage`: for `0 ≤ p`, `‖f c‖ ^ p` is at most the circle
  average of `‖f‖ ^ p`, by Jensen's inequality for `exp` applied to the sub-mean-value inequality
  for `log ‖f‖`.
* `AnalyticOnNhd.norm_rpow_le_setAverage_ball`: the same sub-mean-value inequality for the average
  of `‖f‖ ^ p` over a disc, by polar integration.

## Implementation notes

The termwise comparison of the two discs adapts the proof of Mathlib's
`AnalyticOnNhd.sum_divisor_le` by Stefan Kebekus. The centre, whose term in Jensen's sum vanishes,
is kept separately with its order `m` and trailing coefficient instead of being excluded by
`f c ≠ 0`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, §11.
* E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., §3.61.
-/

public section

open Metric MeromorphicOn Real

variable {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}

/-- Termwise comparison behind Jensen's bound: a zero `u ≠ c` of `f` in `closedBall c r`
contributes at least `log (R / r)` to the sum in Jensen's formula on `closedBall c R`, other
points of `closedBall c R` contribute nonnegatively, and the centre, whose term in that sum
vanishes, is accounted for separately. -/
private lemma divisor_mul_log_le (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (u : ℂ) :
    (divisor f (closedBall c r) u : ℝ) * log (R / r) ≤
      divisor f (closedBall c R) u * log (R * ‖c - u‖⁻¹) +
        if u = c then analyticOrderNatAt f c * log (R / r) else 0 := by
  have hR : 0 < R := hr.trans hrR
  have hrRball : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hrR.le
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono hrRball
  by_cases huc : u = c
  · subst huc
    simp [hfr.meromorphicOn.divisor_eq_analyticOrderNatAt (hf u (mem_closedBall_self hR.le))
      (mem_closedBall_self hr.le)]
  simp only [huc, ↓reduceIte, add_zero]
  by_cases huR : u ∈ closedBall c R
  · have hnonneg : (0 : ℝ) ≤ divisor f (closedBall c R) u := mod_cast hf.divisor_nonneg u
    have hdist : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm huc))
    by_cases hur : u ∈ closedBall c r
    · rw [hfr.meromorphicOn.divisor_apply hur, ← hf.meromorphicOn.divisor_apply huR]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hR hr) ?_) hnonneg
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hR.le hdist (by simpa [dist_eq_norm'] using hur)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur, Int.cast_zero, zero_mul]
      refine mul_nonneg hnonneg (log_nonneg ?_)
      rw [← div_eq_mul_inv, one_le_div hdist]
      simpa [dist_eq_norm'] using huR
  · have hur : u ∉ closedBall c r := fun h ↦ huR (hrRball h)
    simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huR]

/-- The sum of `divisor_mul_log_le` over all points: the number of zeros in `closedBall c r`,
times `log (R / r)`, is at most the zero sum of Jensen's formula on `closedBall c R` plus
`m log (R / r)`, where `m` is the order at the centre. -/
private lemma sum_divisor_mul_log_le (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) * log (R / r) ≤
      ∑ᶠ u, divisor f (closedBall c R) u * log (R * ‖c - u‖⁻¹) +
        analyticOrderNatAt f c * log (R / r) := by
  set L := (analyticOrderNatAt f c : ℝ) * log (R / r)
  have hDr := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hDR := (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  have hmul {D : ℂ → ℤ} (g : ℂ → ℝ) : (fun u ↦ (D u : ℝ) * g u).support ⊆ D.support :=
    (Function.support_mul_subset_left _ _).trans (Function.support_comp_subset Int.cast_zero _)
  have hite : (fun u : ℂ ↦ if u = c then L else 0).support ⊆ {c} := fun u hu ↦
    by_contra fun h ↦ hu (by simp [Set.mem_singleton_iff.not.1 h])
  have hsingle : ∑ᶠ u : ℂ, (if u = c then L else 0) = L := by
    rw [finsum_eq_single _ c fun u hu ↦ by simp [hu]]
    simp
  have hcast : ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) =
      ∑ᶠ u, (divisor f (closedBall c r) u : ℝ) := map_finsum (Int.castRingHom ℝ) hDr
  rw [hcast, finsum_mul, ← hsingle, ← finsum_add_distrib (hDR.subset (hmul _))
    ((Set.finite_singleton c).subset hite)]
  refine finsum_le_finsum (hDr.subset (hmul _)) ((hDR.union (Set.finite_singleton c)).subset
    ((Function.support_add _ _).trans (Set.union_subset_union (hmul _) hite)))
    fun u ↦ divisor_mul_log_le hr hrR hf u

/-- **Jensen's bound at a zero of the centre.** Let `f` be analytic on `closedBall c R`, bounded
by `M ≥ 1` on `sphere c R`, and of finite order `m` at `c` with trailing coefficient `a`. Then for
`0 < r < R` the number of zeros of `f` in `closedBall c r`, counted with multiplicity, is at most
`m + (log (M / ‖a‖) - m log R) / log (R / r)`.

This follows from Jensen's formula `MeromorphicOn.circleAverage_log_norm`, in which the centre
contributes `m log R + log ‖a‖` and every other zero of the smaller disc at least
`log (R / r)`. -/
theorem AnalyticOnNhd.sum_divisor_le_analyticOrderNatAt_add {M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hfc : analyticOrderAt f c ≠ ⊤) (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) ≤
      analyticOrderNatAt f c + (log (M / ‖meromorphicTrailingCoeffAt f c‖) -
        analyticOrderNatAt f c * log R) / log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hsphere : sphere c |R| ⊆ closedBall c R := sphere_abs_subset_closedBall hR.le
  have jensen := (abs_of_pos hR ▸ hf.meromorphicOn).circleAverage_log_norm hR.ne'
  rw [abs_of_pos hR, hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf c hcR) hcR,
    Int.cast_natCast] at jensen
  have havg : circleAverage (log ‖f ·‖) c R ≤ log M := by
    refine circleAverage_mono_on_of_le_circle
      (hf.mono hsphere).meromorphicOn.circleIntegrable_log_norm fun z hz ↦ ?_
    rcases eq_or_ne (f z) 0 with h | h
    · simpa [h] using log_nonneg hM
    · exact log_le_log (norm_pos_iff.2 h) (hbound z (abs_of_pos hR ▸ hz))
  have ha : 0 < ‖meromorphicTrailingCoeffAt f c‖ :=
    norm_pos_iff.2 <| (hf c hcR).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero
      (by simpa [(hf c hcR).meromorphicOrderAt_eq] using hfc)
  have hsum := sum_divisor_mul_log_le hr hrR hf
  rw [log_div (by linarith) ha.ne', ← sub_le_iff_le_add', le_div_iff₀ (log_pos
    ((one_lt_div hr).2 hrR)), sub_mul]
  linarith

namespace AnalyticOnNhd

open Set

variable {z₀ : ℂ}

/-- **Jensen's count with a relative bound.** Let `f` be analytic on `closedBall z₀ R` with
`0 < r < R`, `f z₀ ≠ 0` and `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`. Then the number of zeros of `f`
in `closedBall z₀ r`, counted with multiplicity, is at most `log M / log (R / r)`. -/
theorem sum_divisor_le_log_div_log (hf : AnalyticOnNhd ℂ f (closedBall z₀ R))
    (hr : 0 < r) (hrR : r < R) (hz₀ : f z₀ ≠ 0) {M : ℝ}
    (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) :
    ((∑ᶠ ρ, divisor f (closedBall z₀ r) ρ : ℤ) : ℝ) ≤ Real.log M / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hc : (f z₀)⁻¹ ≠ 0 := inv_ne_zero hz₀
  have := AnalyticOnNhd.sum_divisor_le (f := (f z₀)⁻¹ • f) (c := z₀) (r := r) (R := R) (M := M)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR])
    ((hf.differentiableOn.diffContOnCl_ball Subset.rfl).one_le_of_forall_mem_sphere_norm_le_mul
      hR hz₀ hM)
    (by rw [abs_of_pos hR]; exact fun x hx ↦ analyticAt_const.smul (hf x hx))
    (by simp [hz₀]) fun w hw ↦ by
      rw [abs_of_pos hR] at hw
      rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hz₀), mul_comm]
      exact hM w hw
  rwa [abs_of_pos hr, divisor_const_smul hc, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ hz₀, norm_one, div_one] at this

/-- **Jensen's count on an off-centre disc.** Let `f` be analytic on `closedBall z₀ R` with
`0 < r < R`, `f z₀ ≠ 0` and `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`. Then every closed disc
`closedBall s t` inside `closedBall z₀ r` contains at most `log M / log (R / r)` zeros of `f`,
counted with multiplicity. -/
theorem sum_divisor_le_log_div_log_of_closedBall_subset
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hr : 0 < r) (hrR : r < R) (hz₀ : f z₀ ≠ 0)
    {M : ℝ} (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) {s : ℂ} {t : ℝ}
    (hst : closedBall s t ⊆ closedBall z₀ r) :
    ((∑ᶠ ρ, divisor f (closedBall s t) ρ : ℤ) : ℝ) ≤ Real.log M / Real.log (R / r) := by
  classical
  have hrR' : closedBall z₀ r ⊆ closedBall z₀ R := closedBall_subset_closedBall hrR.le
  have hle : ∑ᶠ ρ, divisor f (closedBall s t) ρ ≤ ∑ᶠ ρ, divisor f (closedBall z₀ r) ρ := by
    refine finsum_le_finsum ((divisor f _).finiteSupport (isCompact_closedBall _ _))
      ((divisor f _).finiteSupport (isCompact_closedBall _ _)) fun ρ ↦ ?_
    rw [(hf.mono (hst.trans hrR')).divisor_closedBall_apply,
      (hf.mono hrR').divisor_closedBall_apply]
    split_ifs with h₁ h₂
    · exact le_rfl
    · refine absurd ⟨?_, h₁.2⟩ h₂
      simpa [dist_eq_norm] using hst (by simpa [dist_eq_norm] using h₁.1)
    · positivity
    · exact le_rfl
  exact (Int.cast_le.mpr hle).trans (hf.sum_divisor_le_log_div_log hr hrR hz₀ hM)

/-- **Jensen's count over the zeros.** Let `f` be analytic on `closedBall z₀ R` with `0 ≤ r < R`,
`f z₀ ≠ 0` and `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`. Then the zeros `ρ` of `f` with
`‖ρ - z₀‖ ≤ r`, each counted `analyticOrderNatAt f ρ` times, number at most
`log M / log (R / r)`. For `0 < r` this is `AnalyticOnNhd.sum_divisor_le_log_div_log` with the
divisor sum written as a sum over the zeros; for `r = 0` both sides vanish. -/
theorem finsum_analyticOrderNatAt_le_log_div_log (hf : AnalyticOnNhd ℂ f (closedBall z₀ R))
    (hr : 0 ≤ r) (hrR : r < R) (hz₀ : f z₀ ≠ 0) {M : ℝ}
    (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) :
    ∑ᶠ ρ : {z : ℂ // ‖z - z₀‖ ≤ r ∧ f z = 0}, (analyticOrderNatAt f ρ.val : ℝ) ≤
      Real.log M / Real.log (R / r) := by
  rcases hr.eq_or_lt with rfl | hr
  · have : IsEmpty {z : ℂ // ‖z - z₀‖ ≤ 0 ∧ f z = 0} :=
      ⟨fun z ↦ hz₀ (sub_eq_zero.1 (norm_le_zero_iff.1 z.property.1) ▸ z.property.2)⟩
    simp [finsum_of_isEmpty]
  have hsum := (hf.mono (closedBall_subset_closedBall hrR.le)).finsum_subtype_eq_finsum_divisor
    (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at hsum
  have hcast : ((∑ᶠ ρ, divisor f (closedBall z₀ r) ρ : ℤ) : ℝ) =
      ∑ᶠ ρ, (divisor f (closedBall z₀ r) ρ : ℝ) :=
    map_finsum (Int.castRingHom ℝ)
      ((divisor f (closedBall z₀ r)).finiteSupport (isCompact_closedBall _ _))
  rw [hsum, ← hcast]
  exact hf.sum_divisor_le_log_div_log hr hrR hz₀ hM

/-- **Jensen's count in the classical normalization.** Let `f` be analytic on `closedBall z₀ R`
with `0 < R`, `f z₀ ≠ 0` and `‖f w‖ ≤ M ‖f z₀‖` on `sphere z₀ R`. Then `f` has at most
`log M / log 2` zeros in `closedBall z₀ (R / 2)`, counted with multiplicity. -/
theorem sum_divisor_half_le (hf : AnalyticOnNhd ℂ f (closedBall z₀ R))
    (hR : 0 < R) (hz₀ : f z₀ ≠ 0) {M : ℝ} (hM : ∀ w ∈ sphere z₀ R, ‖f w‖ ≤ M * ‖f z₀‖) :
    ((∑ᶠ ρ, divisor f (closedBall z₀ (R / 2)) ρ : ℤ) : ℝ) ≤ Real.log M / Real.log 2 := by
  have := hf.sum_divisor_le_log_div_log (r := R / 2) (by linarith) (by linarith) hz₀ hM
  rwa [div_div_cancel₀ hR.ne'] at this

/-- **Jensen's inequality from below.** If `f` is analytic on the closed disc of radius `|r|`
about `c`, with `r ≠ 0`, the circle average of `log ‖f‖` is at least `k * log r + log ‖τ‖`, where
`k` is the order of `f` at `c` and `τ` its trailing coefficient there.

This is Jensen's formula `MeromorphicOn.circleAverage_log_norm` with the contributions of the zeros
other than `c` dropped, each of which is nonnegative.

Two conventions are in force. The radius `r` may be negative, and then `Real.log r = Real.log |r|`,
which matches the circle of radius `|r|` that the average is taken over. If `f` vanishes
identically near `c`, then `analyticOrderNatAt f c = 0` by convention and the trailing coefficient
is `0`, so the inequality reads `0 ≤ 0` through `Real.log 0 = 0` rather than the mathematical
`-∞ ≤ -∞`. -/
theorem le_circleAverage_log_norm (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) (hr : r ≠ 0) :
    analyticOrderNatAt f c * Real.log r + Real.log ‖meromorphicTrailingCoeffAt f c‖ ≤
      circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  rw [hf.meromorphicOn.circleAverage_log_norm hr,
    hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf c (by simp)) (by simp), Int.cast_natCast]
  have hsum : 0 ≤ ∑ᶠ u, (divisor f (closedBall c |r|) u : ℝ) * Real.log (r * ‖c - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall c |r|
    · refine mul_nonneg (mod_cast hf.divisor_nonneg u) ?_
      rcases eq_or_ne u c with rfl | huc
      · simp
      · rw [mem_closedBall, dist_comm, dist_eq_norm] at hu
        have hpos : 0 < ‖c - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huc.symm)
        rw [← Real.log_abs]
        exact Real.log_nonneg (by simpa [← div_eq_mul_inv, abs_div, one_le_div hpos] using hu)
    · simp [hu]
  linarith

/-- **Sub-mean-value inequality for `log ‖f‖`** (Jensen's inequality at a nonvanishing centre).
If `f` is analytic on a neighbourhood of `closedBall c |r|` and `f c ≠ 0`, then
`Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r`. -/
theorem log_norm_le_circleAverage_log_norm (hf : AnalyticOnNhd ℂ f (closedBall c |r|))
    (hfc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hord : analyticOrderNatAt f c = 0 := by
      by_contra hne
      exact hfc (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
    have htrail : meromorphicTrailingCoeffAt f c = f c :=
      (hf c (mem_closedBall_self (abs_nonneg r))).meromorphicTrailingCoeffAt_of_ne_zero hfc
    simpa [hord, htrail] using hf.le_circleAverage_log_norm hr

/-- By Jensen's inequality, the circle averages of `log ‖f‖` of a function analytic on `ball c R`
are bounded below on the circles about `c` with radii in `[s, R)`, for any `s > 0`. -/
theorem exists_forall_le_circleAverage_log_norm (hf : AnalyticOnNhd ℂ f (ball c R)) {s : ℝ}
    (hs : 0 < s) : ∃ L, ∀ r ∈ Ico s R, L ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  refine ⟨analyticOrderNatAt f c * Real.log s + Real.log ‖meromorphicTrailingCoeffAt f c‖,
    fun r hr ↦ le_trans ?_ ((hf.mono ?_).le_circleAverage_log_norm (hs.trans_le hr.1).ne')⟩
  · gcongr
    exact hr.1
  · rw [abs_of_pos (hs.trans_le hr.1)]
    exact closedBall_subset_ball hr.2

/-- If `f` is holomorphic and zero-free on the closed disc of radius `|r|` about `c`, then the
circle average of `|log ‖f‖|` is twice the circle average of `log⁺ ‖f‖` minus `log ‖f c‖`. In
particular, if `‖f c‖ = 1`, then the circle average of `|log ‖f‖|` is twice that of `log⁺ ‖f‖`:
the positive and negative parts of `log ‖f‖` have the same mean. -/
theorem circleAverage_abs_log_norm_of_ne_zero
    (h₁f : AnalyticOnNhd ℂ f (closedBall c |r|)) (h₂f : ∀ u ∈ closedBall c |r|, f u ≠ 0) :
    circleAverage (fun z ↦ |Real.log ‖f z‖|) c r =
      2 * circleAverage (fun z ↦ log⁺ ‖f z‖) c r - Real.log ‖f c‖ := by
  rw [(h₁f.mono sphere_subset_closedBall).meromorphicOn.circleAverage_abs_log_norm,
    h₁f.circleAverage_log_norm_of_ne_zero h₂f]

section SubMeanValue

open MeasureTheory Filter
open scoped Interval

/-- **Sub-mean-value inequality for `‖f‖ ^ p` on circles.** If `f` is analytic on a neighbourhood
of `closedBall c |r|` and `0 ≤ p`, then `‖f c‖ ^ p` is at most the circle average of `‖f‖ ^ p`.

At a nonvanishing centre this is `AnalyticOnNhd.log_norm_le_circleAverage_log_norm` combined with
Jensen's inequality for the convex function `exp`. For `0 < p`, the zeros of `f` on the circle,
where `exp (Real.log ‖f‖ * p) = 1` differs from `‖f‖ ^ p = 0`, form a discrete set. For `p = 0`
both functions are constantly `1`. -/
theorem norm_rpow_le_circleAverage (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) {p : ℝ}
    (hp : 0 ≤ p) : ‖f c‖ ^ p ≤ circleAverage (fun z ↦ ‖f z‖ ^ p) c r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rcases hp.eq_or_lt with rfl | hp
    · simp [circleAverage_const]
    rw [hfc, norm_zero, Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg fun z _ ↦ by positivity
  -- Off the zeros of `f`, which are discrete in the circle, `‖f‖ ^ p = exp (log ‖f‖ * p)`.
  have hcod : (fun z ↦ Real.exp (Real.log ‖f z‖ * p)) =ᶠ[codiscreteWithin (sphere c |r|)]
      fun z ↦ ‖f z‖ ^ p := by
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall
      (hf.preimage_zero_mem_codiscreteWithin hfc (mem_closedBall_self (abs_nonneg r))
        (isConnected_closedBall (abs_nonneg r)))] with z hz
    exact (Real.rpow_def_of_pos (norm_pos_iff.2 hz) p).symm
  have hae : ∀ᵐ θ ∂volume.restrict (Ι 0 (2 * π)),
      Real.exp (Real.log ‖f (circleMap c r θ)‖ * p) = ‖f (circleMap c r θ)‖ ^ p :=
    ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hr hcod))
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖f z‖) c r :=
    (hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hcont : Continuous fun θ ↦ ‖f (circleMap c r θ)‖ ^ p :=
    ((hf.continuousOn.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap c r)
      (circleMap_mem_sphere' c r)).norm.rpow_const fun _ ↦ Or.inr hp
  have hvol : volume (Ι (0 : ℝ) (2 * π)) ≠ 0 := by
    simp [Real.two_pi_pos.le, Real.pi_pos]
  calc ‖f c‖ ^ p = Real.exp (Real.log ‖f c‖ * p) := Real.rpow_def_of_pos (norm_pos_iff.2 hfc) p
    _ ≤ Real.exp (circleAverage (fun z ↦ Real.log ‖f z‖ * p) c r) := by
      simp_rw [mul_comm _ p, ← smul_eq_mul (a := p), circleAverage_fun_smul]
      gcongr
      exact hf.log_norm_le_circleAverage_log_norm hfc
    _ ≤ circleAverage (fun z ↦ Real.exp (Real.log ‖f z‖ * p)) c r := by
      simp only [circleAverage_eq_intervalAverage]
      exact ConvexOn.map_set_average_le convexOn_exp continuous_exp.continuousOn isClosed_univ hvol
        (by simp [ENNReal.mul_eq_top]) (by simp) (hlog.mul_const p).def'
        ((hcont.intervalIntegrable 0 (2 * π)).def'.congr (hae.mono fun _ h ↦ h.symm))
    _ = circleAverage (fun z ↦ ‖f z‖ ^ p) c r := circleAverage_congr_codiscreteWithin hcod hr

/-- **Sub-mean-value inequality for `‖f‖ ^ p` on discs.** If `f` is analytic on a neighbourhood
of `closedBall c r`, `0 < r` and `0 ≤ p`, then `‖f c‖ ^ p` is at most the average of `‖f‖ ^ p`
over `ball c r`.

This integrates `AnalyticOnNhd.norm_rpow_le_circleAverage` over the radii in polar coordinates
(`TauCeti.integral_annulus_eq_integral_circleMap`). For `1 ≤ p` it also follows from the mean
value property of `f` and Hölder's inequality, but it holds for `0 < p < 1` as well. -/
theorem norm_rpow_le_setAverage_ball (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hr : 0 < r)
    {p : ℝ} (hp : 0 ≤ p) : ‖f c‖ ^ p ≤ ⨍ z in ball c r, ‖f z‖ ^ p := by
  set g : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p
  have hg : ContinuousOn g (closedBall c r) :=
    hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp
  have hgi : IntegrableOn g (closedBall c r) := hg.integrableOn_compact (isCompact_closedBall c r)
  have hball : closedBall c r = {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
    ext z
    simp [dist_eq_norm]
  have hae : ball c r =ᵐ[volume] closedBall c r := (volume.addHaar_closedBall_ae_eq_ball c r).symm
  -- The integral of `g - g c` over the disc is a radial integral of nonnegative circle averages.
  have hnonneg : 0 ≤ ∫ z in closedBall c r, (g z - g c) := by
    have hgi' : IntegrableOn (fun z ↦ g z - g c) (closedBall c r) :=
      hgi.sub (integrableOn_const measure_closedBall_lt_top.ne)
    rw [hball] at hgi' ⊢
    rw [TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr.le hgi']
    refine intervalIntegral.integral_nonneg hr.le fun s hs ↦ smul_nonneg hs.1 ?_
    have hsr : closedBall c |s| ⊆ closedBall c r :=
      closedBall_subset_closedBall (by rw [abs_of_nonneg hs.1]; exact hs.2)
    have hci : CircleIntegrable g c s :=
      (hg.mono (sphere_subset_closedBall.trans hsr)).circleIntegrable'
    -- The angular integral is `2π` times the circle average of `g - g c`.
    have h := TauCeti.circleAverage_eq_integral_neg_pi_pi (f := fun z ↦ g z - g c) (c := c)
      (R := s)
    rw [circleAverage_fun_sub hci (circleIntegrable_const _ _ _), circleAverage_const,
      eq_inv_smul_iff₀ (by positivity)] at h
    rw [← h]
    exact smul_nonneg (by positivity)
      (sub_nonneg.2 ((hf.mono hsr).norm_rpow_le_circleAverage hp))
  have hpos : 0 < volume.real (ball c r) := Metric.measureReal_ball_pos volume c hr
  rw [integral_sub hgi (integrableOn_const measure_closedBall_lt_top.ne), setIntegral_const,
    smul_eq_mul, sub_nonneg, ← setIntegral_congr_set hae, ← measureReal_congr hae] at hnonneg
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hnonneg

end SubMeanValue

end AnalyticOnNhd

/-! ### Example

For the polynomial `f z = z - 1` on `closedBall 0 4` one may take `M = 5`, since
`‖w - 1‖ ≤ 5 = 5 ‖f 0‖` on `sphere 0 4`, so `f` has at most `log 5 / log 2` zeros in
`closedBall 0 2`. -/

example :
    ((∑ᶠ ρ, MeromorphicOn.divisor (· - 1 : ℂ → ℂ) (closedBall 0 2) ρ : ℤ) : ℝ) ≤
      Real.log 5 / Real.log 2 := by
  have hf : AnalyticOnNhd ℂ (· - 1 : ℂ → ℂ) (closedBall 0 4) := fun _ _ ↦ by fun_prop
  have hM (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 4) : ‖w - 1‖ ≤ 5 * ‖(0 : ℂ) - 1‖ := by
    rw [mem_sphere_zero_iff_norm] at hw
    have := norm_sub_le w 1
    norm_num [hw] at this ⊢
    linarith
  have h₂ := hf.sum_divisor_half_le (by norm_num) (by norm_num) hM
  have h42 : (4 : ℝ) / 2 = 2 := by norm_num
  rwa [h42] at h₂
