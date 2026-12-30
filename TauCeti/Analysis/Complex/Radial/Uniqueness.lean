/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.SpecialFunctions.Integrability.PosLog
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Radial limits determine a holomorphic function: the F. and M. Riesz uniqueness theorem

A bounded holomorphic function on a disc whose radial limits equal `a` on a set of angles of
positive measure is the constant `a`. More generally it suffices that the circle averages of
`log⁺ ‖f‖` stay bounded on circles whose radii accumulate at the radius of the disc, as they do
for the functions of bounded characteristic (the Nevanlinna class); for a nonzero such function
the set of angles at which its radial limit is `0` is null. Radial limits are taken along
`r ↦ circleMap c r θ` as `r` increases to the radius `R`, and the set of angles is an arbitrary
subset of `ℝ` of positive outer measure.

This is not a consequence of the identity principle: the boundary values say nothing about an
accumulation point of zeros inside the open disc. In the boundary theory of conformal maps it is
the uniqueness input showing that the preimage under a conformal map of a curve ending at a
boundary point ends at a single point of the circle, since otherwise the map would tend to that
boundary point along almost every radius ending in an arc of the circle.

## Main results

* `TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le` — the sequential form:
  a function holomorphic on the disc whose circle averages of `log⁺ ‖f‖` are bounded on infinitely
  many circles of a sequence with radii in `[s, R)`, and whose values on these circles tend to `0`
  at every angle of a set of positive measure, vanishes on the disc.
* `TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le` — a function
  holomorphic on the disc whose circle averages of `log⁺ ‖f‖` are bounded on circles with radii
  accumulating at `R`, and whose radial limit is `0` on a set of angles of positive measure,
  vanishes on the disc.
* `TauCeti.eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le` — a function
  holomorphic on the disc whose circle averages of `log⁺ ‖f‖` are bounded on circles with radii
  accumulating at `R`, and whose radial limit is `a` on a set of angles of positive measure, is the
  constant `a`.
* `TauCeti.eqOn_const_ball_of_tendsto_circleMap` — a bounded holomorphic function with radial limit
  `a` on a set of angles of positive measure is the constant `a`.

## Implementation notes

Suppose `f` does not vanish identically. Jensen's formula bounds the circle averages of `log ‖f‖`
from below on circles near the boundary (`AnalyticOnNhd.exists_forall_le_circleAverage_log_norm`
in `TauCeti.Analysis.Complex.JensenFormula`), and `log⁺ ‖f‖⁻¹ = log⁺ ‖f‖ - log ‖f‖`, so the
averages of `log⁺ ‖f‖⁻¹` stay bounded along a sequence of radii tending to `R`. On the angles with
radial limit `0`, which up to the countably many zeros of `f` on those circles form a set of
positive measure in one period, `log⁺ ‖f‖⁻¹` tends to `∞`, and Fatou's lemma makes the averages
unbounded.

## References

* F. Riesz and M. Riesz, *Über die Randwerte einer analytischen Funktion*, Quatrième Congrès des
  Mathématiciens Scandinaves, Stockholm (1916), 27–44.
* P. L. Duren, *Theory of Hᵖ Spaces*, Chapter 2.
-/

public section

open Filter Metric MeasureTheory Set Topology
open Real
open scoped ENNReal

variable {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}

namespace TauCeti

/-- **F. and M. Riesz uniqueness theorem, sequential form.** Let `f` be holomorphic on the disc
`ball c R`, and let `ρ n ∈ [s, R)` be radii, with `s > 0`, on whose circles about `c` the averages
of `log⁺ ‖f‖` are at most `C` for infinitely many `n`. If `f (circleMap c (ρ n) θ)` tends to `0`
for every angle `θ` of a set `E` of positive measure, then `f` vanishes on the disc.

The radii need not converge. This form applies to boundary values that are only reached along a
sequence of circles almost everywhere, as for limits in `L²` of the circle restrictions. -/
theorem eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le
    {ρ : ℕ → ℝ} {s C : ℝ} {E : Set ℝ} (hf : DifferentiableOn ℂ f (ball c R)) (hs : 0 < s)
    (hρ : ∀ n, ρ n ∈ Ico s R)
    (hC : ∃ᶠ n in atTop, circleAverage (fun z ↦ log⁺ ‖f z‖) c (ρ n) ≤ C)
    (hE : volume E ≠ 0) (hlim : ∀ θ ∈ E, Tendsto (fun n ↦ f (circleMap c (ρ n) θ)) atTop (𝓝 0)) :
    EqOn f 0 (ball c R) := by
  by_contra hne
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ ball c R, f w ≠ 0 := by
    simpa [EqOn] using hne
  have han : AnalyticOnNhd ℂ f (ball c R) := hf.analyticOnNhd isOpen_ball
  -- By Jensen's inequality the averages of `log ‖f‖` are at least `L` on the circles.
  obtain ⟨L, hL⟩ := han.exists_forall_le_circleAverage_log_norm hs
  have hρ0 : ∀ n, 0 < ρ n := fun n ↦ hs.trans_le (hρ n).1
  have hmem : ∀ n, ρ n ∈ Ioo 0 R := fun n ↦ ⟨hρ0 n, (hρ n).2⟩
  -- Up to the zeros of `f` on the circles, the angles with limit `0` are angles along which `f`
  -- tends to `0` through nonzero values; Fatou's lemma makes these null, as the averages of
  -- `log⁺ ‖f‖⁻¹ = log⁺ ‖f‖ - log ‖f‖` on the circles are at most `C - L` infinitely often.
  have hfatou : ∃ᶠ n in atTop, CircleIntegrable (fun z ↦ log⁺ ‖f z‖⁻¹) c (ρ n) ∧
      circleAverage (fun z ↦ log⁺ ‖f z‖⁻¹) c (ρ n) ≤ C - L :=
    hC.mono fun n hn ↦ by
      have hmero := (han.mono (Metric.sphere_abs_subset_ball (hmem n))).meromorphicOn
      exact ⟨hmero.circleIntegrable_posLog_inv_norm, by
        rw [hmero.circleAverage_posLog_inv_norm]
        linarith [hn, hL (ρ n) (hρ n)]⟩
  refine hE <| measure_mono_null ?_ <|
    measure_union_null (measure_iUnion_null fun n ↦
      han.volume_setOf_circleMap_eq_zero hw hfw (hρ0 n) (hρ n).2)
    hfatou.volume_setOf_tendsto_circleMap_nhdsNE_zero
  intro θ hθ
  refine or_iff_not_imp_left.2 fun hθN ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlim θ hθ)
      (.of_forall fun n h ↦ hθN (mem_iUnion.2 ⟨n, h⟩))

/-- **F. and M. Riesz uniqueness theorem.** Let `f` be holomorphic on the disc `ball c R`, with
circle averages of `log⁺ ‖f‖` at most `C` on circles about `c` whose radii accumulate at `R` from
below. If the radial limit of `f` is `0` at every angle of a set `E` of positive measure, then `f`
vanishes on the disc.

The bound holds for every function of bounded characteristic, in particular for every bounded
function (`TauCeti.eqOn_const_ball_of_tendsto_circleMap`). The radial limit at the angle `θ` is
taken along `r ↦ circleMap c r θ` as `r` increases to `R`. -/
theorem eqOn_zero_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le
    {C : ℝ} {E : Set ℝ} (hf : DifferentiableOn ℂ f (ball c R))
    (hC : ∃ᶠ r in 𝓝[<] R, circleAverage (fun z ↦ log⁺ ‖f z‖) c r ≤ C)
    (hE : volume E ≠ 0)
    (hlim : ∀ θ ∈ E, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R) (𝓝 0)) :
    EqOn f 0 (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- Radii `ρ n ∈ (R / 2, R)` tending to `R` along which the averages of `log⁺ ‖f‖` are at most `C`.
  obtain ⟨ρ, hρlim, hρ⟩ := exists_seq_forall_of_frequently
    (hC.and_eventually (Ioo_mem_nhdsLT (half_lt_self hR)))
  exact eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le hf (half_pos hR)
    (fun n ↦ ⟨(hρ n).2.1.le, (hρ n).2.2⟩) (.of_forall fun n ↦ (hρ n).1) hE
    fun θ hθ ↦ (hlim θ hθ).comp hρlim

/-- **F. and M. Riesz uniqueness theorem, for an arbitrary limit.** Let `f` be holomorphic on the
disc `ball c R`, with circle averages of `log⁺ ‖f‖` at most `C` on circles about `c` whose radii
accumulate at `R` from below. If the radial limit of `f` is `a` at every angle of a set `E` of
positive measure, then `f` is the constant `a` on the disc. The radial limit at the angle `θ` is
taken along `r ↦ circleMap c r θ` as `r` increases to `R`. -/
theorem eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le
    {a : ℂ} {C : ℝ} {E : Set ℝ} (hf : DifferentiableOn ℂ f (ball c R))
    (hC : ∃ᶠ r in 𝓝[<] R, circleAverage (fun z ↦ log⁺ ‖f z‖) c r ≤ C)
    (hE : volume E ≠ 0)
    (hlim : ∀ θ ∈ E, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R) (𝓝 a)) :
    EqOn f (fun _ ↦ a) (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hg : DifferentiableOn ℂ (fun z ↦ f z - a) (ball c R) := hf.sub_const a
  -- `log⁺ ‖f - a‖ ≤ log⁺ ‖f‖ + (log⁺ ‖a‖ + log 2)`, so `f - a` has bounded averages too.
  have hC' : ∃ᶠ r in 𝓝[<] R,
      circleAverage (fun z ↦ log⁺ ‖f z - a‖) c r ≤ C + (log⁺ ‖a‖ + Real.log 2) := by
    refine (hC.and_eventually (Ioo_mem_nhdsLT hR)).mono fun r ⟨_, hr0⟩ ↦ ?_
    exact ((hf.circleIntegrable_posLog_norm (by rw [abs_of_pos hr0.1]; exact hr0.2))
      |>.circleAverage_posLog_norm_sub_const_le a).trans (by linarith)
  intro z hz
  exact sub_eq_zero.1 <| eqOn_zero_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le
    hg hC' hE (fun θ hθ ↦ by simpa using (hlim θ hθ).sub_const a) hz

/-- **F. and M. Riesz uniqueness theorem, bounded form.** A bounded holomorphic function on the
disc `ball c R` whose radial limit is `a` at every angle of a set of positive measure is the
constant `a`. The radial limit at the angle `θ` is taken along `r ↦ circleMap c r θ` as `r`
increases to `R`. -/
theorem eqOn_const_ball_of_tendsto_circleMap {a : ℂ} {M : ℝ} {E : Set ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M)
    (hE : volume E ≠ 0)
    (hlim : ∀ θ ∈ E, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R) (𝓝 a)) :
    EqOn f (fun _ ↦ a) (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- On every circle inside the disc, `log⁺ ‖f‖` is at most `log⁺ M`.
  refine eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le (C := log⁺ M)
    hf (Eventually.frequently ?_) hE hlim
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact circleAverage_mono_on_of_le_circle
    (hf.circleIntegrable_posLog_norm (by rw [abs_of_pos hr.1]; exact hr.2))
    fun z hz ↦ posLog_le_posLog (by linarith [norm_nonneg (f z)])
      (hM z (Metric.sphere_abs_subset_ball hr hz))

end TauCeti
