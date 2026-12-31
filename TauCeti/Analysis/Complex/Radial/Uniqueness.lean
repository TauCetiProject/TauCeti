/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Normed.Module.HahnBanach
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

Throughout, `f` takes values in a complex normed space.

* `TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le` and
  `TauCeti.eqOn_const_ball_of_tendsto_circleMap_of_circleAverage_posLog_le` — the form along a
  countably generated filter `l`, for instance along a sequence: let `f` be holomorphic on the disc,
  let `s > 0`, and suppose that, frequently along `l`, the radius `ρ i` lies in `[s, R)` and the
  average of `log⁺ ‖f‖` on the circle of radius `ρ i` is at most `C`. If the values of `f` on these
  circles tend to `0` (respectively `a`) along `l` at every angle of a set of positive measure, then
  `f` vanishes (respectively is the constant `a`) on the disc.
* `TauCeti.eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le` — a function
  holomorphic on the disc whose circle averages of `log⁺ ‖f‖` are bounded on circles with radii
  accumulating at `R`, and whose radial limit is `a` on a set of angles of positive measure, is the
  constant `a`.
* `TauCeti.eqOn_zero_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le` — the case
  `a = 0`: such a function with radial limit `0` on a set of angles of positive measure vanishes on
  the disc.
* `TauCeti.eqOn_const_ball_of_tendsto_circleMap` — a bounded holomorphic function with radial limit
  `a` on a set of angles of positive measure is the constant `a`.

## Implementation notes

Suppose `f` does not vanish identically. Composing with a norm-one functional that is nonzero at a
nonzero value of `f` reduces to complex-valued `f`, since it does not increase the averages of
`log⁺ ‖f‖`. Jensen's formula bounds the circle averages of `log ‖f‖`
from below on circles near the boundary (`AnalyticOnNhd.exists_forall_le_circleAverage_log_norm`
in `TauCeti.Analysis.Complex.JensenFormula`), and `log⁺ ‖f‖⁻¹ = log⁺ ‖f‖ - log ‖f‖`, so the
averages of `log⁺ ‖f‖⁻¹` stay bounded along a sequence of the given radii. At the angles with limit
`0`, apart from the countably many at which `f` has a zero on one of those circles, `log⁺ ‖f‖⁻¹`
tends to `∞`. By Fatou's lemma
(`Filter.Frequently.volume_setOf_tendsto_circleMap_nhdsNE_zero`) these angles form a null set.

## References

* F. Riesz and M. Riesz, *Über die Randwerte einer analytischen Funktion*, Quatrième Congrès des
  Mathématiciens Scandinaves, Stockholm (1916), 27–44.
* P. L. Duren, *Theory of Hᵖ Spaces*, Chapter 2.
-/

public section

open Filter Metric MeasureTheory Set Topology
open Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {c : ℂ} {R : ℝ}

namespace TauCeti

/-- **F. and M. Riesz uniqueness theorem, along a filter.** Let `f` be holomorphic on the disc
`ball c R`, let `l` be a countably generated filter, and let `s > 0`. Suppose that, frequently along
`l`, the radius `ρ i` lies in `[s, R)` and the average of `log⁺ ‖f‖` on the circle about `c` of
radius `ρ i` is at most `C`. If `f (circleMap c (ρ i) θ)` tends to `0` along `l` for every angle `θ`
of a set `E` of positive measure, then `f` vanishes on the disc.

The radii need not converge. This form applies to boundary values that are only reached along a
sequence of circles almost everywhere, as for limits in `L²` of the circle restrictions. -/
theorem eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ρ : ι → ℝ} {s C : ℝ} {E : Set ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hs : 0 < s)
    (hC : ∃ᶠ i in l, ρ i ∈ Ico s R ∧ circleAverage (fun z ↦ log⁺ ‖f z‖) c (ρ i) ≤ C)
    (hE : volume E ≠ 0) (hlim : ∀ θ ∈ E, Tendsto (fun i ↦ f (circleMap c (ρ i) θ)) l (𝓝 0)) :
    EqOn f 0 (ball c R) := by
  by_contra hne
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ ball c R, f w ≠ 0 := by
    simpa [EqOn] using hne
  -- A norm-one functional `φ` with `φ (f w) ≠ 0` reduces the claim to the function `φ ∘ f`.
  obtain ⟨φ, hφ, hφw⟩ := exists_dual_vector ℂ (f w) (norm_ne_zero_iff.2 hfw)
  have hgw : φ (f w) ≠ 0 := by simpa [hφw] using hfw
  have hg : DifferentiableOn ℂ (fun z ↦ φ (f z)) (ball c R) :=
    φ.differentiable.comp_differentiableOn hf
  have han : AnalyticOnNhd ℂ (fun z ↦ φ (f z)) (ball c R) := hg.analyticOnNhd isOpen_ball
  -- By Jensen's inequality the averages of `log ‖φ ∘ f‖` are at least `L` on the circles.
  obtain ⟨L, hL⟩ := han.exists_forall_le_circleAverage_log_norm hs
  obtain ⟨n, hn, hnC⟩ := exists_seq_forall_of_frequently hC
  have hmem (k : ℕ) : ρ (n k) ∈ Ioo 0 R := ⟨hs.trans_le (hnC k).1.1, (hnC k).1.2⟩
  -- Up to the zeros of `φ ∘ f` on the circles, the angles with limit `0` are angles along which
  -- `φ ∘ f` tends to `0` through nonzero values; Fatou's lemma makes these null, as the averages of
  -- `log⁺ ‖φ ∘ f‖⁻¹ = log⁺ ‖φ ∘ f‖ - log ‖φ ∘ f‖` on the circles are at most `C - L`.
  have hfatou (k : ℕ) : CircleIntegrable (fun z ↦ log⁺ ‖φ (f z)‖⁻¹) c (ρ (n k)) ∧
      circleAverage (fun z ↦ log⁺ ‖φ (f z)‖⁻¹) c (ρ (n k)) ≤ C - L := by
    have hsub := sphere_abs_subset_ball (x := c) (hmem k)
    have hmero := (han.mono hsub).meromorphicOn
    have hle : circleAverage (fun z ↦ log⁺ ‖φ (f z)‖) c (ρ (n k)) ≤
        circleAverage (fun z ↦ log⁺ ‖f z‖) c (ρ (n k)) :=
      circleAverage_mono hmero.circleIntegrable_posLog_norm
        (hf.continuousOn.mono hsub).circleIntegrable_posLog_norm fun z _ ↦
          posLog_le_posLog (by linarith [norm_nonneg (φ (f z))])
            (by simpa using φ.le_of_opNorm_le hφ.le (f z))
    refine ⟨hmero.circleIntegrable_posLog_inv_norm, ?_⟩
    rw [hmero.circleAverage_posLog_inv_norm]
    linarith [(hnC k).2, hL _ (hnC k).1]
  refine hE <| measure_mono_null (fun θ hθ ↦ ?_) <|
    measure_union_null (measure_iUnion_null fun k ↦
      han.volume_setOf_circleMap_eq_zero hw hgw (hmem k).1 (hmem k).2)
    (Frequently.of_forall (f := atTop) hfatou).volume_setOf_tendsto_circleMap_nhdsNE_zero
  refine or_iff_not_imp_left.2 fun hθN ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [Function.comp_def] using (φ.continuous.tendsto 0).comp ((hlim θ hθ).comp hn))
    (.of_forall fun k h ↦ hθN (mem_iUnion.2 ⟨k, h⟩))

/-- **F. and M. Riesz uniqueness theorem, along a filter, for an arbitrary limit.** Let `f` be
holomorphic on the disc `ball c R`, let `l` be a countably generated filter, and let `s > 0`.
Suppose that, frequently along `l`, the radius `ρ i` lies in `[s, R)` and the average of `log⁺ ‖f‖`
on the circle about `c` of radius `ρ i` is at most `C`. If `f (circleMap c (ρ i) θ)` tends to `a`
along `l` for every angle `θ` of a set `E` of positive measure, then `f` is the constant `a` on the
disc. -/
theorem eqOn_const_ball_of_tendsto_circleMap_of_circleAverage_posLog_le {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ρ : ι → ℝ} {a : F} {s C : ℝ} {E : Set ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hs : 0 < s)
    (hC : ∃ᶠ i in l, ρ i ∈ Ico s R ∧ circleAverage (fun z ↦ log⁺ ‖f z‖) c (ρ i) ≤ C)
    (hE : volume E ≠ 0) (hlim : ∀ θ ∈ E, Tendsto (fun i ↦ f (circleMap c (ρ i) θ)) l (𝓝 a)) :
    EqOn f (fun _ ↦ a) (ball c R) := by
  -- `log⁺ ‖f - a‖ ≤ log⁺ ‖f‖ + (log⁺ ‖a‖ + log 2)`, so `f - a` has bounded averages too.
  have hC' : ∃ᶠ i in l, ρ i ∈ Ico s R ∧
      circleAverage (fun z ↦ log⁺ ‖f z - a‖) c (ρ i) ≤ C + (log⁺ ‖a‖ + Real.log 2) :=
    hC.mono fun i ⟨hi, hiC⟩ ↦ ⟨hi, ((hf.continuousOn.mono
      (sphere_abs_subset_ball ⟨hs.trans_le hi.1, hi.2⟩)).circleIntegrable_posLog_norm
        |>.circleAverage_posLog_norm_sub_const_le a).trans (by linarith [hiC])⟩
  intro z hz
  exact sub_eq_zero.1 <| eqOn_zero_ball_of_tendsto_circleMap_of_circleAverage_posLog_le
    (hf.sub_const a) hs hC' hE (fun θ hθ ↦ by simpa using (hlim θ hθ).sub_const a) hz

/-- **F. and M. Riesz uniqueness theorem, for an arbitrary limit.** Let `f` be holomorphic on the
disc `ball c R`, with circle averages of `log⁺ ‖f‖` at most `C` on circles about `c` whose radii
accumulate at `R` from below. If the radial limit of `f` is `a` at every angle of a set `E` of
positive measure, then `f` is the constant `a` on the disc. The radial limit at the angle `θ` is
taken along `r ↦ circleMap c r θ` as `r` increases to `R`. -/
theorem eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le
    {a : F} {C : ℝ} {E : Set ℝ} (hf : DifferentiableOn ℂ f (ball c R))
    (hC : ∃ᶠ r in 𝓝[<] R, circleAverage (fun z ↦ log⁺ ‖f z‖) c r ≤ C)
    (hE : volume E ≠ 0)
    (hlim : ∀ θ ∈ E, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R) (𝓝 a)) :
    EqOn f (fun _ ↦ a) (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  exact eqOn_const_ball_of_tendsto_circleMap_of_circleAverage_posLog_le hf (half_pos hR)
    ((hC.and_eventually (Ico_mem_nhdsLT (half_lt_self hR))).mono fun _ h ↦ h.symm) hE hlim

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
    EqOn f 0 (ball c R) :=
  eqOn_const_ball_of_tendsto_circleMap_of_frequently_circleAverage_posLog_le hf hC hE hlim

/-- **F. and M. Riesz uniqueness theorem, bounded form.** A bounded holomorphic function on the
disc `ball c R` whose radial limit is `a` at every angle of a set of positive measure is the
constant `a`. The radial limit at the angle `θ` is taken along `r ↦ circleMap c r θ` as `r`
increases to `R`. -/
theorem eqOn_const_ball_of_tendsto_circleMap {a : F} {M : ℝ} {E : Set ℝ}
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
    (hf.continuousOn.mono (sphere_abs_subset_ball hr)).circleIntegrable_posLog_norm
    fun z hz ↦ posLog_le_posLog (by linarith [norm_nonneg (f z)])
      (hM z (sphere_abs_subset_ball hr hz))

end TauCeti
