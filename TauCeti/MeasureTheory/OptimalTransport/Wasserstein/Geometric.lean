/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Clipping
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Wasserstein approximation of a geometric law by clipping

The law of the number of failures before a first success, viewed on the real line, can be
approximated by clipping at a natural threshold. Its W₁ error decays geometrically. For a
nondegenerate success parameter, every law with bounded support remains at infinite W∞ distance.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti

/-- The exact W₁ error when the geometric count is clipped at `N` is the geometric tail
factor times the mean count. The formula includes both degenerate parameter values. -/
theorem wassersteinEDist_one_geometricMeasure_map_min (p : unitInterval) (N : ℕ) :
    wassersteinEDist 1 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))
      ((geometricMeasure p).map fun n : ℕ ↦ min (n : ℝ) (N : ℝ)) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ N * ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
  have hm : Measurable (fun x : ℝ ↦ min x (N : ℝ)) := by fun_prop
  have hmap : ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)).map (fun x ↦ min x (N : ℝ)) =
      (geometricMeasure p).map (fun n : ℕ ↦ min (n : ℝ) (N : ℝ)) :=
    Measure.map_map hm (measurable_of_countable _)
  have hf : Continuous (fun x : ℝ ↦ ENNReal.ofReal (x - N)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)
  rw [← hmap, wassersteinEDist_map_min, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rw [lintegral_map hf.measurable (measurable_of_countable _)]
  rw [← lintegral_sub_geometricMeasure]
  apply lintegral_congr
  intro n
  by_cases hn : N ≤ n
  · rw [← Nat.cast_sub hn, ENNReal.ofReal_natCast]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn), ENNReal.ofReal_of_nonpos
      (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hn)))]

/-- The finite clipped approximations to a real geometric count converge in W₁. -/
theorem tendsto_wassersteinEDist_one_geometricMeasure_map_min (p : unitInterval) :
    Tendsto (fun N : ℕ ↦ wassersteinEDist 1 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ))
      ((geometricMeasure p).map fun n : ℕ ↦ min (n : ℝ) (N : ℝ))) atTop (𝓝 0) := by
  simp only [wassersteinEDist_one_geometricMeasure_map_min]
  by_cases hp : p = 0
  · subst p
    simp
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hq' : 1 - (p : ℝ) < 1 := sub_lt_self _ (unitInterval.coe_pos.mpr
    (unitInterval.pos_iff_ne_zero.mpr hp))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const ((1 - (p : ℝ)) / p)
  simpa only [zero_mul, ENNReal.ofReal_zero, ENNReal.ofReal_mul (pow_nonneg hq _),
    ENNReal.ofReal_pow hq] using ENNReal.tendsto_ofReal h

/-- A nondegenerate geometric count on the real line has infinite W∞ distance from any
measure carried by a lower half-line, in particular from any finitely supported law. -/
theorem wassersteinEDist_top_geometricMeasure_eq_top {p : unitInterval} (hp : p ≠ 0)
    (hp' : p ≠ 1) {ν : Measure ℝ} {c : ℝ} (hν : ∀ᵐ y ∂ν, y ≤ c) :
    wassersteinEDist ∞ ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) ν = ∞ := by
  apply wassersteinEDist_top_eq_top_of_forall_Ioi_ne_zero _ hν
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  refine fun h ↦ (ENNReal.ofReal_pos.mpr (geometricMeasure_pos hp hp' n)).ne' ?_
  rw [← geometricMeasure_singleton hp n]
  exact measure_mono_null (singleton_subset_iff.mpr hn) h

end TauCeti
