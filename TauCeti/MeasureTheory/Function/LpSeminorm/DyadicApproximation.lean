/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Measure.DyadicLevel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Normed.Group.Indicator

/-!
# `Lᵖ` approximation of finite-valued functions on refined dyadic levels

On a *divisible* measure space, where every measurable set `A` contains measurable sets of every
measure between `0` and `μ A`, a dyadic level (`TauCeti.DyadicLevel`) can be refined to a finer
dyadic level that carries a finite-valued approximation, in `Lᵖ` for `p < ∞`, of any given
finite-valued strongly measurable function
(`TauCeti.DyadicLevel.exists_refinement_eLpNorm_sub_lt`). The approximant shrinks each level set
of the function to a union of cells of the refined level, using
`TauCeti.DyadicLevel.exists_refinement_measure_biUnion_diff_lt`.

This is the basic step in approximating finite martingales on an atomless space by martingales on
dyadic filtrations, and hence by Paley–Walsh martingales.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.6.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {a b : MeasurableSpace Ω}

/-- **Simple approximation on a refined dyadic level.** Suppose that every set of a sub-σ-algebra
`b` contains sets of `b` of every smaller measure. Then a dyadic level `a ≤ b` of `μ` refines to
a dyadic level `H ≤ b` carrying, for a given finite-valued `b`-strongly measurable `f`, a
finite-valued `H`-strongly measurable `g` with `‖f - g‖_p < ε`, for any finite exponent `p`. -/
theorem DyadicLevel.exists_refinement_eLpNorm_sub_lt {E : Type*} [NormedAddCommGroup E]
    (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    (hab : a ≤ b) (hdy : DyadicLevel μ a) {f : Ω → E} (hf : StronglyMeasurable[b] f)
    (hfr : (range f).Finite) {p : ℝ≥0∞} (hp : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ H : MeasurableSpace Ω, a ≤ H ∧ H ≤ b ∧ DyadicLevel μ H ∧ ∃ g : Ω → E,
      StronglyMeasurable[H] g ∧ (range g).Finite ∧ eLpNorm (f - g) p μ < ε := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨a, le_rfl, hab, hdy, 0, stronglyMeasurable_zero,
      (finite_singleton 0).subset (range_const_subset), by
        rw [eLpNorm_exponent_zero (by simpa using (hf.mono hb).aestronglyMeasurable)]; exact hε⟩
  set V := hfr.toFinset
  have hV : ∀ ω, f ω ∈ V := fun ω => hfr.mem_toFinset.2 (mem_range_self ω)
  set C : ℝ := ∑ v ∈ V, ‖v‖
  -- Choose `η` so small that a set of measure `< η` costs less than `ε` at height `C`.
  have hpos : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hp)
  have hT : Tendsto (fun x : ℝ≥0∞ => ‖C‖ₑ * x ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hpos] at h0
    have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) h0 (Or.inr eNorm_ne_top)
    rwa [mul_zero] at h
  obtain ⟨η, hη0, hη⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 (hT.eventually (gt_mem_nhds hε))
  have hL : ∀ v ∈ V, MeasurableSet[b] (f ⁻¹' {v}) := fun v _ =>
    hf.measurableSet_eq_fun stronglyMeasurable_const
  obtain ⟨H, haH, hHb, hH, G, hG, hGμ⟩ :=
    hdy.exists_refinement_measure_biUnion_diff_lt hb hdiv hab V hL hη0.ne'
  set U := ⋃ v ∈ V, f ⁻¹' {v} \ G v
  have hU : MeasurableSet[m] U := MeasurableSet.biUnion V.countable_toSet fun v hv =>
    hb _ ((hL v hv).diff (hHb _ (hG v hv).1))
  have hg : StronglyMeasurable[H] fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω :=
    Finset.stronglyMeasurable_fun_sum V fun v hv => stronglyMeasurable_const.indicator (hG v hv).1
  refine ⟨H, haH, hHb, hH, fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω, hg,
    ((V.powerset.image fun T => ∑ v ∈ T, v).finite_toSet).subset ?_, ?_⟩
  · -- The value at `ω` is the sum of the `v` with `ω ∈ G v`.
    rintro _ ⟨ω, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨V.filter (ω ∈ G ·), Finset.mem_powerset.2
      (Finset.filter_subset _ _), ?_⟩)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [indicator_apply]
  · -- Off `U` the approximant equals `f`; on `U` the error is at most `C`.
    calc eLpNorm (f - fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω) p μ
          ≤ eLpNorm (U.indicator fun _ => C) p μ := eLpNorm_mono_real
            ((hf.mono hb).aestronglyMeasurable.sub (hg.mono (hHb.trans hb)).aestronglyMeasurable)
            (norm_sub_sum_indicator_le hV fun v hv => (hG v hv).2)
      _ = ‖C‖ₑ * μ U ^ (1 / p.toReal) :=
          eLpNorm_indicator_const hU.nullMeasurableSet hp0 hp
      _ < ε := hη hGμ

end TauCeti
