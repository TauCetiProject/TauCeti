/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.RieszCapacity.Compact
import TauCeti.MeasureTheory.Measure.SecondMoment
import TauCeti.Probability.BrownianMotion.Level.Dimension
import TauCeti.Probability.BrownianMotion.SmallBall
import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Probability.BrownianMotion.Vector.Regularity
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Independence.ZeroOneLaw
import TauCeti.Topology.Instances.NNReal

/-!
# The zero set of Brownian motion has Hausdorff dimension one half

Almost surely, the zero set of a real Brownian motion `B` has Hausdorff dimension `1 / 2`, and so
has its part in `[0, T]`, simultaneously for all `T > 0`. The upper bound holds for every level set
(`ProbabilityTheory.IsBrownianReal.ae_dimH_levelSet_le`); this file proves the lower bound.

The path maps its zero set to a point. So on the line McKean's dimension doubling theorem
(`TauCeti.Probability.IsBrownian.ae_dimH_image_eq_two_mul`: if `A` is closed and `2 dimH A ≤ 1`,
then almost surely `dimH B(A) = 2 dimH A`) has no version with one null set for all `A`: almost
surely it fails for the zero set.

*Lower bound.* Let `0 ≤ α < 1 / 2`. Fix a probability measure `μ` on the times `[1, 2]` with finite
`(α + 1 / 2)`-energy. For `0 < ε ≤ 1` let `K ε` be the set of times in `[1, 2]` at which `|B| ≤ ε`.
The mean of `μ (K ε)` is at least a constant times `ε`. Since `B` is within `ε` of zero at both
times `s` and `t` with probability at most a constant times `ε ^ 2 |s - t| ^ (-1 / 2)`, the
restriction of `μ` to `K ε` has mean `α`-energy at most a constant times `ε ^ 2`. By the
second-moment method, with probability at least some `c > 0`, not depending on `ε`, the set `K ε`
has `α`-capacity at least `c`. Capacity is continuous along decreasing sequences of compact sets
(`TauCeti.capacity_iInter_of_antitone`), so with probability at least `c` the zeros in `[1, 2]` have
positive `α`-capacity, hence dimension at least `α`. By scaling this holds in every window
`[a, 2a]` with the same `c`, and by the zero-one law at time `0` it almost surely happens in
arbitrarily early windows.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_forall_dimH_levelSet_zero_inter_Iic_eq`: almost surely, for
  every `T > 0`, the zeros up to time `T` have Hausdorff dimension `1 / 2`.
* `ProbabilityTheory.IsBrownianReal.ae_dimH_levelSet_zero_eq`: almost surely, the zero set has
  Hausdorff dimension `1 / 2`.
* `ProbabilityTheory.IsBrownianReal.ae_exists_isClosed_dimH_image_ne_two_mul`: almost surely,
  dimension doubling fails for some closed set of times of dimension at most `1 / 2`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 6.10.6 (p. 187) for the dimension of the zero set, which is deduced there from the record
  times by Lévy's identity in law, and Theorem 7.1.2 (p. 199) for McKean's theorem.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {μ : Measure ℝ≥0}

/-- The times in `[1, 2]` at which the path `x` has absolute value at most `ε`. -/
private def nearZeros (x : ℝ≥0 → ℝ) (ε : ℝ) : Set ℝ≥0 := {t | t ∈ Icc 1 2 ∧ |x t| ≤ ε}

private lemma isCompact_nearZeros {x : ℝ≥0 → ℝ} (hx : Continuous x) (ε : ℝ) :
    IsCompact (nearZeros x ε) :=
  isCompact_Icc.inter_right (isClosed_le hx.abs continuous_const)

private lemma measurableSet_nearZeros {_ : MeasurableSpace Ω} (hXc : ∀ ω, Continuous (X · ω))
    (hXm : ∀ t ≤ 2, Measurable (X t)) (ε : ℝ) :
    MeasurableSet {p : Ω × ℝ≥0 | p.2 ∈ nearZeros (X · p.1) ε} := by
  -- on the times considered, `X` agrees with its value at `min t 2`
  have h : Measurable (Function.uncurry fun t ↦ X (min t 2)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hXc ω).comp (continuous_id.min continuous_const)) fun t ↦ hXm _ (min_le_right t 2)
  have heq : {p : Ω × ℝ≥0 | p.2 ∈ nearZeros (X · p.1) ε} =
      {p | p.2 ∈ Icc 1 2} ∩ {p | |X (min p.2 2) p.1| ≤ ε} := by
    ext p
    refine and_congr_right fun hp ↦ ?_
    simp [min_eq_left hp.2]
  rw [heq]
  exact (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (continuous_abs.measurable.comp (h.comp measurable_swap)) measurable_const)

private lemma measurable_measure_nearZeros [SFinite μ] {_ : MeasurableSpace Ω}
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t ≤ 2, Measurable (X t)) (ε : ℝ) :
    Measurable fun ω ↦ μ (nearZeros (X · ω) ε) :=
  measurable_measure_prodMk_left (measurableSet_nearZeros hXc hXm ε)

private lemma measurable_uncurry_indicator_nearZeros {_ : MeasurableSpace Ω}
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t ≤ 2, Measurable (X t)) (α ε : ℝ) :
    Measurable fun q : Ω × ℝ≥0 × ℝ≥0 ↦ (nearZeros (X · q.1) ε ×ˢ nearZeros (X · q.1) ε).indicator
      (fun p ↦ edist p.1 p.2 ^ (-α)) q.2 := by
  have h := measurableSet_nearZeros hXc hXm ε
  have hS : MeasurableSet {q : Ω × ℝ≥0 × ℝ≥0 |
      q.2.1 ∈ nearZeros (X · q.1) ε ∧ q.2.2 ∈ nearZeros (X · q.1) ε} :=
    ((measurable_fst.prodMk measurable_snd.fst) h).inter
      ((measurable_fst.prodMk measurable_snd.snd) h)
  exact ((measurable_snd.fst.edist measurable_snd.snd).pow_const (-α)).indicator hS

private lemma measurable_energy_nearZeros [SFinite μ] {_ : MeasurableSpace Ω}
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t ≤ 2, Measurable (X t)) (ε : ℝ) :
    Measurable fun ω ↦ energy α (μ.restrict (nearZeros (X · ω) ε)) := by
  simp_rw [energy_restrict_eq_lintegral_indicator
    (isCompact_nearZeros (hXc _) ε).measurableSet.nullMeasurableSet]
  exact (measurable_uncurry_indicator_nearZeros hXc hXm α ε).lintegral_prod_right'

/-- The measure `μ` charges the times in `[1, 2]` at which the path `x` has absolute value at most
`ε`, and its normalized restriction to these times has `α`-energy at most `c⁻¹`. -/
private def LowEnergyNearZeros (μ : Measure ℝ≥0) (α : ℝ) (c : ℝ≥0∞) (x : ℝ≥0 → ℝ) (ε : ℝ) : Prop :=
  μ (nearZeros x ε) ≠ 0 ∧ c * energy α (μ.restrict (nearZeros x ε)) ≤ μ (nearZeros x ε) ^ 2

private lemma measurableSet_lowEnergyNearZeros [SFinite μ] {_ : MeasurableSpace Ω}
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t ≤ 2, Measurable (X t)) (c : ℝ≥0∞) (ε : ℝ) :
    MeasurableSet {ω | LowEnergyNearZeros μ α c (X · ω) ε} :=
  have h := measurable_measure_nearZeros hXc hXm ε
  (h (measurableSet_singleton 0)).compl.inter
    (measurableSet_le ((measurable_energy_nearZeros hXc hXm ε).const_mul c) (h.pow_const 2))

/-- The event that `LowEnergyNearZeros μ α c (X · ω) ε` holds for infinitely many `ε = (n + 1)⁻¹`.
-/
private def lowEnergyEvent (μ : Measure ℝ≥0) (α : ℝ) (c : ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∃ᶠ n : ℕ in atTop, LowEnergyNearZeros μ α c (X · ω) (n + 1 : ℝ)⁻¹}

private lemma measurableSet_lowEnergyEvent [SFinite μ] {_ : MeasurableSpace Ω}
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t ≤ 2, Measurable (X t)) (c : ℝ≥0∞) :
    MeasurableSet (lowEnergyEvent μ α c X) := by
  have h := MeasurableSet.measurableSet_limsup fun n : ℕ ↦
    measurableSet_lowEnergyNearZeros (μ := μ) (α := α) hXc hXm c (n + 1 : ℝ)⁻¹
  convert h using 1
  ext ω
  rw [mem_limsup_iff_frequently_mem]
  rfl

/-- On the event `lowEnergyEvent μ α c X`, the zeros of `X` in `[1, 2]` have `α`-capacity at least
`c`. -/
private lemma le_capacity_of_mem_lowEnergyEvent [IsFiniteMeasure μ] {c : ℝ≥0∞} {ω : Ω}
    (hXc : Continuous (X · ω)) (hω : ω ∈ lowEnergyEvent μ α c X) :
    c ≤ capacity α {t | t ∈ Icc 1 2 ∧ X t ω = 0} := by
  have hanti : Antitone fun n : ℕ ↦ nearZeros (X · ω) (n + 1 : ℝ)⁻¹ := fun m n hmn t ht ↦
    ⟨ht.1, ht.2.trans (by gcongr)⟩
  have hzero : {t | t ∈ Icc 1 2 ∧ X t ω = 0} = ⋂ n : ℕ, nearZeros (X · ω) (n + 1 : ℝ)⁻¹ := by
    ext t
    simp only [nearZeros, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h n ↦ ⟨h.1, by rw [h.2, abs_zero]; positivity⟩, fun h ↦ ⟨(h 0).1, ?_⟩⟩
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at hlim
    exact abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n ↦ (h n).2)
  rw [hzero, capacity_iInter_of_antitone hanti (fun n ↦ isCompact_nearZeros hXc _)]
  refine le_iInf fun m ↦ ?_
  obtain ⟨n, hmn, h0, hn⟩ := frequently_atTop.1 hω m
  exact (le_capacity_of_mul_energy_restrict_le
    (isCompact_nearZeros hXc _).measurableSet.nullMeasurableSet h0 (measure_ne_top _ _) hn).trans
      (capacity_mono (hanti hmn))

section Moments

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean `α`-energy of the restriction of `μ` to the times in `[1, 2]` at which a real Brownian
motion is within `ε` of zero is at most `2 * ε ^ 2` times the `(α + 1 / 2)`-energy of `μ`. -/
private lemma lintegral_energy_nearZeros_le [SFinite μ] (hX : IsPreBrownianReal X P)
    (hXc : ∀ ω, Continuous (X · ω)) (hXm : ∀ t, Measurable (X t)) (hα : 0 ≤ α) (ε : ℝ) :
    ∫⁻ ω, energy α (μ.restrict (nearZeros (X · ω) ε)) ∂P ≤
      2 * ENNReal.ofReal ε ^ 2 * energy (α + 1 / 2) μ := by
  have := (hX.hasLaw_eval 0).isProbabilityMeasure
  have hk : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ edist p.1 p.2 ^ (-(α + 1 / 2)) :=
    measurable_edist.pow_const _
  have hS := measurableSet_nearZeros hXc (fun t _ ↦ hXm t) ε
  have hK (t : ℝ≥0) : MeasurableSet {ω | t ∈ nearZeros (X · ω) ε} :=
    (measurable_id.prodMk measurable_const) hS
  simp_rw [energy_restrict_eq_lintegral_indicator
    (isCompact_nearZeros (hXc _) ε).measurableSet.nullMeasurableSet]
  rw [lintegral_lintegral_swap
    (measurable_uncurry_indicator_nearZeros hXc (fun t _ ↦ hXm t) α ε).aemeasurable, energy_def,
    ← lintegral_prod _ hk.aemeasurable, ← lintegral_const_mul _ hk]
  refine lintegral_mono fun p ↦ ?_
  have hind (ω : Ω) : (nearZeros (X · ω) ε ×ˢ nearZeros (X · ω) ε).indicator
      (fun p ↦ edist p.1 p.2 ^ (-α)) p =
      ({ω | p.1 ∈ nearZeros (X · ω) ε} ∩ {ω | p.2 ∈ nearZeros (X · ω) ε}).indicator
        (fun _ ↦ edist p.1 p.2 ^ (-α)) ω :=
    indicator_eq_indicator (by simp) rfl
  simp_rw [hind]
  rw [lintegral_indicator_const ((hK p.1).inter (hK p.2))]
  by_cases hp : p.1 ∈ Icc 1 2 ∧ p.2 ∈ Icc 1 2
  swap
  · have hempty : {ω | p.1 ∈ nearZeros (X · ω) ε} ∩ {ω | p.2 ∈ nearZeros (X · ω) ε} = ∅ :=
      eq_empty_of_forall_notMem fun ω h ↦ hp ⟨h.1.1, h.2.1⟩
    simp [hempty]
  calc _ ≤ edist p.1 p.2 ^ (-α) *
        (2 * ENNReal.ofReal ε ^ 2 * edist p.1 p.2 ^ (-(1 / 2) : ℝ)) := by
        gcongr
        refine le_trans (measure_mono ?_)
          ((hX.measure_abs_sub_le_and_abs_sub_le_le one_ne_zero hp.1.1 hp.2.1 0 0 ε).trans_eq
            (by simp))
        exact fun ω h ↦ by simpa using ⟨h.1.2, h.2.2⟩
    _ = 2 * ENNReal.ofReal ε ^ 2 * (edist p.1 p.2 ^ (-α) * edist p.1 p.2 ^ (-(1 / 2) : ℝ)) := by
        ring
    _ ≤ _ := by
        gcongr
        rcases eq_or_ne (edist p.1 p.2) 0 with h0 | h0
        · rw [h0, ENNReal.zero_rpow_of_neg (y := -(α + 1 / 2)) (by linarith)]
          exact le_top
        · rw [← ENNReal.rpow_add _ _ h0 (edist_ne_top _ _), neg_add]

/-- Two times in `[1, 2]` are at distance at most `1`. -/
private lemma edist_le_one_of_mem_Icc {s t : ℝ≥0} (hs : s ∈ Icc 1 2) (ht : t ∈ Icc 1 2) :
    edist s t ≤ 1 := by
  have h := NNReal.dist_le_of_mem_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht)
  rw [edist_dist, ENNReal.ofReal_le_one]
  exact h.trans_eq (by rw [NNReal.dist_eq]; norm_num)

/-- If `μ` is a probability measure on `[1, 2]` of finite `(α + 1 / 2)`-energy, then
`lowEnergyEvent μ α c X` has probability at least `c` for some `c ≠ 0` that does not depend on the
real Brownian motion `X`. -/
private lemma exists_le_measure_lowEnergyEvent (P : Measure Ω) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc 1 2) (hα : 0 ≤ α) (hE : energy (α + 1 / 2) μ < ∞) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ X : ℝ≥0 → Ω → ℝ, IsPreBrownianReal X P → (∀ ω, Continuous (X · ω)) →
      (∀ t, Measurable (X t)) → c ≤ P (lowEnergyEvent μ α c X) := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (√(2 / (π * 2)) * rexp (-1 / 2))
  have hκ : κ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set I : ℝ≥0∞ := 2 * energy (α + 1 / 2) μ + 1
  have hI : I ≠ ∞ := by finiteness
  have hI0 : I ≠ 0 := by simp [I]
  refine ⟨κ ^ 2 / (4 * I), by simp [ENNReal.div_eq_zero_iff, hκ, ENNReal.mul_eq_top, hI],
    fun X hX hXc hXm ↦ ?_⟩
  set c := κ ^ 2 / (4 * I)
  have := (hX.hasLaw_eval 0).isProbabilityMeasure
  have hcI : c * (4 * I) = κ ^ 2 :=
    ENNReal.div_mul_cancel (by simp [hI0]) (ENNReal.mul_ne_top (by simp) hI)
  have hle (n : ℕ) : c ≤ P {ω | LowEnergyNearZeros μ α c (X · ω) (n + 1 : ℝ)⁻¹} := by
    set ε : ℝ := (n + 1 : ℝ)⁻¹
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have hS := measurableSet_nearZeros hXc (fun t _ ↦ hXm t) ε
    have hJ : ∫⁻ ω, energy α (μ.restrict (nearZeros (X · ω) ε)) ∂P ≤ ENNReal.ofReal ε ^ 2 * I :=
      calc _ ≤ 2 * ENNReal.ofReal ε ^ 2 * energy (α + 1 / 2) μ :=
            lintegral_energy_nearZeros_le hX hXc hXm hα ε
        _ = ENNReal.ofReal ε ^ 2 * (2 * energy (α + 1 / 2) μ) := by ring
        _ ≤ _ := by gcongr; exact le_self_add
    refine P.le_measure_ne_zero_and_mul_le_sq (a := κ * ENNReal.ofReal ε)
      (measurable_measure_nearZeros hXc (fun t _ ↦ hXm t) ε).aemeasurable
      (measurable_energy_nearZeros hXc (fun t _ ↦ hXm t) ε).aemeasurable ?_ (by simp [hε0, hI0])
      (ENNReal.mul_ne_top (by finiteness) hI) (le_trans (lintegral_mono fun ω ↦ ?_) hJ) hJ ?_
    · calc κ * ENNReal.ofReal ε = ∫⁻ _, κ * ENNReal.ofReal ε ∂μ := by simp
        _ ≤ ∫⁻ t, P {ω | t ∈ nearZeros (X · ω) ε} ∂μ := by
            refine lintegral_mono_ae (hμ.mono fun t ht ↦ ?_)
            have ht1 : (1 : ℝ) ≤ t := mod_cast ht.1
            have ht2 : (t : ℝ) ≤ 2 := mod_cast ht.2
            refine le_trans ?_ ((hX.ofReal_mul_le_measure_abs_le
              (hε1.trans (one_le_sqrt.2 ht1))).trans (measure_mono fun ω h ↦ ⟨ht, h⟩))
            rw [← ENNReal.ofReal_mul (by positivity)]
            gcongr
        _ = (P.prod μ) {p | p.2 ∈ nearZeros (X · p.1) ε} := (Measure.prod_apply_symm hS).symm
        _ = _ := Measure.prod_apply hS
    · exact measure_sq_le_energy_restrict
        (isCompact_nearZeros (hXc ω) ε).measurableSet.nullMeasurableSet
        (fun s hs t ht ↦ edist_le_one_of_mem_Icc hs.1 ht.1) hα
    · exact (by rw [mul_pow, ← hcI]; ring : 4 * c * (ENNReal.ofReal ε ^ 2 * I) = _).le
  exact le_measure_setOf_frequently_mem (fun n ↦ (measurableSet_lowEnergyNearZeros hXc
    (fun t _ ↦ hXm t) c _).nullMeasurableSet) (Eventually.frequently (.of_forall hle))

end Moments

end TauCeti.Probability

namespace ProbabilityTheory.IsBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Multiplication by `a ≠ 0` maps the zeros in `[1, 2]` of the rescaled path
`t ↦ (√a)⁻¹ * x (a * t)` to zeros of `x` in `[0, 2 * a]`, and preserves the Hausdorff dimension. -/
private lemma dimH_zeros_rescale_le (x : ℝ≥0 → ℝ) {a T : ℝ≥0} (ha : a ≠ 0) (haT : a * 2 ≤ T) :
    dimH {t | t ∈ Icc 1 2 ∧ (√a)⁻¹ * x (a * t) = 0} ≤ dimH ({t | x t = 0} ∩ Iic T) := by
  have hanti : AntilipschitzWith a⁻¹ (a * ·) := by
    intro s t
    rw [NNReal.edist_mul_left, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha,
      ENNReal.coe_one, one_mul]
  refine (hanti.le_dimH_image _).trans (dimH_mono ?_)
  rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
  have hsqrt : (√(a : ℝ))⁻¹ ≠ 0 := by simpa using ha
  exact ⟨(mul_eq_zero.1 ht0).resolve_left hsqrt, (mul_le_mul_right ht.2 a).trans haT⟩

/-- For `0 ≤ α < 1 / 2`, almost surely the zeros of a real Brownian motion up to any time `T > 0`
have Hausdorff dimension at least `α`. -/
private lemma ae_forall_ofReal_le_dimH_levelSet_zero_inter_Iic (hB : IsBrownianReal B P) {α : ℝ}
    (hα : 0 ≤ α) (hα2 : α < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0 < T → ENNReal.ofReal α ≤ dimH ({t | B t ω = 0} ∩ Iic T) := by
  obtain ⟨W, hWm, hWc, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  -- a probability measure `μ` on `[1, 2]` with finite `(α + 1 / 2)`-energy
  have hcap : capacity (α + 1 / 2) (Icc 1 2 : Set ℝ≥0) ≠ 0 := by
    rw [← NNReal.isometry_coe.capacity_image NNReal.isClosedEmbedding_coe.measurableEmbedding,
      NNReal.image_coe_Icc]
    refine capacity_ne_zero_of_lt_dimH isCompact_Icc ?_
    rw [Real.dimH_of_nonempty_interior (by simp), Module.finrank_self,
      Nat.cast_one, ENNReal.ofReal_lt_one]
    linarith
  obtain ⟨μ, hμ, hμ12, hμE⟩ := capacity_ne_zero_iff.1 hcap
  obtain ⟨c, hc0, hc⟩ := exists_le_measure_lowEnergyEvent P (mem_ae_iff.2 hμ12) hα hμE
  -- the Brownian motions `X n` read `W` on the times `[a n, 2 * a n]`, where `a n → 0`
  let a (n : ℕ) : ℝ≥0 := 1 / (n + 1)
  have ha (n : ℕ) : 0 < a n := by positivity
  let X (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := (√(a n))⁻¹ * W (a n * t) ω
  have hXc (n : ℕ) (ω : Ω) : Continuous (X n · ω) := by
    have := hWc ω
    fun_prop
  have hlim : Tendsto (fun n ↦ a n * 2) atTop (𝓝[>] ⊥) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [a] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).mul_const 2,
      .of_forall fun n ↦ mul_pos (ha n) two_pos⟩
  have hWpre : IsPreBrownian W P := isPreBrownian_real_iff.2 hW.toIsPreBrownianReal
  have hF := hWpre.isFilteredPreBrownian_natural hWm
  have hfreq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∈ lowEnergyEvent μ α c (X n) := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    refine hF.adapted.ae_frequently_mem_of_measurableSet_of_frequently_le_measure hF.indep_sub
      ⟨fun n ↦ 1 / (n + 1), fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
        hWpre.ae_tendsto_eval tendsto_one_div_add_atTop_nhds_zero_nat⟩ hWpre.eval_zero_ae_eq_zero
      hlim (fun n ↦ ?_) (fun n ↦ ?_) hc0 (Eventually.frequently (.of_forall fun n ↦ hc (X n)
        (hW.toIsPreBrownianReal.smul (ha n).ne') (hXc n)
        fun t ↦ (hWm _).measurable.const_mul _))
    · refine @measurableSet_lowEnergyEvent _ _ _ _ _ (_) (hXc n) (fun t ht ↦ ?_) c
      exact (hF.adapted.measurable_le (mul_le_mul_right ht (a n))).const_mul _
    · refine @measurableSet_lowEnergyEvent _ _ _ _ _ (_) (hXc n) (fun t _ ↦ ?_) c
      exact Measurable.const_mul
        ((measurable_pi_apply (a n * t)).comp (comap_measurable fun ω t ↦ W t ω)) _
  filter_upwards [hfreq, hWB] with ω hω hWBω T hT
  obtain ⟨n, hn, hnT⟩ := (hω.and_eventually
    ((hlim.mono_right nhdsWithin_le_nhds).eventually_lt_const hT)).exists
  have hS := le_dimH_of_capacity_ne_zero (s := α)
    (ne_bot_of_le_ne_bot hc0 (le_capacity_of_mem_lowEnergyEvent (hXc n ω) hn))
  simpa only [hWBω _] using hS.trans (dimH_zeros_rescale_le (W · ω) (ha n).ne' hnT.le)

/-- **Dimension of the zero set, locally at time zero.** Almost surely, simultaneously for every
time `T > 0`, the zeros of a real Brownian motion up to time `T` have Hausdorff dimension
`1 / 2`. -/
theorem ae_forall_dimH_levelSet_zero_inter_Iic_eq (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0 < T → dimH ({t | B t ω = 0} ∩ Iic T) = 2⁻¹ := by
  obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hB.ae_dimH_levelSet_le 0, ae_all_iff.2 fun n ↦
    hB.ae_forall_ofReal_le_dimH_levelSet_zero_inter_Iic (hu n).1.le (hu n).2] with ω hle hge T hT
  refine le_antisymm ((dimH_mono inter_subset_left).trans hle) ?_
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (u n)) atTop (𝓝 2⁻¹) := by
    simpa [ENNReal.ofReal_inv_of_pos, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp hulim
  exact le_of_tendsto' hlim fun n ↦ hge n T hT

/-- **Dimension of the zero set.** Almost surely, the zero set of a real Brownian motion has
Hausdorff dimension `1 / 2`. -/
theorem ae_dimH_levelSet_zero_eq (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH {t | B t ω = 0} = 2⁻¹ := by
  filter_upwards [hB.ae_dimH_levelSet_le 0, hB.ae_forall_dimH_levelSet_zero_inter_Iic_eq]
    with ω hle h
  exact hle.antisymm (h 1 one_pos ▸ dimH_mono inter_subset_left)

/-- **McKean's theorem has no version uniform in the time set.** On the line, almost surely some
closed set `A` of times with `2 * dimH A ≤ 1` has an image of Hausdorff dimension different from
`2 * dimH A`. So the null set in `TauCeti.Probability.IsBrownian.ae_dimH_image_eq_two_mul` depends
on `A`. The zero set of the path is such a set: it has dimension `1 / 2` and is mapped to a
point. -/
theorem ae_exists_isClosed_dimH_image_ne_two_mul (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∃ A : Set ℝ≥0, IsClosed A ∧ 2 * dimH A ≤ 1 ∧
      dimH ((B · ω) '' A) ≠ 2 * dimH A := by
  filter_upwards [hB.cont, hB.ae_dimH_levelSet_zero_eq] with ω hc hdim
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨{t | B t ω = 0}, isClosed_eq hc continuous_const, by rw [hdim, h2], ?_⟩
  have himage : ((B · ω) '' {t | B t ω = 0}).Subsingleton :=
    subsingleton_singleton.anti (image_subset_iff.2 fun t ht ↦ ht)
  rw [hdim, h2, himage.dimH_zero]
  exact zero_ne_one

end ProbabilityTheory.IsBrownianReal
