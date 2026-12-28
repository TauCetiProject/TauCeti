/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.RandomWalk.Record
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomWalk.Oscillation

/-!
# The renewal function of the ladder heights is harmonic for the killed walk

Consider a real random walk started at `x ≥ 0` and killed when it leaves the half-line
`B = allowed strict`, which is `[0, ∞)` for closed survival (`strict = false`) and `(0, ∞)` for
strict survival (`strict = true`). Let `U` be the measure `MeasureTheory.Measure.recordMeasure` of
the depths of the descending records of the walk, strict records for closed survival and weak
records for strict survival. The *renewal function* `R` is zero on `(-∞, 0)`, one at zero, and for
`x > 0`

```text
R x = U [0, x]   (closed survival),        R x = U [0, x)   (strict survival).
```

When the increments are centered with finite positive variance, `R` is finite, at least one on
`[0, ∞)`, and harmonic for the killed walk: for all `x ≥ 0` and `n`,

```text
∫ y, R y ∂(killedWalk x n) = R x.
```

Equivalently, `R (position x n) 1_{survival up to n}` is a martingale. It is by this function that
the walk conditioned to stay in `B` is defined, as its Doob transform.

## The argument

Write `S n` for the walk started at zero. For `x ∈ B`, the definition of `U` reads

```text
R x = ∑ n, P(n is a descending record, x + S n ∈ B).
```

Take one step and expand `R` at the new position by this formula, applied to the walk after that
step. The time `n` of the later walk is time `n + 1` of the original one, so the integral of `R`
against one killed step is

```text
∑ n, P(S (n + 1) - S j ∉ B for 1 ≤ j ≤ n, x + S (n + 1) ∈ B).
```

On the part of the event where `S (n + 1) ∉ B`, the time `n + 1` is a record; these parts sum to
the terms of `R x` of positive index. On the part where `S (n + 1) ∈ B`, the condition on
`x + S (n + 1)` is automatic, and reversing the first `n + 1` increments turns the event into the
event that `n + 1` is the first time the walk enters `B`; these parts sum to the probability that
the walk ever enters `B`, which is one. This is also the term of index zero of `R x`. For
`x = 0` and strict survival, the terms of positive index vanish and the sum is `1 = R 0`: this is
the reason for the value at zero, which differs from `U {0}` when weak records can be tied.

The identity in `ℝ≥0∞` uses only that the walk almost surely enters `B` at a positive time, so it is
stated for every such probability law. Centered increments of finite positive variance have this
property since the walk oscillates.

## Main declarations

* `MeasureTheory.Measure.ladderRenewalMass`: the renewal function with values in `ℝ≥0∞`, and
  `MeasureTheory.Measure.ladderRenewal`, its real version.
* `MeasureTheory.Measure.ladderRenewalMass_eq_tsum`: the renewal function as a sum over records.
* `MeasureTheory.Measure.lintegral_killedWalk_ladderRenewalMass`: harmonicity in `ℝ≥0∞`, for a
  walk that almost surely enters the allowed half-line.
* `MeasureTheory.Measure.CenteredFiniteVariance.integrable_ladderRenewal_killedWalk`,
  `MeasureTheory.Measure.CenteredFiniteVariance.integral_ladderRenewal_killedWalk`: integrability
  and harmonicity of the real renewal function.
* `MeasureTheory.Measure.CenteredFiniteVariance.martingale_ladderRenewal`: the martingale.

## References

* P. Boutaud and P. Maillard, *A revisited proof of the Seneta–Heyde norming for branching random
  walks under optimal assumptions*, arXiv:1902.05330v3, Lemma A.2.
* F. Caravenna and L. Chaumont, *An invariance principle for random walk bridges conditioned to
  stay positive*, arXiv:1204.6148v2, Lemma 3.1.
* Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer, 2015,
  Appendix A.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti.Probability TauCeti.Probability.RandomWalk

variable {μ : Measure ℝ} {strict : Bool} {x : ℝ} {n : ℕ}

/-! ### The renewal function with values in `ℝ≥0∞` -/

variable (μ) in
/-- The renewal function of the descending ladder heights, with values in `ℝ≥0∞`. It is zero on
`(-∞, 0)`, one at zero, and at `x > 0` it is the mass that the record measure
`μ.recordMeasure strict` gives to the depths `y` with `x - y ∈ allowed strict`: the mass of `[0, x]`
for the closed test and of `[0, x)` for the strict test. -/
def ladderRenewalMass (strict : Bool) (x : ℝ) : ℝ≥0∞ :=
  if x < 0 then 0 else if x = 0 then 1
  else μ.recordMeasure strict {y | x - y ∈ allowed strict}

theorem ladderRenewalMass_of_neg (hx : x < 0) : μ.ladderRenewalMass strict x = 0 := by
  simp [ladderRenewalMass, hx]

@[simp]
theorem ladderRenewalMass_zero : μ.ladderRenewalMass strict 0 = 1 := by
  simp [ladderRenewalMass]

theorem ladderRenewalMass_of_pos (hx : 0 < x) :
    μ.ladderRenewalMass strict x = μ.recordMeasure strict {y | x - y ∈ allowed strict} := by
  simp [ladderRenewalMass, hx.not_gt, hx.ne']

/-- For the closed test, the renewal function at `x > 0` is the record mass of `[0, x]`. -/
theorem ladderRenewalMass_false_of_pos (hx : 0 < x) :
    μ.ladderRenewalMass false x = μ.recordMeasure false (Iic x.toNNReal) := by
  rw [ladderRenewalMass_of_pos hx]
  congr 1
  ext y
  simp [Real.le_toNNReal_iff_coe_le hx.le]

/-- For the strict test, the renewal function at `x > 0` is the record mass of `[0, x)`. -/
theorem ladderRenewalMass_true_of_pos (hx : 0 < x) :
    μ.ladderRenewalMass true x = μ.recordMeasure true (Iio x.toNNReal) := by
  rw [ladderRenewalMass_of_pos hx]
  congr 1
  ext y
  simp [Real.lt_toNNReal_iff_coe_lt]

private theorem measurableSet_sub_mem_allowed (strict : Bool) (x : ℝ) :
    MeasurableSet {y : ℝ≥0 | x - y ∈ allowed strict} :=
  (measurable_const.sub measurable_coe_nnreal_real) (measurableSet_allowed strict)

private theorem position_nonpos_of_mem_record {w : ℕ → ℝ} (hw : w ∈ record strict n) :
    position 0 n w ≤ 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h := mem_record.1 hw 0 hn
    rw [position_zero, sub_zero] at h
    exact not_lt.1 fun h' ↦ h (Ioi_subset_allowed strict h')

/-- At a positive record time the walk started at zero is outside the allowed half-line. -/
private theorem record_inter_position_zero_eq_empty (hn : 0 < n) :
    record strict n ∩ position 0 n ⁻¹' allowed strict = ∅ := by
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro hw
  simpa using mem_record.1 hw 0 hn

/-- Time zero is a record at which the walk is at its start. -/
private theorem record_zero_inter_position_eq_univ (hx : x ∈ allowed strict) :
    record strict 0 ∩ position x 0 ⁻¹' allowed strict = univ := by
  ext w
  simp [hx]

/-- The record mass in the definition of the renewal function, as a sum over the record times. -/
private theorem recordMeasure_setOf_sub_mem_allowed (strict : Bool) (x : ℝ) :
    μ.recordMeasure strict {y | x - y ∈ allowed strict} =
      ∑' n, infinitePi (fun _ : ℕ ↦ μ) (record strict n ∩ position x n ⁻¹' allowed strict) := by
  rw [recordMeasure_apply strict (measurableSet_sub_mem_allowed strict x)]
  refine tsum_congr fun n ↦ congrArg _ (Set.ext fun w ↦ and_congr_right fun hw ↦ ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq, Real.coe_toNNReal _
    (neg_nonneg.2 (position_nonpos_of_mem_record hw)), sub_neg_eq_add, mem_preimage,
    position_eq_add_position_zero x]

/-- On the allowed half-line, the renewal function at `x` is the sum over `n` of the probabilities
that `n` is a descending record time and that the walk started at `x` is in the allowed half-line at
time `n`. For the strict test this fails at `x = 0`, where the sum is zero. -/
theorem ladderRenewalMass_eq_tsum [IsProbabilityMeasure μ] (hx : x ∈ allowed strict) :
    μ.ladderRenewalMass strict x =
      ∑' n, infinitePi (fun _ : ℕ ↦ μ) (record strict n ∩ position x n ⁻¹' allowed strict) := by
  rcases (mem_Ici.1 (allowed_subset_Ici strict hx)).eq_or_lt with rfl | hpos
  · rw [ladderRenewalMass_zero, tsum_eq_single 0 fun n hn ↦ by
      rw [record_inter_position_zero_eq_empty (Nat.pos_of_ne_zero hn), measure_empty],
      record_zero_inter_position_eq_univ hx, measure_univ]
  · rw [ladderRenewalMass_of_pos hpos, recordMeasure_setOf_sub_mem_allowed]

private theorem monotone_recordMeasure_setOf_sub_mem_allowed (strict : Bool) :
    Monotone fun x : ℝ ↦ μ.recordMeasure strict {y | x - y ∈ allowed strict} :=
  fun _ _ h ↦ measure_mono fun y hy ↦ isUpperSet_allowed strict (sub_le_sub_right h (y : ℝ)) hy

@[fun_prop]
theorem measurable_ladderRenewalMass (strict : Bool) : Measurable (μ.ladderRenewalMass strict) :=
  .ite measurableSet_Iio measurable_const (.ite (measurableSet_singleton 0) measurable_const
    (monotone_recordMeasure_setOf_sub_mem_allowed strict).measurable)

/-- The renewal function is at least one on `[0, ∞)`, since time zero is a record. -/
theorem one_le_ladderRenewalMass [IsProbabilityMeasure μ] (hx : 0 ≤ x) :
    1 ≤ μ.ladderRenewalMass strict x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  have hxB : x ∈ allowed strict := Ioi_subset_allowed strict hpos
  rw [ladderRenewalMass_eq_tsum hxB]
  refine le_trans ?_ (le_tsum _ 0)
  rw [record_zero_inter_position_eq_univ hxB, measure_univ]

theorem monotone_ladderRenewalMass [IsProbabilityMeasure μ] (strict : Bool) :
    Monotone (μ.ladderRenewalMass strict) := by
  intro x x' h
  rcases lt_or_ge x 0 with hx | hx
  · simp [ladderRenewalMass_of_neg hx]
  rcases hx.eq_or_lt with rfl | hpos
  · simpa using one_le_ladderRenewalMass h
  rw [ladderRenewalMass_of_pos hpos, ladderRenewalMass_of_pos (hpos.trans_le h)]
  exact monotone_recordMeasure_setOf_sub_mem_allowed strict h

/-! ### Harmonicity in `ℝ≥0∞` -/

/-- If the walk almost surely enters the allowed half-line at a positive time, the probabilities
that the first entrance is at time `n + 1` sum to one. -/
private theorem tsum_measure_firstEntrance [IsProbabilityMeasure μ]
    (hent : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∃ n, position 0 (n + 1) w ∈ allowed strict) :
    ∑' n, infinitePi (fun _ : ℕ ↦ μ)
      {w | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed strict) ∧
        position 0 (n + 1) w ∈ allowed strict} = 1 := by
  set A : ℕ → Set (ℕ → ℝ) := fun n ↦ {w | position 0 (n + 1) w ∈ allowed strict}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurable_position_right 0 (n + 1) (measurableSet_allowed strict)
  have hdis (n : ℕ) : {w : ℕ → ℝ | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed strict) ∧
      position 0 (n + 1) w ∈ allowed strict} = disjointed A n := by
    ext w
    rw [disjointed_eq_inter_compl]
    simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_Icc]
    refine ⟨fun h ↦ ⟨h.2, fun i hi ↦ h.1 (i + 1) ⟨by omega, by omega⟩⟩,
      fun h ↦ ⟨fun j hj ↦ ?_, h.1⟩⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact h.2 i (by omega)
  simp_rw [hdis]
  rw [← measure_iUnion (disjoint_disjointed A) (.disjointed hA), iUnion_disjointed]
  refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion hA)).1 ?_
  rw [← mem_ae_iff]
  filter_upwards [hent] with w hw
  exact mem_iUnion.2 hw

/-- Reversing the first `n + 1` increments: the event that the displacements to time `n + 1` from
the times `1, …, n` are not allowed, but that from time zero is, has the probability that `n + 1` is
the first entrance time. -/
private theorem measure_lastEntrance (n : ℕ) :
    infinitePi (fun _ : ℕ ↦ μ)
      {w | (∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed strict) ∧
        position 0 (n + 1) w ∈ allowed strict} =
    infinitePi (fun _ : ℕ ↦ μ)
      {w | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed strict) ∧
        position 0 (n + 1) w ∈ allowed strict} := by
  have hmeas : MeasurableSet {w : ℕ → ℝ |
      (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed strict) ∧
        position 0 (n + 1) w ∈ allowed strict} := by
    simp only [ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurable_position_right 0 j (measurableSet_allowed strict).compl).inter
        (measurable_position_right 0 (n + 1) (measurableSet_allowed strict))
  rw [← (TauCeti.measurePreserving_reversePrefix μ (n + 1)).measure_preimage
    hmeas.nullMeasurableSet]
  congr 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage, position_reversePrefix 0 le_rfl, Nat.sub_self,
    position_zero, sub_zero, zero_add]
  refine and_congr_left fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [position_reversePrefix 0 (by have := hj.2; omega), zero_add]
    exact h (n + 1 - j) ⟨by have := hj.2; omega, by have := hj.1; omega⟩
  · have := h (n + 1 - j) ⟨by have := hj.2; omega, by have := hj.1; omega⟩
    rwa [position_reversePrefix 0 (by omega), zero_add,
      Nat.sub_sub_self (by have := hj.2; omega)] at this

/-- Time `n` is a record of the walk after the first step exactly when the displacements of the
original walk to time `n + 1` from the times `1, …, n` are not allowed. -/
private theorem shift_mem_record_iff {w : ℕ → ℝ} : (fun i ↦ w (i + 1)) ∈ record strict n ↔
    ∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed strict := by
  have hpos (j : ℕ) : position 0 (j + 1) w = w 0 + position 0 j (fun i ↦ w (i + 1)) := by
    rw [← position_succ', zero_add, position_eq_add_position_zero]
  rw [mem_record]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := hj.1; omega⟩
    rw [hpos, hpos, add_sub_add_left_eq_sub]
    exact h i (by have := hj.2; omega)
  · have := h (j + 1) ⟨by omega, by omega⟩
    rwa [hpos, hpos, add_sub_add_left_eq_sub] at this

/-- The renewal function after one killed step, expanded in the records of the walk after that
step. Time `n` of the walk after the step is time `n + 1` of the walk. -/
private theorem lintegral_killedStep_ladderRenewalMass_eq_tsum [IsProbabilityMeasure μ] (x : ℝ) :
    ∫⁻ y, μ.ladderRenewalMass strict y ∂μ.killedStep strict x =
      ∑' n, infinitePi (fun _ : ℕ ↦ μ)
        {w | (∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed strict) ∧
          position x (n + 1) w ∈ allowed strict} := by
  set S : ℕ → Set (ℝ × (ℕ → ℝ)) := fun n ↦ {p | x + p.1 ∈ allowed strict ∧
    p.2 ∈ record strict n ∧ position (x + p.1) n p.2 ∈ allowed strict}
  have hB := measurableSet_allowed strict
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurable_const.add measurable_fst hB).inter
      ((measurable_snd (measurableSet_record strict n)).inter
        ((measurable_position n).comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
          hB))
  have hz (z : ℝ) : (allowed strict).indicator (μ.ladderRenewalMass strict) (x + z) =
      ∑' n, infinitePi (fun _ : ℕ ↦ μ) (Prod.mk z ⁻¹' S n) := by
    by_cases h : x + z ∈ allowed strict
    · rw [indicator_of_mem h, ladderRenewalMass_eq_tsum h]
      refine tsum_congr fun n ↦ congrArg _ (Set.ext fun w ↦ ?_)
      simp [S, h]
    · simp [S, h]
  have hpre (n : ℕ) : (fun w : ℕ → ℝ ↦ (w 0, fun i ↦ w (i + 1))) ⁻¹' S n =
      {w | (∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed strict) ∧
          position x (n + 1) w ∈ allowed strict} := by
    ext w
    simp only [S, mem_preimage, mem_ofPred_eq, ← shift_mem_record_iff, position_succ']
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    -- The remaining steps do not go up, so the first step ends in the allowed half-line.
    have h1 := position_nonpos_of_mem_record h.1
    have h2 := h.2
    rw [← position_succ', position_eq_add_position_zero] at h2
    exact isUpperSet_allowed strict (by linarith) h2
  calc ∫⁻ y, μ.ladderRenewalMass strict y ∂μ.killedStep strict x
      = ∫⁻ z, (allowed strict).indicator (μ.ladderRenewalMass strict) (x + z) ∂μ := by
        rw [killedStep_apply, ← lintegral_indicator hB,
          lintegral_map ((measurable_ladderRenewalMass strict).indicator hB) (by fun_prop)]
    _ = ∑' n, (μ.prod (infinitePi fun _ : ℕ ↦ μ)) (S n) := by
        simp_rw [hz, prod_apply (hS _)]
        exact lintegral_tsum fun n ↦ (measurable_measure_prodMk_left (hS n)).aemeasurable
    _ = _ := by
        refine tsum_congr fun n ↦ ?_
        rw [← hpre, ← map_apply (by fun_prop) (hS n),
          TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ]

/-- The renewal function is harmonic for one killed step, as soon as the walk almost surely enters
the allowed half-line at a positive time. -/
theorem lintegral_killedStep_ladderRenewalMass [IsProbabilityMeasure μ]
    (hent : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∃ n, position 0 (n + 1) w ∈ allowed strict)
    (hx : 0 ≤ x) :
    ∫⁻ y, μ.ladderRenewalMass strict y ∂μ.killedStep strict x = μ.ladderRenewalMass strict x := by
  set a : ℕ → ℝ≥0∞ := fun n ↦
    infinitePi (fun _ : ℕ ↦ μ) (record strict n ∩ position x n ⁻¹' allowed strict)
  -- Split according to whether the position relative to the start is allowed.
  have hsplit (n : ℕ) : infinitePi (fun _ : ℕ ↦ μ)
      {w | (∀ j ∈ Icc 1 n, position 0 (n + 1) w - position 0 j w ∉ allowed strict) ∧
        position x (n + 1) w ∈ allowed strict} =
      infinitePi (fun _ : ℕ ↦ μ)
        {w | (∀ j ∈ Icc 1 n, position 0 j w ∉ allowed strict) ∧
          position 0 (n + 1) w ∈ allowed strict} + a (n + 1) := by
    rw [← measure_lastEntrance, ← measure_inter_add_sdiff _
      (measurable_position_right 0 (n + 1) (measurableSet_allowed strict))]
    congr 2
    · ext w
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rw [position_eq_add_position_zero]
      exact isUpperSet_allowed strict (by linarith) h
    · ext w
      simp only [mem_sdiff, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_record]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨fun j hj ↦ ?_, h2⟩
        rcases j.eq_zero_or_pos with rfl | hj0
        · simpa using h3
        · exact h1 j ⟨hj0, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun j hj ↦ h1 j (by have := hj.2; omega), h2⟩, ?_⟩
        simpa using h1 0 (by omega)
  rw [lintegral_killedStep_ladderRenewalMass_eq_tsum]
  simp_rw [hsplit]
  rw [tsum_add, tsum_measure_firstEntrance hent]
  by_cases hxB : x ∈ allowed strict
  · have h0 : a 0 = 1 := by
      simp only [a, record_zero_inter_position_eq_univ hxB, measure_univ]
    rw [ladderRenewalMass_eq_tsum hxB, ← h0]
    exact (tsum_eq_zero_add' (f := a) CompleteLattice.summable).symm
  · -- The strict test at `x = 0`.
    obtain rfl : x = 0 := le_antisymm (not_lt.1 fun h ↦ hxB (Ioi_subset_allowed strict h)) hx
    simp [a, record_inter_position_zero_eq_empty]

/-- A killed step ends in `[0, ∞)`. -/
private theorem ae_nonneg_killedStep [SFinite μ] (strict : Bool) (x : ℝ) :
    ∀ᵐ y ∂μ.killedStep strict x, 0 ≤ y := by
  rw [killedStep_apply]
  refine (ae_restrict_mem (measurableSet_allowed strict)).mono fun y hy ↦ ?_
  exact allowed_subset_Ici strict hy

/-- **Harmonicity of the renewal function**, in `ℝ≥0∞`: if the walk almost surely enters the allowed
half-line at a positive time, the integral of the renewal function against the killed endpoint
measure from `x ≥ 0` at any time `n` is its value at `x`. -/
theorem lintegral_killedWalk_ladderRenewalMass [IsProbabilityMeasure μ]
    (hent : ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∃ n, position 0 (n + 1) w ∈ allowed strict)
    (hx : 0 ≤ x) (n : ℕ) :
    ∫⁻ y, μ.ladderRenewalMass strict y ∂μ.killedWalk strict x n = μ.ladderRenewalMass strict x := by
  induction n generalizing x with
  | zero => rw [killedWalk_zero, lintegral_dirac' _ (measurable_ladderRenewalMass strict)]
  | succ n ih =>
    rw [add_comm, lintegral_killedWalk_add strict x 1 n (measurable_ladderRenewalMass strict),
      killedWalk_one, lintegral_congr_ae ((ae_nonneg_killedStep strict x).mono fun y hy ↦ ih hy),
      lintegral_killedStep_ladderRenewalMass hent hx]

/-! ### The real renewal function -/

variable (μ) in
/-- The renewal function of the descending ladder heights, the real version of
`MeasureTheory.Measure.ladderRenewalMass`. It is zero on `(-∞, 0)`, one at zero, and at `x > 0` it
is the mass that the record measure gives to `[0, x]` for the closed test and to `[0, x)` for the
strict test. For centered increments of finite positive variance these masses are finite. -/
def ladderRenewal (strict : Bool) (x : ℝ) : ℝ := (μ.ladderRenewalMass strict x).toReal

theorem ladderRenewal_def (strict : Bool) (x : ℝ) :
    μ.ladderRenewal strict x = (μ.ladderRenewalMass strict x).toReal := (rfl)

theorem ladderRenewal_of_neg (hx : x < 0) : μ.ladderRenewal strict x = 0 := by
  simp [ladderRenewal_def, ladderRenewalMass_of_neg hx]

@[simp]
theorem ladderRenewal_zero : μ.ladderRenewal strict 0 = 1 := by simp [ladderRenewal_def]

theorem ladderRenewal_nonneg (strict : Bool) (x : ℝ) : 0 ≤ μ.ladderRenewal strict x :=
  ENNReal.toReal_nonneg

@[fun_prop]
theorem measurable_ladderRenewal (strict : Bool) : Measurable (μ.ladderRenewal strict) :=
  (measurable_ladderRenewalMass strict).ennreal_toReal

namespace CenteredFiniteVariance

/-- For centered increments of finite positive variance, the renewal function is finite. -/
theorem ladderRenewalMass_ne_top (h : μ.CenteredFiniteVariance) (strict : Bool) (x : ℝ) :
    μ.ladderRenewalMass strict x ≠ ∞ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [ladderRenewalMass_of_neg hx]
  · simp
  · have := h.isLocallyFiniteMeasure_recordMeasure strict
    rw [ladderRenewalMass_of_pos hx]
    refine ((measure_mono fun y hy ↦ ?_).trans_lt
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := x.toNNReal)).measure_lt_top).ne
    have : 0 ≤ x - y := allowed_subset_Ici strict hy
    exact ⟨zero_le, NNReal.le_toNNReal_of_coe_le (by linarith)⟩

theorem ofReal_ladderRenewal (h : μ.CenteredFiniteVariance) (strict : Bool) (x : ℝ) :
    ENNReal.ofReal (μ.ladderRenewal strict x) = μ.ladderRenewalMass strict x :=
  ENNReal.ofReal_toReal (h.ladderRenewalMass_ne_top strict x)

variable [IsProbabilityMeasure μ]

theorem monotone_ladderRenewal (h : μ.CenteredFiniteVariance) (strict : Bool) :
    Monotone (μ.ladderRenewal strict) := fun _ _ hxy ↦
  ENNReal.toReal_mono (h.ladderRenewalMass_ne_top strict _) (monotone_ladderRenewalMass strict hxy)

/-- The renewal function is at least one on `[0, ∞)`; in particular it is positive there. -/
theorem one_le_ladderRenewal (h : μ.CenteredFiniteVariance) (hx : 0 ≤ x) :
    1 ≤ μ.ladderRenewal strict x := by
  simpa using h.monotone_ladderRenewal strict hx

omit [IsProbabilityMeasure μ] in
/-- A walk with centered increments of finite positive variance almost surely enters the allowed
half-line at a positive time. -/
theorem ae_exists_position_mem_allowed (h : μ.CenteredFiniteVariance) (strict : Bool) :
    ∀ᵐ w ∂infinitePi fun _ : ℕ ↦ μ, ∃ n, position 0 (n + 1) w ∈ allowed strict := by
  filter_upwards [h.ae_not_bddAbove_range_position 0] with w hw
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.1 hw 0
  cases n with
  | zero => simp at hn
  | succ n => exact ⟨n, Ioi_subset_allowed strict hn⟩

private theorem lintegral_ofReal_ladderRenewal_killedWalk (h : μ.CenteredFiniteVariance)
    (strict : Bool) (hx : 0 ≤ x) (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal (μ.ladderRenewal strict y) ∂μ.killedWalk strict x n =
      ENNReal.ofReal (μ.ladderRenewal strict x) := by
  simp_rw [h.ofReal_ladderRenewal]
  exact lintegral_killedWalk_ladderRenewalMass (h.ae_exists_position_mem_allowed strict) hx n

/-- The renewal function is integrable against the killed endpoint measures from `x ≥ 0`. -/
theorem integrable_ladderRenewal_killedWalk (h : μ.CenteredFiniteVariance) (strict : Bool)
    (hx : 0 ≤ x) (n : ℕ) : Integrable (μ.ladderRenewal strict) (μ.killedWalk strict x n) := by
  refine ⟨(measurable_ladderRenewal strict).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (ladderRenewal_nonneg strict)),
    h.lintegral_ofReal_ladderRenewal_killedWalk strict hx n]
  exact ENNReal.ofReal_lt_top

/-- **Harmonicity of the renewal function.** For centered increments of finite positive variance,
the integral of the renewal function against the killed endpoint measure from `x ≥ 0` at any time
`n` is its value at `x`. -/
theorem integral_ladderRenewal_killedWalk (h : μ.CenteredFiniteVariance) (strict : Bool)
    (hx : 0 ≤ x) (n : ℕ) :
    ∫ y, μ.ladderRenewal strict y ∂μ.killedWalk strict x n = μ.ladderRenewal strict x := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (ladderRenewal_nonneg strict))
    (measurable_ladderRenewal strict).aestronglyMeasurable,
    h.lintegral_ofReal_ladderRenewal_killedWalk strict hx n,
    ENNReal.toReal_ofReal (ladderRenewal_nonneg strict x)]

/-- Harmonicity for one step, as an integral over the increment. -/
private theorem integral_indicator_ladderRenewal_add (h : μ.CenteredFiniteVariance) (strict : Bool)
    (hx : 0 ≤ x) :
    ∫ z, (allowed strict).indicator (μ.ladderRenewal strict) (x + z) ∂μ =
      μ.ladderRenewal strict x := by
  have hB := measurableSet_allowed strict
  rw [← h.integral_ladderRenewal_killedWalk strict hx 1, killedWalk_one, killedStep_apply,
    ← integral_indicator hB, integral_map (by fun_prop)
      ((measurable_ladderRenewal strict).indicator hB).aestronglyMeasurable]

/-- The renewal function at the position of the walk, on the event of survival, is integrable. -/
theorem integrable_indicator_survives_ladderRenewal (h : μ.CenteredFiniteVariance) (strict : Bool)
    (hx : 0 ≤ x) (n : ℕ) :
    Integrable ((survives strict x n).indicator fun w ↦ μ.ladderRenewal strict (position x n w))
      (infinitePi fun _ : ℕ ↦ μ) := by
  rw [integrable_indicator_iff (measurableSet_survives strict x n)]
  have := h.integrable_ladderRenewal_killedWalk strict hx n
  rw [killedWalk_def] at this
  exact this.comp_measurable (measurable_position_right x n)

/-- **The renewal martingale.** For centered increments of finite positive variance and `x ≥ 0`, the
renewal function at the position of the walk started at `x`, set to zero once the walk is killed, is
a martingale for the filtration of past increments. -/
theorem martingale_ladderRenewal (h : μ.CenteredFiniteVariance) (strict : Bool) (hx : 0 ≤ x) :
    Martingale (fun n ↦ (survives strict x n).indicator
      fun w ↦ μ.ladderRenewal strict (position x n w)) pastSteps (infinitePi fun _ : ℕ ↦ μ) := by
  have hR := measurable_ladderRenewal (μ := μ) strict
  have hB := measurableSet_allowed strict
  have hint := h.integrable_indicator_survives_ladderRenewal strict hx
  refine martingale_nat (fun n ↦ ((hR.comp (adapted_position x n)).indicator
    (measurableSet_pastSteps_survives strict x n)).stronglyMeasurable) hint fun n ↦ ?_
  -- Write the next value as a function of the past `X` and of the next step `w n`.
  set X : (ℕ → ℝ) → ℝ × ℝ := fun w ↦
    ((survives strict x n).indicator (fun _ ↦ 1) w, position x n w)
  set f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    p.1.1 * (allowed strict).indicator (μ.ladderRenewal strict) (p.1.2 + p.2)
  have hf : Measurable f := by
    have := hR.indicator hB
    fun_prop
  have hsurv : Measurable[pastSteps n] ((survives strict x n).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_pastSteps_survives strict x n)
  have hX : Measurable[pastSteps n] X := hsurv.prodMk (adapted_position x n)
  have hnext : ((survives strict x (n + 1)).indicator
      fun w ↦ μ.ladderRenewal strict (position x (n + 1) w)) = fun w ↦ f (X w, w n) := by
    ext w
    by_cases h1 : w ∈ survives strict x n <;>
      by_cases h2 : position x n w + w n ∈ allowed strict <;>
      simp [f, X, mem_survives_succ', position_succ, h1, h2, -mem_survives]
  have hcond := condExp_comp_prodMk_ae_eq_integral_of_indep (pastSteps.le n) hX
    (measurable_pi_apply n)
    ((iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ).indep_comap_drawFiltration
      measurable_pi_apply le_rfl) hf.aestronglyMeasurable (hnext ▸ hint (n + 1))
  rw [hnext]
  refine .trans (.of_eq (funext fun w ↦ ?_)) hcond.symm
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).map_eq]
  by_cases hw : w ∈ survives strict x n
  · simp [f, X, hw, -mem_survives,
      h.integral_indicator_ladderRenewal_add strict (position_nonneg_of_mem_survives hx hw)]
  · simp [f, X, hw, -mem_survives]

end CenteredFiniteVariance

end MeasureTheory.Measure
