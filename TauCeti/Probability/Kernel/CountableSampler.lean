/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Cumulative-weight sampling on countable spaces

A probability law on the natural numbers partitions `[0,1)` into left-closed,
right-open cumulative-mass intervals. `Measure.natSampler` selects the interval
containing the supplied uniform variable. Empty intervals are skipped, including
at zero, so a state of zero mass is never selected. An injective enumeration
transports this construction to any nonempty countable measurable space with measurable singletons.

The samplers are jointly measurable in a measurable family of probability laws.
Their pushforward identities allow the independent-noise construction of Markov
chains to use this explicit endpoint convention instead of an abstract sampler.

The sampled index is nondecreasing in the uniform variable: the sampler is the
quantile function of the law for the order given by the enumeration. Because the
intervals are left-closed, it is the right-continuous inverse of the cumulative
distribution function, `MeasureTheory.Measure.upperQuantile`, at every level in `[0,1)`
(`upperQuantile_map_natCast_eq_natSampler`, `upperQuantile_map_eq_apply_countableSampler`).

The cumulative-weight construction is the usual inverse-transform method; see
J. R. Norris, *Markov Chains* (1997), §1.1. The independent-noise path-law theorem
is supplied by `TauCeti.Probability.hasLaw_randomizedChain`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace MeasureTheory.Measure

/-- The law of the uniform levels fed to the samplers, Lebesgue measure on `[0,1)`, is a
probability measure. -/
instance isProbabilityMeasure_comap_subtypeVal_Ico :
    IsProbabilityMeasure ((volume : Measure ℝ).comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)) :=
  ⟨by rw [← volume_set_subtypeVal_def, ← preimage_univ (f := Subtype.val),
    volume_preimage_coe measurableSet_Ico.nullMeasurableSet MeasurableSet.univ, univ_inter,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- The first state `n` whose cumulative mass `μ.real (Iic n)` is strictly above `u`.
The left endpoint belongs to the next nonempty interval; in particular zero-weight states
are never selected. -/
def natSampler (u : Ico (0 : ℝ) 1) : ℕ :=
  Nat.find (μ.exists_nat_lt_measureReal_Iic u.property.2)

/-- A sampled index is the first strict cumulative crossing. -/
theorem natSampler_eq_iff (u : Ico (0 : ℝ) 1) (n : ℕ) :
    μ.natSampler u = n ↔
      (u : ℝ) < μ.real (Iic n) ∧ ∀ j < n, μ.real (Iic j) ≤ u := by
  classical
  simp only [natSampler, Nat.find_eq_iff, not_lt]

/-- The sampled index is at most `n` exactly when the level lies strictly below the cumulative
mass of the states up to `n`. -/
@[simp] theorem natSampler_le_iff (u : Ico (0 : ℝ) 1) (n : ℕ) :
    μ.natSampler u ≤ n ↔ (u : ℝ) < μ.real (Iic n) := by
  have hu := (μ.natSampler_eq_iff u _).1 rfl
  refine ⟨fun h => hu.1.trans_le (measureReal_mono (Iic_subset_Iic.2 h)), fun h => ?_⟩
  by_contra! hn
  exact (hu.2 n hn).not_gt h

/-- The sampled index is nondecreasing in the uniform variable. -/
theorem monotone_natSampler : Monotone μ.natSampler := fun u v huv =>
  (μ.natSampler_le_iff u _).2 <|
    (Subtype.coe_le_coe.2 huv).trans_lt ((μ.natSampler_le_iff v _).1 le_rfl)

/-- The interval assigned to `n` includes its left endpoint and excludes its right endpoint. -/
@[simp] theorem natSampler_eq_iff_mem_Ico (u : Ico (0 : ℝ) 1) (n : ℕ) :
    μ.natSampler u = n ↔ (u : ℝ) ∈ Ico (μ.real (Iio n)) (μ.real (Iic n)) := by
  rw [natSampler_eq_iff]
  cases n with
  | zero => simp [u.property.1]
  | succ n =>
    have heq : (Iio (n + 1) : Set ℕ) = Iic n := by ext j; simp
    rw [heq]
    constructor
    · rintro ⟨hu, hprev⟩
      exact ⟨hprev n (by omega), hu⟩
    · rintro ⟨hprev, hu⟩
      exact ⟨hu, fun j hj => (measureReal_mono (Iic_subset_Iic.2 (by omega))).trans hprev⟩

/-- Cumulative sampling is measurable jointly in any measurable family of probability laws. -/
theorem measurable_natSampler_family {Ω : Type*} [MeasurableSpace Ω]
    (ν : Ω → Measure ℕ) [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) :
    Measurable fun p : Ω × Ico (0 : ℝ) 1 => (ν p.1).natSampler p.2 := by
  classical
  apply measurable_find
  intro n
  exact measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
    (((Measure.measurable_coe .of_discrete).comp (hν.comp measurable_fst)).ennreal_toReal)

/-- A fixed cumulative sampler is measurable. -/
@[fun_prop] theorem measurable_natSampler : Measurable μ.natSampler := by
  exact (measurable_natSampler_family (fun _ : Unit => μ) measurable_const).comp
    (measurable_const (a := ()).prodMk measurable_id)

/-- The preimage of each state is its cumulative-mass interval, including at zero. -/
theorem preimage_natSampler_singleton (n : ℕ) :
    μ.natSampler ⁻¹' {n} =
      Subtype.val ⁻¹' Ico (μ.real (Iio n)) (μ.real (Iic n)) := by
  ext u
  exact μ.natSampler_eq_iff_mem_Ico u n

/-- Uniform cumulative sampling has the prescribed law. -/
@[simp] theorem map_natSampler :
    ((volume : Measure ℝ).comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)).map μ.natSampler = μ := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply μ.measurable_natSampler .of_discrete,
    μ.preimage_natSampler_singleton, ← volume_set_subtypeVal_def,
    volume_preimage_coe measurableSet_Ico.nullMeasurableSet measurableSet_Ico]
  have hsub : Ico (μ.real (Iio n)) (μ.real (Iic n)) ⊆ Ico (0 : ℝ) 1 :=
    fun u hu => ⟨measureReal_nonneg.trans hu.1, hu.2.trans_le measureReal_le_one⟩
  rw [inter_eq_left.2 hsub, Real.volume_Ico]
  rw [← measureReal_sdiff Iio_subset_Iic_self .of_discrete, Iic_sdiff_Iio_same,
    ofReal_measureReal]

/-- The cumulative sampler is the upper quantile function of the law cast to the reals: the
left-closed intervals make it the right-continuous inverse of the cumulative distribution
function, at every level in `[0,1)`, including the level `0`. -/
theorem upperQuantile_map_natCast_eq_natSampler (u : Ico (0 : ℝ) 1) :
    (μ.map (Nat.cast : ℕ → ℝ)).upperQuantile u = μ.natSampler u := by
  have hset : {x : ℝ | (u : ℝ) < cdf (μ.map (Nat.cast : ℕ → ℝ)) x} =
      Ici (μ.natSampler u : ℝ) := by
    ext x
    rcases lt_or_ge x 0 with hx | hx
    · rw [mem_ofPred_eq, cdf_map_natCast_of_neg μ hx, mem_Ici]
      exact iff_of_false u.property.1.not_gt (hx.trans_le (Nat.cast_nonneg _)).not_ge
    · rw [mem_ofPred_eq, cdf_map_natCast μ hx, mem_Ici, ← Nat.le_floor_iff hx,
        natSampler_le_iff]
  rw [upperQuantile_def, hset, csInf_Ici]

/-- Every sampled state has strictly positive mass, not just almost surely. -/
theorem measureReal_singleton_natSampler_pos (u : Ico (0 : ℝ) 1) :
    0 < μ.real {μ.natSampler u} := by
  have hu := (μ.natSampler_eq_iff_mem_Ico u (μ.natSampler u)).1 rfl
  rw [← Iic_sdiff_Iio_same, measureReal_sdiff Iio_subset_Iic_self .of_discrete]
  exact sub_pos.2 (hu.1.trans_lt hu.2)

section Countable

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [Nonempty α] (ν : Measure α) [IsProbabilityMeasure ν] (e : α ↪ ℕ)

/-- Sample a countable law using the order supplied by an injective enumeration.
Finite enumerations and enumerations with gaps use the same construction. -/
def countableSampler (u : Ico (0 : ℝ) 1) : α :=
  invFun e ((ν.map e).natSampler u)

omit [Countable α] [MeasurableSingletonClass α] in
/-- The countable sampler decodes the natural-valued cumulative sampler. -/
theorem countableSampler_def (u : Ico (0 : ℝ) 1) :
    ν.countableSampler e u = invFun e ((ν.map e).natSampler u) := (rfl)

omit [Nonempty α] in
/-- The natural sampler never selects a gap in the enumeration. -/
theorem natSampler_map_mem_range (u : Ico (0 : ℝ) 1) :
    (ν.map e).natSampler u ∈ Set.range e := by
  have hpos := (ν.map e).measureReal_singleton_natSampler_pos u
  rw [map_measureReal_apply (measurable_of_countable e) .of_discrete] at hpos
  exact nonempty_of_measureReal_ne_zero hpos.ne'

/-- Encoding the sampled state recovers its sampled natural index. -/
@[simp] theorem apply_countableSampler (u : Ico (0 : ℝ) 1) :
    e (ν.countableSampler e u) = (ν.map e).natSampler u := by
  rw [countableSampler_def]
  exact invFun_eq (ν.natSampler_map_mem_range e u)

/-- A countable state is selected on its left-closed, right-open cumulative interval. -/
@[simp] theorem countableSampler_eq_iff (u : Ico (0 : ℝ) 1) (a : α) :
    ν.countableSampler e u = a ↔
      (u : ℝ) ∈ Ico (ν.real {b | e b < e a}) (ν.real {b | e b ≤ e a}) := by
  rw [← e.injective.eq_iff, apply_countableSampler,
    natSampler_eq_iff_mem_Ico, map_measureReal_apply (measurable_of_countable e) .of_discrete,
    map_measureReal_apply (measurable_of_countable e) .of_discrete]
  rfl

omit [Countable α] in
/-- The enumeration index of the sampled state is nondecreasing in the uniform variable. -/
theorem monotone_apply_countableSampler : Monotone fun u => e (ν.countableSampler e u) :=
  fun u v huv => by
    have := e.injective.countable
    simpa only [apply_countableSampler] using (ν.map e).monotone_natSampler huv

omit [Countable α] in
/-- The countable sampler is the upper quantile function of the law of the enumeration index,
cast to the reals: the sampled state is the one whose index is that quantile. -/
theorem upperQuantile_map_eq_apply_countableSampler (u : Ico (0 : ℝ) 1) :
    (ν.map fun a => (e a : ℝ)).upperQuantile u = e (ν.countableSampler e u) := by
  have := e.injective.countable
  rw [apply_countableSampler, ← upperQuantile_map_natCast_eq_natSampler,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable e), Function.comp_def]

/-- Every sampled countable state has strictly positive mass, even at cumulative endpoints. -/
theorem measureReal_singleton_countableSampler_pos (u : Ico (0 : ℝ) 1) :
    0 < ν.real {ν.countableSampler e u} := by
  have hpos := (ν.map e).measureReal_singleton_natSampler_pos u
  rw [← ν.apply_countableSampler e u,
    map_measureReal_apply (measurable_of_countable e) .of_discrete] at hpos
  simpa only [Set.preimage_singleton, e.injective.eq_iff, Set.ofPred_eq_eq_singleton] using hpos

/-- Countable sampling is jointly measurable in a measurable family of probability laws. -/
theorem measurable_countableSampler_family {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Ω → Measure α) [∀ ω, IsProbabilityMeasure (ρ ω)] (hρ : Measurable ρ) :
    Measurable fun p : Ω × Ico (0 : ℝ) 1 => (ρ p.1).countableSampler e p.2 := by
  exact (measurable_of_countable (invFun e)).comp
    (measurable_natSampler_family (fun ω => (ρ ω).map e)
      ((Measure.measurable_map e (measurable_of_countable e)).comp hρ))

/-- A fixed countable sampler is measurable. -/
@[fun_prop] theorem measurable_countableSampler : Measurable (ν.countableSampler e) := by
  exact (measurable_countableSampler_family e (fun _ : Unit => ν) measurable_const).comp
    (measurable_const (a := ()).prodMk measurable_id)

/-- Uniform countable sampling has the prescribed law. -/
@[simp] theorem map_countableSampler :
    ((volume : Measure ℝ).comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ)).map
      (ν.countableSampler e) = ν := by
  have hfun : ν.countableSampler e = invFun e ∘ (ν.map e).natSampler :=
    funext (ν.countableSampler_def e)
  rw [hfun, ← Measure.map_map (measurable_of_countable (invFun e))
    (ν.map e).measurable_natSampler, map_natSampler,
    Measure.map_map (measurable_of_countable (invFun e)) (measurable_of_countable e)]
  convert ν.map_id using 2
  exact funext (leftInverse_invFun e.injective)

end Countable

end MeasureTheory.Measure
