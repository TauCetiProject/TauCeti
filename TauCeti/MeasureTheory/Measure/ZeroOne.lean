/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff
import TauCeti.Algebra.Order.Ring.Abs
import Mathlib.Algebra.GroupWithZero.Idempotent

/-!
# Zero-one criteria and almost surely constant maps

A set under a finite measure has mass `0` or `1` if it admits arbitrarily close pairs of
approximants whose intersection mass factors. No measurability of these sets is required.
This is the approximation step of the Hewitt–Savage zero-one law and of dissociated-array
ergodicity.

A zero-one measure gives every measurable set mass `0` or `1`. Mathlib's
`MeasureTheory.IsZeroOneMeasure.exists_eq_dirac` identifies such a measure with a Dirac mass, but
only when the carrier is standard Borel. This file records the form that survives on an arbitrary
carrier: a measurable map *into* a countably separated space, in particular into a standard Borel
space, is almost surely constant, because countably many sets separate its values and its preimage
of each of them has mass `0` or `1`.

The carrier itself needs no Borel structure, so this applies to a space that carries a measurable
map into a countably separated space without being standard Borel — for instance
`ProbabilityMeasure α` for a countably generated `α`, which
`TauCeti.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_probabilityMeasure` evaluates into a
countable power of `ℝ≥0∞`.

In particular, a nonzero zero-one measure on a countably separated space is a Dirac mass.

## Main results

* `TauCeti.MeasureTheory.measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul`:
  arbitrarily close factoring approximants force a zero-one set.

* `TauCeti.MeasureTheory.IsZeroOneMeasure.exists_ae_eq_const`: under a zero-one measure, an
  almost-everywhere measurable map into a countably separated space agrees almost everywhere with
  a single value.

* `TauCeti.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated`: on a countably
  separated space, a nonzero zero-one measure is a Dirac measure.

* `TauCeti.MeasureTheory.exists_ae_eq_const_of_forall_zero_or_one`: a map into a countably
  separated space, measurable for a sub-σ-algebra all of whose sets have measure `0` or `1`,
  agrees almost everywhere with a single value.

## References

* Edwin Hewitt and Leonard J. Savage, *Symmetric measures on Cartesian products*, Transactions of
  the American Mathematical Society **80** (1955), 470–501, <https://doi.org/10.2307/1992999>.

* Olav Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005, Chapter 1.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal symmDiff

namespace TauCeti

namespace MeasureTheory

/-- Two approximants within `e ≤ 1` of `s` whose intersection mass factors force
`|μ s - (μ s)²| ≤ e (2 μ s + 3)`. -/
private theorem abs_toReal_sub_mul_self_le_of_symmDiff_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t t' s : Set Ω} {e : ℝ} (he : e ≤ 1) (h1 : μ.real (symmDiff t s) ≤ e)
    (h2 : μ.real (symmDiff t' s) ≤ e)
    (hinter : μ.real (t ∩ t') = μ.real t * μ.real t') :
    |μ.real s - μ.real s * μ.real s| ≤ e * (2 * μ.real s + 3) := by
  have hbt : |μ.real t - μ.real s| ≤ e :=
    (abs_toReal_sub_le_toReal_symmDiff (measure_ne_top μ _) (measure_ne_top μ _)).trans h1
  have hbt' : |μ.real t' - μ.real s| ≤ e :=
    (abs_toReal_sub_le_toReal_symmDiff (measure_ne_top μ _) (measure_ne_top μ _)).trans h2
  have he0 : 0 ≤ e := (abs_nonneg _).trans hbt
  have hbi : |μ.real (t ∩ t') - μ.real s| ≤ 2 * e :=
    (abs_toReal_inter_sub_le_toReal_symmDiff_add
      (measure_ne_top μ _) (measure_ne_top μ _)).trans (by
        simpa only [Measure.real] using
          (calc
            μ.real (t ∆ s) + μ.real (t' ∆ s) ≤ e + e := add_le_add h1 h2
            _ = 2 * e := (two_mul e).symm))
  have hprod : |μ.real t * μ.real t' - μ.real s * μ.real s| ≤
      e * (2 * μ.real s + e) :=
    TauCeti.abs_mul_sub_mul_self_le hbt hbt' ENNReal.toReal_nonneg (mul_comm _ _).le
  rw [hinter] at hbi
  have hsplit : μ.real s - μ.real s * μ.real s =
      (μ.real s - μ.real t * μ.real t') +
        (μ.real t * μ.real t' - μ.real s * μ.real s) := by ring
  calc |μ.real s - μ.real s * μ.real s|
      ≤ |μ.real s - μ.real t * μ.real t'| +
          |μ.real t * μ.real t' - μ.real s * μ.real s| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ 2 * e + e * (2 * μ.real s + e) := by rw [abs_sub_comm]; linarith
    _ ≤ e * (2 * μ.real s + 3) := by nlinarith [ENNReal.toReal_nonneg (a := μ s)]

/-- **Arbitrarily close factoring approximants force a zero-one set.** Suppose that for every
`ε > 0`, the set `s` is within `ε` in symmetric-difference measure of two sets `t` and `t'`
whose intersection mass factors. Then `s` has measure `0` or `1`.

The sets need not be measurable, and the approximants need not have the same measure; only the
displayed factorization of their intersection is used. -/
theorem measure_eq_zero_or_one_of_forall_exists_symmDiff_lt_inter_eq_mul {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω}
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ t t' : Set Ω,
        μ.real (symmDiff t s) < ε ∧ μ.real (symmDiff t' s) < ε ∧
        μ.real (t ∩ t') = μ.real t * μ.real t') :
    μ s = 0 ∨ μ s = 1 := by
  have hsq : μ.real s = μ.real s * μ.real s := by
    by_contra hne
    set d : ℝ := |μ.real s - μ.real s * μ.real s| with hd
    have hd0 : 0 < d := hd ▸ abs_pos.mpr (sub_ne_zero.mpr hne)
    have hq0 : 0 ≤ μ.real s := ENNReal.toReal_nonneg
    -- an `ε` at most `1` and small enough that `ε (2 μ s + 3) < d`
    set e : ℝ := min 1 (d / (2 * (2 * μ.real s + 3)))
    have he0 : 0 < e := lt_min one_pos (by positivity)
    obtain ⟨t, t', h1, h2, hinter⟩ := happrox e he0
    have hfinal := abs_toReal_sub_mul_self_le_of_symmDiff_le (min_le_left _ _)
      h1.le h2.le hinter
    rw [← hd] at hfinal
    have hle : e * (2 * μ.real s + 3) ≤ d / 2 := by
      calc e * (2 * μ.real s + 3) ≤
          d / (2 * (2 * μ.real s + 3)) * (2 * μ.real s + 3) := by
            gcongr; exact min_le_right _ _
        _ = d / 2 := by field_simp
    linarith
  have hfin : μ s ≠ ∞ := measure_ne_top μ s
  have h01 : μ.real s = 0 ∨ μ.real s = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp hsq.symm
  rcases h01 with h0 | h1
  · exact Or.inl (((ENNReal.toReal_eq_zero_iff (μ s)).mp h0).resolve_right hfin)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff (μ s)).mp h1)

/-- **A zero-one law is almost surely constant along a measurable map.** If `π` is a nonzero
zero-one measure and `f` takes values in a countably separated space, such as a standard Borel
space, then `f` equals a single value `q` almost everywhere.

The carrier `Ω` needs no topological or Borel structure of its own, and `f` need only be
almost-everywhere measurable. -/
theorem IsZeroOneMeasure.exists_ae_eq_const {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace.CountablySeparated β] {π : Measure Ω} [NeZero π]
    [_root_.MeasureTheory.IsZeroOneMeasure π] {f : Ω → β} (hf : AEMeasurable f π) :
    ∃ q : β, ∀ᵐ ω ∂π, f ω = q := by
  have : IsProbabilityMeasure π := by
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ := π) with (h | h)
    · simp_all
    · exact ⟨h⟩
  have : Nonempty β := (nonempty_of_isProbabilityMeasure π).map f
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  rcases _root_.MeasureTheory.Measure.zero_one π (f ⁻¹' U) with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
  · exact Or.inl ((mem_ae_iff_prob_eq_one₀ (hf.nullMeasurableSet_preimage hU)).2 h)

/-- On a countably separated space, a nonzero zero-one measure is a Dirac measure. Mathlib's
`MeasureTheory.IsZeroOneMeasure.exists_eq_dirac` is the case of a standard Borel space. -/
theorem IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablySeparated Ω] {π : Measure Ω} [NeZero π]
    [_root_.MeasureTheory.IsZeroOneMeasure π] : ∃ ω, π = Measure.dirac ω := by
  obtain ⟨ω, hω⟩ := IsZeroOneMeasure.exists_ae_eq_const (π := π) aemeasurable_id
  have huniv : π univ = 1 := (Measure.zero_one π univ).resolve_left (NeZero.ne _)
  refine ⟨ω, ?_⟩
  calc π = π.map id := Measure.map_id.symm
    _ = π.map fun _ ↦ ω := Measure.map_congr hω
    _ = Measure.dirac ω := by rw [Measure.map_const, huniv, one_smul]

/-- A function measurable for a `μ`-trivial σ-algebra — one all of whose sets have measure `0` or
`1` — into a nonempty countably separated measurable space agrees `μ`-almost everywhere with a
constant. -/
theorem exists_ae_eq_const_of_forall_zero_or_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {m' : MeasurableSpace Ω} (hm' : m' ≤ m0)
    (htriv : ∀ s, MeasurableSet[m'] s → μ s = 0 ∨ μ s = 1) {β : Type*} [Nonempty β]
    [MeasurableSpace β] [MeasurableSpace.CountablySeparated β] {f : Ω → β}
    (hf : Measurable[m'] f) : ∃ c, f =ᵐ[μ] fun _ => c := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨Classical.arbitrary β, by simp [Filter.EventuallyEq, ae_zero]⟩
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  rcases htriv _ (hf hU) with h | h
  · exact .inr (measure_eq_zero_iff_ae_notMem.1 h)
  · exact .inl (ae_iff.2 ((prob_compl_eq_zero_iff (hm' _ (hf hU))).2 h))

end MeasureTheory

end TauCeti
