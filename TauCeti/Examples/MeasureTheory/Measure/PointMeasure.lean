/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Int
public import TauCeti.MeasureTheory.Measure.PointMeasure

/-!
# Worked examples: point measures and counts

These examples test the carriers of `TauCeti.MeasureTheory.Measure.PointMeasure` and
`TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure` on small cases:

* `δ_a + δ_a` is a point measure with count `2` on `{a}`, and it is not simple;
* Lebesgue measure on `ℝ` is locally finite but not integer-valued, since `[0, 1/2]` has mass
  `1/2`;
* counting measure on `ℚ ⊂ ℝ` is integer-valued but not finite on compact sets, since `[0, 1]`
  contains infinitely many rationals;
* the integer lattice `∑_{k ∈ ℤ} δ_k` is a point measure on `ℝ` with count `⊤` on `ℝ` and count
  `2` on `[0, 2)`;
* the diagonal lattice `∑_{k ∈ ℤ} δ_{(k, k)}` is a marked point measure on `ℝ × ℝ` with mass `2`
  on `[0, 1] × ℝ`, while the vertical lattice `∑_{k ∈ ℤ} δ_{(0, k)}` is finite on compact subsets
  of `ℝ × ℝ` but has infinite mass on `{0} × ℝ`, so it is not a marked measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.PointMeasure

/-! ### A double point -/

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSingletonClass S]

-- A point counted twice has count `2`.
example (a : S) : (PointMeasure.dirac a + PointMeasure.dirac a).count {a} = 2 := by
  classical
  rw [PointMeasure.count_add, PointMeasure.count_dirac a (measurableSet_singleton a)]
  norm_num

-- A double point is not simple.
example (a : S) : ¬ (PointMeasure.dirac a + PointMeasure.dirac a).IsSimple := by
  simp [PointMeasure.isSimple_dirac_add_dirac_iff]

/-! ### Lebesgue measure -/

-- Lebesgue measure is locally finite, with mass `1/2` on `[0, 1/2]`.
example : (LocallyFiniteMeasure.mk (volume : Measure ℝ) : Measure ℝ) (Icc 0 (1 / 2)) = 1 / 2 := by
  simp [Real.volume_Icc]

-- Lebesgue measure is not integer-valued, so it is not a point measure.
example : ¬ (volume : Measure ℝ).IsIntegerValued := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_eq_natCast (measurableSet_Icc (a := (0 : ℝ)) (b := 1 / 2)) (by simp)
  have hr := congrArg ENNReal.toReal hn
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_natCast] at hr
  rcases n with _ | n
  · norm_num at hr
  · push_cast at hr
    linarith [n.cast_nonneg (α := ℝ)]

/-! ### Counting measure on the rationals -/

-- Counting measure on `ℚ ⊂ ℝ` is integer-valued.
example : ((Measure.count : Measure ℚ).map ((↑) : ℚ → ℝ)).IsIntegerValued :=
  Measure.isIntegerValued_count.map

-- Counting measure on `ℚ ⊂ ℝ` is not finite on compact sets: `[0, 1]` has infinite mass.
example : ¬ IsFiniteMeasureOnCompacts ((Measure.count : Measure ℚ).map ((↑) : ℚ → ℝ)) := by
  intro _
  have hlt := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top
    (μ := (Measure.count : Measure ℚ).map ((↑) : ℚ → ℝ))
  have hpre : ((↑) : ℚ → ℝ) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext q
    simp only [mem_preimage, mem_Icc]
    norm_cast
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Icc, hpre,
    Measure.count_apply_infinite (Icc_infinite zero_lt_one)] at hlt
  exact lt_irrefl _ hlt

/-! ### The integer lattice -/

/-- The integer lattice `∑_{k ∈ ℤ} δ_k` is finite on compact subsets of `ℝ`: a compact set
contains finitely many integers. -/
theorem isFiniteMeasureOnCompacts_map_intCast :
    IsFiniteMeasureOnCompacts ((Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ)) :=
  ⟨fun _ hK ↦ by
    rw [Measure.map_apply (measurable_of_countable _) hK.isClosed.measurableSet,
      Measure.count_apply_lt_top]
    exact (Int.isClosedEmbedding_coe_real.isCompact_preimage hK).finite_of_discrete⟩

/-- The integer lattice `∑_{k ∈ ℤ} δ_k` as a point measure on `ℝ`. -/
noncomputable def intLattice : PointMeasure ℝ :=
  haveI := isFiniteMeasureOnCompacts_map_intCast
  PointMeasure.mk ((Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ)) Measure.isIntegerValued_count.map

theorem toMeasure_intLattice :
    (intLattice : Measure ℝ) = (Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ) := by
  rw [intLattice, PointMeasure.toMeasure_mk]

-- The integer lattice has infinitely many points.
example : intLattice.count univ = ⊤ := by
  rw [PointMeasure.count_eq_top_iff, toMeasure_intLattice,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
    Measure.count_apply_infinite infinite_univ]

-- The integer lattice has two points in `[0, 2)`.
example : intLattice.count (Ico 0 2) = 2 := by
  have hpre : ((↑) : ℤ → ℝ) ⁻¹' Ico 0 2 = ↑(Finset.Ico (0 : ℤ) 2) := by
    ext k
    simp
  rw [PointMeasure.count_eq_iff, toMeasure_intLattice,
    Measure.map_apply (measurable_of_countable _) measurableSet_Ico, hpre,
    Measure.count_apply_finset, Int.card_Ico]
  norm_num

/-! ### Marked lattices -/

/-- The diagonal lattice `∑_{k ∈ ℤ} δ_{(k, k)}` on `ℝ × ℝ`. -/
noncomputable abbrev diagonalLattice : Measure (ℝ × ℝ) :=
  (Measure.count : Measure ℤ).map fun k : ℤ ↦ ((k : ℝ), (k : ℝ))

theorem fst_diagonalLattice :
    diagonalLattice.fst = (Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ) := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _)]
  rfl

instance : IsFiniteMeasureOnCompacts diagonalLattice.fst := by
  rw [fst_diagonalLattice]
  exact isFiniteMeasureOnCompacts_map_intCast

-- The diagonal lattice is a marked point measure with two points over `[0, 1]`.
example : ((MarkedPointMeasure.mk diagonalLattice Measure.isIntegerValued_count.map).ground.count
    (Icc 0 1) : ℝ≥0∞) = 2 := by
  have hpre : ((↑) : ℤ → ℝ) ⁻¹' Icc 0 1 = ↑(Finset.Icc (0 : ℤ) 1) := by
    ext k
    simp
  rw [MarkedPointMeasure.coe_count_ground _ measurableSet_Icc, MarkedPointMeasure.toMeasure_mk,
    prod_univ, ← Measure.fst_apply measurableSet_Icc, fst_diagonalLattice,
    Measure.map_apply (measurable_of_countable _) measurableSet_Icc, hpre,
    Measure.count_apply_finset, Int.card_Icc]
  norm_num

/-- The vertical lattice `∑_{k ∈ ℤ} δ_{(0, k)}` on `ℝ × ℝ`. -/
noncomputable abbrev verticalLattice : Measure (ℝ × ℝ) :=
  (Measure.count : Measure ℤ).map fun k : ℤ ↦ ((0 : ℝ), (k : ℝ))

-- The vertical lattice is a point measure on `ℝ × ℝ`.
example : IsFiniteMeasureOnCompacts verticalLattice ∧ verticalLattice.IsIntegerValued := by
  refine ⟨⟨fun K hK ↦ ?_⟩, Measure.isIntegerValued_count.map⟩
  rw [Measure.map_apply (measurable_of_countable _) hK.isClosed.measurableSet,
    Measure.count_apply_lt_top]
  exact (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hK.image continuous_snd)).finite_of_discrete.subset fun k hk ↦ ⟨_, hk, rfl⟩

-- The vertical lattice has infinite mass on `{0} × ℝ`, so it is not a marked measure.
example : ¬ IsFiniteMeasureOnCompacts verticalLattice.fst := by
  rw [Measure.isFiniteMeasureOnCompacts_fst_iff]
  intro h
  have hlt := h {0} isCompact_singleton
  rw [Measure.map_apply (measurable_of_countable _)
      ((measurableSet_singleton _).prod MeasurableSet.univ)] at hlt
  have hpre : (fun k : ℤ ↦ ((0 : ℝ), (k : ℝ))) ⁻¹' ({0} ×ˢ univ) = univ := by
    ext k
    simp
  rw [hpre, Measure.count_apply_infinite infinite_univ] at hlt
  exact lt_irrefl _ hlt

end TauCeti.Examples.PointMeasure
