/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Trim
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.OpenPos.Trim

/-!
# Haar measures on finer `σ`-algebras

A left-invariant measure on a topological group can be defined on a `σ`-algebra that is strictly
finer than the Borel `σ`-algebra, such as the counting measure on all subsets. Its restriction to
the Borel sets is again left-invariant, and is a Haar measure if the original measure is one. So
statements about Borel functions on such a group reduce to the case of a Borel measure, with
`MeasureTheory.lintegral_trim`.

## Main results

* `MeasureTheory.Measure.isMulLeftInvariant_trim_borel`: the restriction to the Borel sets of a
  left-invariant measure is left-invariant.
* `MeasureTheory.Measure.isHaarMeasure_trim_borel`: the restriction of a Haar measure is a Haar
  measure.
-/

public section

namespace MeasureTheory.Measure

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G)

/-- The restriction to the Borel sets of a left-invariant measure is left-invariant. -/
@[to_additive /-- The restriction to the Borel sets of a left-invariant measure is
left-invariant. -/]
theorem isMulLeftInvariant_trim_borel [Mul G] [MeasurableSingletonClass G]
    [SeparatelyContinuousMul G] [μ.IsMulLeftInvariant] :
    @IsMulLeftInvariant G (borel G) _ (μ.trim OpensMeasurableSpace.borel_le) := by
  refine @IsMulLeftInvariant.mk G (borel G) _ _ fun g ↦ ?_
  have hg : Measurable[borel G, borel G] (g * ·) := (continuous_const_mul g).borel_measurable
  refine @Measure.ext G (borel G) _ _ fun s hs ↦ ?_
  rw [@map_apply G G (borel G) (borel G) _ _ hg s hs, trim_measurableSet_eq _ (hg hs),
    trim_measurableSet_eq _ hs]
  conv_rhs => rw [← map_mul_left_eq_self μ g]
  exact (map_apply_of_aemeasurable (aemeasurable_of_map_eq_self (map_mul_left_eq_self μ g))
    (OpensMeasurableSpace.borel_le s hs)).symm

/-- The restriction to the Borel sets of a Haar measure is a Haar measure. -/
@[to_additive /-- The restriction to the Borel sets of an additive Haar measure is an additive Haar
measure. -/]
theorem isHaarMeasure_trim_borel [Group G] [T2Space G] [SeparatelyContinuousMul G]
    [μ.IsHaarMeasure] :
    @IsHaarMeasure G _ _ (borel G) (μ.trim OpensMeasurableSpace.borel_le) := by
  have hinv := isMulLeftInvariant_trim_borel μ
  have hpos := isOpenPosMeasure_trim_borel μ
  have hm := OpensMeasurableSpace.borel_le (X := G)
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (μ.trim hm) :=
    ⟨fun K hK ↦ (trim_measurableSet_eq hm hK.measurableSet).trans_lt hK.measure_lt_top⟩
  exact { }

end MeasureTheory.Measure
