/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.Coset.Pullback

/-!
# Measures of coset stabilizers

For the left action of `H ≤ G` on `G ⧸ J`, a coset stabilizer has positive mass for any
open-positive measure when `J` is open. The mass is finite for a measure finite on compact sets
when `H` is closed and `J` is compact. These are the two bounds needed for inverse-stabilizer
weights in quotient integration.
-/

public section

open MulAction Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] {H J : Subgroup G}

/-- A coset of an open subgroup has a stabilizer of nonzero mass for any open-positive measure
on the acting subgroup `H`. -/
theorem measure_stabilizer_quotient_ne_zero (ν : Measure H) [ν.IsOpenPosMeasure]
    (hJ : IsOpen (J : Set G)) (g : G) : ν (stabilizer H (g : G ⧸ J)) ≠ 0 := by
  refine IsOpen.measure_ne_zero ν ?_ ⟨1, (stabilizer H _).one_mem⟩
  rw [J.stabilizer_quotient_mk_eq_preimage H]
  exact (hJ.smul g).preimage ((continuous_mul_const g).comp continuous_subtypeVal)

/-- If `H` is closed and `J` is compact, a coset stabilizer has finite mass for any measure on
`H` finite on compact sets. -/
theorem measure_stabilizer_quotient_lt_top (ν : Measure H) [IsFiniteMeasureOnCompacts ν]
    (hH : IsClosed (H : Set G)) (hJ : IsCompact (J : Set G)) (g : G) :
    ν (stabilizer H (g : G ⧸ J)) < ∞ := by
  rw [J.stabilizer_quotient_mk_eq_preimage H]
  exact (hH.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    ((Homeomorph.mulRight g).isCompact_preimage.2 (hJ.smul g))).measure_lt_top

end MeasureTheory.Measure
