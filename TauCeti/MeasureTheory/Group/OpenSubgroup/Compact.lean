/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The volume of a compact open subgroup

A compact open subgroup of a topological group has non-zero finite volume
(`OpenSubgroup.measureReal_ne_zero`). A compact open subgroup `K` meets every closed subgroup `H`
in a compact open subgroup of `H`, which has non-zero finite volume
(`Subgroup.measureReal_subgroupOf_ne_zero`).

## Attribution

`Subgroup.measureReal_subgroupOf_ne_zero` is adapted from
`New.measureReal_subgroupOf_localIntGL_ne_zero` in
`src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), where the group is `GL_n` of a completion.
-/

public section

open MeasureTheory

/-- A compact open subgroup has nonzero real volume for every measure that is finite on compact sets
and positive on nonempty open sets, in particular for a Haar measure. -/
theorem OpenSubgroup.measureReal_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (m : Measure G)
    [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] : m.real (U : Set G) ≠ 0 :=
  (measureReal_ne_zero_iff hU.measure_lt_top.ne).2 (U.isOpen.measure_ne_zero m ⟨1, U.one_mem⟩)

/-- Let `K` be a compact open subgroup and `H` a closed subgroup of a topological group. The
subgroup `K ∩ H` of `H` has non-zero finite volume for every measure on `H` that is positive on
non-empty open sets and finite on compact sets, such as a Haar measure. -/
theorem Subgroup.measureReal_subgroupOf_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    {K H : Subgroup G} [MeasurableSpace H] (hK : IsOpen (K : Set G)) (hK' : IsCompact (K : Set G))
    (hH : IsClosed (H : Set G)) (μ : Measure H) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] : μ.real (K.subgroupOf H : Set H) ≠ 0 := by
  have h_compact : IsCompact (K.subgroupOf H : Set H) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage hK'
  rw [measureReal_ne_zero_iff h_compact.measure_ne_top]
  exact (hK.preimage continuous_subtypeVal).measure_ne_zero μ ⟨1, one_mem _⟩
