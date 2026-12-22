/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# The volume of a compact open subgroup in a closed subgroup

A compact open subgroup `K` of a topological group meets every closed subgroup `H` in a compact
open subgroup of `H`, which has non-zero finite volume
(`Subgroup.measureReal_subgroupOf_ne_zero`).

## Attribution

Adapted from `New.measureReal_subgroupOf_localIntGL_ne_zero` in
`src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), where the group is `GL_n` of a completion.
-/

public section

open MeasureTheory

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
