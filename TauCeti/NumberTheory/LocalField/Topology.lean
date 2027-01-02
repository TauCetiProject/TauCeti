/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import Mathlib.Topology.Algebra.Module.Cardinality
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import Mathlib.Data.NNRat.Encodable

/-!
# Point-set topology of a nonarchimedean local field

A nonarchimedean local field `K` is Hausdorff (Mathlib's `IsValuativeTopology.instT2Space`) and
locally compact (part of `IsNonarchimedeanLocalField K`). This file adds that it is second
countable, and records that it is totally disconnected: its valuative topology is nonarchimedean
(`TauCeti.instNonarchimedeanRingOfIsValuativeTopology`), so Mathlib's
`NonarchimedeanAddGroup.instTotallySeparated` applies.

These four properties are what the point topology on the rational points of an affine group over
`K` inherits (`TauCeti/Topology/Algebra/PointTopology/Separation.lean`).

Second countability is proved through the normalized absolute value
(`TauCeti.normalizedNontriviallyNormedField`): a locally compact nontrivially normed field is a
proper metric space, and proper metric spaces are second countable. The same transport shows that
no point of `K` is isolated, as in every nontrivially normed field; through Mathlib's
`MeasureTheory.Measure.IsAddHaarMeasure.nullSingletonClass`, an additive Haar measure on `K` then
gives every singleton mass zero. Since `K` is complete for this norm, it has at least the
cardinality of the continuum, by Mathlib's `continuum_le_cardinal_of_nontriviallyNormedField`;
in particular `K` is uncountable.

## Main declarations

* `TauCeti.normalizedNontriviallyNormedField_properSpace`: a nonarchimedean local field is a proper
  space for its normalized absolute value.
* `TauCeti.instSecondCountableTopologyOfIsNonarchimedeanLocalField`: a nonarchimedean local field
  is second countable.
* `TauCeti.instNeBotNhdsNEOfIsNonarchimedeanLocalField`: no point of a nonarchimedean local field
  is isolated.
* `TauCeti.continuum_le_cardinal_of_isNonarchimedeanLocalField`,
  `TauCeti.instUncountableOfIsNonarchimedeanLocalField`: a nonarchimedean local field has at least
  the cardinality of the continuum, and is uncountable.
* `TauCeti.instCountableValueGroupWithZeroOfIsNonarchimedeanLocalField`: the value group of a
  nonarchimedean local field is countable.
* `TauCeti.tendsto_inv_cocompact_nhds_zero`: inversion on a nonarchimedean local field tends to `0`
  at infinity.
-/

public section

open ValuativeRel Filter Topology

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- A nonarchimedean local field is a proper space for its normalized absolute value. -/
theorem normalizedNontriviallyNormedField_properSpace :
    letI := normalizedNontriviallyNormedField K
    ProperSpace K := by
  -- The topology of the normalized absolute value is the given one only propositionally.
  let _ := normalizedNontriviallyNormedField K
  have : @WeaklyLocallyCompactSpace K (normalizedNormedFieldTopology K) := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  exact .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K

/-- A nonarchimedean local field is second countable. -/
instance instSecondCountableTopologyOfIsNonarchimedeanLocalField : SecondCountableTopology K := by
  -- Work with the metric of the normalized absolute value, whose topology is the given one only
  -- propositionally, and transport the conclusion back along `normalizedNormedField_topology_eq`.
  let _ := normalizedNontriviallyNormedField K
  have := normalizedNontriviallyNormedField_properSpace K
  have h : @SecondCountableTopology K (normalizedNormedFieldTopology K) :=
    secondCountable_of_proper
  rwa [normalizedNormedField_topology_eq] at h

/-- No point of a nonarchimedean local field is isolated: the punctured neighbourhood filter
`𝓝[≠] x` is nontrivial, as in every nontrivially normed field. -/
instance instNeBotNhdsNEOfIsNonarchimedeanLocalField (x : K) : (𝓝[≠] x).NeBot := by
  let _ := normalizedNontriviallyNormedField K
  have h : @NeBot K (@nhdsWithin K (normalizedNormedFieldTopology K) x {x}ᶜ) :=
    NormedField.nhdsNE_neBot x
  rwa [normalizedNormedField_topology_eq] at h

/-- A nonarchimedean local field has at least the cardinality of the continuum, as every complete
nontrivially normed field does. -/
theorem continuum_le_cardinal_of_isNonarchimedeanLocalField :
    Cardinal.continuum ≤ Cardinal.mk K := by
  let _ := normalizedNontriviallyNormedField K
  have := normalizedNormedField_completeSpace (K := K)
  exact continuum_le_cardinal_of_nontriviallyNormedField K

/-- A nonarchimedean local field is uncountable. -/
instance instUncountableOfIsNonarchimedeanLocalField : Uncountable K :=
  Cardinal.aleph0_lt_mk_iff.1
    (Cardinal.aleph0_lt_continuum.trans_le continuum_le_cardinal_of_isNonarchimedeanLocalField)

variable (K) in
/-- The value group of a nonarchimedean local field is countable: it is isomorphic to `ℤᵐ⁰`, which
embeds into `ℚ≥0`. -/
instance instCountableValueGroupWithZeroOfIsNonarchimedeanLocalField :
    Countable (ValueGroupWithZero K) :=
  ((WithZeroMulInt.toNNRat_strictMono one_lt_two).comp
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).strictMono).injective.countable

/-- Inversion on a nonarchimedean local field tends to `0` at infinity. -/
theorem tendsto_inv_cocompact_nhds_zero : Tendsto (fun x : K ↦ x⁻¹) (cocompact K) (𝓝 0) := by
  refine fun s hs ↦ mem_map.2 ?_
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff s).1 hs
  have hγc := (IsNonarchimedeanLocalField.isCompact_closedBall K
    (γ : ValueGroupWithZero K)⁻¹).compl_mem_cocompact
  filter_upwards [hγc] with x hx
  refine hγ ?_
  rw [Set.mem_ofPred_eq, map_inv₀]
  exact inv_lt_of_inv_lt₀ (pos_iff_ne_zero.2 γ.ne_zero) (not_le.1 hx)

/- A nonarchimedean local field is totally disconnected, by
`TauCeti.instNonarchimedeanRingOfIsValuativeTopology`, Mathlib's
`NonarchimedeanAddGroup.instTotallySeparated` and `IsValuativeTopology.instT2Space`. -/
example : TotallyDisconnectedSpace K := inferInstance

end TauCeti
