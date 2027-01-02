/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Continuous.Coinduced
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.RepresentationTheory.Continuous.LpKoopman.ContinuousInvariants

/-!
# Functions on a compact group invariant under a subgroup

Let `G` be a compact group, `H` a subgroup of `G` and `E` a normed space. This file describes the
space `Lᵖ(G, E)^H` of left `H`-invariant functions in `Lᵖ(G, E)`, for the normalized Haar measure,
as the invariants of the restriction to `H` of the left regular representation
`MeasureTheory.Measure.leftRegular`. The main result is that the continuous left `H`-invariant
functions are dense in it, for `1 ≤ p < ∞` and `E` complete. The subgroup `H` need not be closed.
This is the case of left multiplication of
`TauCeti.closure_toLp_image_eq_invariants_restrict_lpKoopman`, which is about a continuous action on
a compact space.

The space `C(G, E)^H` of continuous left `H`-invariant functions is Mathlib's
`ContRepresentation.coindV`, for the trivial representation of `H` on `E` and the inclusion of `H`
in `G`.

For `p = 2` and scalar values, `MeasureTheory.Measure.leftRegular` is `TauCeti.leftRegularLp`
(`TauCeti.leftRegularLp_eq_leftRegular`).

## Main definitions

* `TauCeti.invariantsToLp`: the map from `C(G, E)^H` to `Lᵖ(G, E)^H`.

## Main results

* `TauCeti.mem_invariants_restrict_leftRegularLp_iff`: an element `v` of `L²(G)` lies in `L²(G)^H`
  if and only if, for every `h ∈ H`, `v (h * x) = v x` for almost every `x`. The criterion for
  `Lᵖ(G, E)` is `MeasureTheory.Measure.mem_invariants_restrict_leftRegular_iff`.
* `TauCeti.denseRange_invariantsToLp`: the image of `C(G, E)^H` is dense in `Lᵖ(G, E)^H`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- An element of `L²(G)` is fixed by left translation by a subgroup `H` if and only if it is almost
everywhere invariant under left multiplication by each element of `H`. -/
theorem mem_invariants_restrict_leftRegularLp_iff {𝕜 : Type*} [RCLike 𝕜] (H : Subgroup G)
    (v : Lp 𝕜 2 (haarProb G)) :
    v ∈ ((leftRegularLp 𝕜 G).restrict H.subtype).invariants ↔
      ∀ h : H, (fun x ↦ v ((h : G) * x)) =ᵐ[haarProb G] v := by
  rw [leftRegularLp_eq_leftRegular]
  exact (haarProb G).mem_invariants_restrict_leftRegular_iff 2 H.subtype

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [SecondCountableTopologyEither G E] (p : ℝ≥0∞) [Fact (1 ≤ p)]

variable (H : Subgroup G)

variable (𝕜 E) in
/-- The map from the space `C(G, E)^H` of continuous left `H`-invariant functions to
`Lᵖ(G, E)^H`. -/
noncomputable def invariantsToLp :
    (ContRepresentation.trivial 𝕜 H E).coindV (ContinuousMonoidHom.subgroupSubtype H) →L[𝕜]
      (((haarProb G).leftRegular 𝕜 E p).restrict H.subtype).invariants :=
  ((ContinuousMap.toLp p (haarProb G) 𝕜).comp (Submodule.subtypeL _)).codRestrict _ fun f ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact (haarProb G).toLp_mem_invariants_restrict_leftRegular p H.subtype _
      ((ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff H _).mp f.property)

/-- As an element of `Lᵖ(G, E)`, the image of `f` is the class of `f`. -/
@[simp]
theorem coe_invariantsToLp
    (f : (ContRepresentation.trivial 𝕜 H E).coindV (ContinuousMonoidHom.subgroupSubtype H)) :
    (invariantsToLp 𝕜 E p H f : Lp E p (haarProb G)) =
      ContinuousMap.toLp p (haarProb G) 𝕜 f := by
  rw [invariantsToLp, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

variable (𝕜 E) {p} in
/-- **The continuous left `H`-invariant functions are dense in `Lᵖ(G, E)^H`**, for every subgroup
`H` of the compact group `G`, every Banach space `E` and `1 ≤ p < ∞`. -/
theorem denseRange_invariantsToLp [NormedSpace ℝ E] [CompleteSpace E] (hp : p ≠ ∞) :
    DenseRange (invariantsToLp 𝕜 E p H) := by
  -- The closed subgroup `H.topologicalClosure` of the compact group `G` is compact.
  have : CompactSpace H.topologicalClosure :=
    isCompact_iff_compactSpace.mp H.isClosed_topologicalClosure.isCompact
  rintro ⟨v, hv⟩
  refine closure_subtype.mpr ?_
  rw [← SetLike.mem_coe, Measure.leftRegular_eq_lpKoopman,
    ← closure_toLp_image_eq_invariants_restrict_lpKoopman H hp] at hv
  refine closure_mono ?_ hv
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, mem_range_self ⟨f, (ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff H f).mpr
    hf⟩, coe_invariantsToLp p H _⟩

end TauCeti
