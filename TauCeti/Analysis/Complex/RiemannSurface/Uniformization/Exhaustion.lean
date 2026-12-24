/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible

/-!
# Exhaustions by retracts and the topological A3 exhaustion interface

The bordered-surface exhaustion A3 produces, for every stage `n`, a compact closed domain `L n`
in the ambient manifold together with a continuous retraction of the whole manifold onto `L n`.
This file records the topological core of that construction:

* `TauCeti.A3Exhaustion`: the open-stage topological exhaustion matching the intended
  bordered-disc exhaustion (open, simply connected stages with compact closure, nonempty frontier,
  strict nesting, coverage and a base point);
* `TauCeti.A3RetractionExhaustion`: the Anghel–Stan output shape, with **closed compact** stages
  `L n` and retractions of the ambient space onto `L n` fixing `L n`, stored on top of Mathlib's
  `CompactExhaustion`;
* `TauCeti.A3RetractionExhaustion.isPreconnected`: in a preconnected space, every closed stage of
  a retraction exhaustion is preconnected, being a retract of the ambient space;
* `TauCeti.A3RetractionExhaustion.isSimplyConnected_stage`: in a simply connected space, every
  closed stage of a retraction exhaustion is simply connected, using
  `TauCeti.simplyConnectedSpace_of_leftInverse`;
* `TauCeti.A3RetractionExhaustion.toA3Exhaustion`: passing to the open stages `interior (L n)` in
  a simply connected noncompact space requires one explicit bridge hypothesis on the interiors:
  simple connectivity of the interior from simple connectivity of the closed stage. Preconnectedness
  of the stages is automatic from simple connectivity.

In a Hausdorff space, a retraction of the space onto a proper open subset with nonempty frontier is
impossible: by continuity such a retraction would fix every frontier point, which lies outside the
open set. For this reason retractions are stated for the closed compact filled hulls `L n`, while
the open analytic stages are their interiors `interior (L n)`.

## Main declarations

* `TauCeti.A3Exhaustion`: a compactly bounded exhaustion by open, simply connected (hence
  preconnected) stages, with a base point in the first stage.
* `TauCeti.A3Exhaustion.exists_superset_of_isCompact`: every compact subset of the ambient
  space is contained in some stage (a consumer of the exhaustion contract).
* `TauCeti.A3RetractionExhaustion`: a compact exhaustion by closed stages together with
  retractions of the ambient space onto the stages.
* `TauCeti.A3RetractionExhaustion.isPreconnected`: in a preconnected space, every stage of a
  retraction exhaustion is preconnected.
* `TauCeti.A3RetractionExhaustion.toA3Exhaustion`: a retraction exhaustion in a simply connected
  noncompact space, together with the interior simple-connectivity bridge, gives an
  `A3Exhaustion`.
-/

public section

open Set Topology

namespace TauCeti

/-- A topological A3 exhaustion: an increasing sequence of open and simply connected (hence
preconnected) relatively compact domains, with nonempty frontier, whose closures are nested
strictly inside the next stage and which covers the ambient space, together with a base point in
the first stage.

This is the topological core of a bordered-disc exhaustion used by the Green-function construction;
analytic boundary regularity and local-barrier conditions are supplied separately. -/
structure A3Exhaustion (X : Type*) [TopologicalSpace X] where
  /-- The exhausting domains. -/
  stage : ℕ → Set X
  /-- Every stage is open. -/
  isOpen : ∀ n, IsOpen (stage n)
  /-- Every stage is simply connected. -/
  isSimplyConnected : ∀ n, IsSimplyConnected (stage n)
  /-- The closure of every stage is compact. -/
  isCompact_closure : ∀ n, IsCompact (closure (stage n))
  /-- Every stage has nonempty frontier. -/
  frontier_nonempty : ∀ n, (frontier (stage n)).Nonempty
  /-- The closures are nested strictly inside the next stage. -/
  nested : ∀ n, closure (stage n) ⊆ stage (n + 1)
  /-- The stages cover the ambient space. -/
  covering : ∀ x : X, ∃ n, x ∈ stage n
  /-- The base point where the Green embeddings are normalized. -/
  basepoint : X
  /-- The base point lies in the first stage. -/
  basepoint_mem : basepoint ∈ stage 0

namespace A3Exhaustion

variable {X : Type*} [TopologicalSpace X] (E : A3Exhaustion X)

/-- Every stage of an exhaustion is preconnected, since it is simply connected. -/
theorem isPreconnected (n : ℕ) : IsPreconnected (E.stage n) :=
  (E.isSimplyConnected n).isPathConnected.isConnected.isPreconnected

/-- The stages of an exhaustion are monotone. -/
theorem stage_mono : Monotone E.stage :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (E.nested n)

/-- Every compact subset of the ambient space is contained in some stage of an exhaustion. -/
theorem exists_superset_of_isCompact (K : Set X) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ E.stage n := by
  have hcover : K ⊆ ⋃ n : ℕ, E.stage n := fun x _ => Set.mem_iUnion.mpr (E.covering x)
  exact hK.elim_directed_cover E.stage E.isOpen hcover E.stage_mono.directed_le

end A3Exhaustion

/-- The Anghel–Stan retraction exhaustion: a compact exhaustion by compact **closed** domains
`stage n` with a continuous retraction of the ambient space onto each stage fixing the stage
pointwise.

The stages are the compact filled hulls `L n`; the open stages used by the analytic bordered-disc
exhaustion are their interiors `interior (stage n)` (see `toA3Exhaustion`). The base point lies in
the interior of the first stage, hence in the interior of every stage. -/
structure A3RetractionExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The underlying compact exhaustion of the ambient space. -/
  exhaustion : CompactExhaustion X
  /-- Every stage is closed. -/
  isClosed : ∀ n, IsClosed (exhaustion n)
  /-- A continuous retraction of the ambient space onto the `n`-th stage. -/
  retract : ∀ n, C(X, exhaustion n)
  /-- Each retraction fixes its stage pointwise. -/
  retract_apply : ∀ n (x : exhaustion n), retract n x = x
  /-- The base point where the Green embeddings are normalized. -/
  basepoint : X
  /-- The base point lies in the interior of the first stage. -/
  basepoint_mem : basepoint ∈ interior (exhaustion 0)

namespace A3RetractionExhaustion

variable {X : Type*} [TopologicalSpace X]

attribute [simp] retract_apply

/-- The stages of a retraction exhaustion. -/
abbrev stage (E : A3RetractionExhaustion X) (n : ℕ) : Set X := E.exhaustion n

/-- In a preconnected space, every stage of a retraction exhaustion is preconnected, being a
retract of the ambient space. -/
theorem isPreconnected [PreconnectedSpace X] (E : A3RetractionExhaustion X) (n : ℕ) :
    IsPreconnected (E.stage n) := by
  have hsurj : Function.Surjective (E.retract n) := fun x => ⟨x, E.retract_apply n x⟩
  refine isPreconnected_iff_preconnectedSpace.mpr ⟨?_⟩
  rw [← hsurj.range_eq]
  exact isPreconnected_range (E.retract n).continuous

/-- In a simply connected space, every stage of a retraction exhaustion is simply connected. -/
theorem isSimplyConnected_stage [SimplyConnectedSpace X] (E : A3RetractionExhaustion X) (n : ℕ) :
    IsSimplyConnected (E.stage n) := by
  let i : C(E.stage n, X) := ContinuousMap.subtypeVal (E.stage n)
  have h : (E.retract n).comp i = ContinuousMap.id (E.stage n) := by
    ext x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.id_apply, i,
      ContinuousMap.subtypeVal_apply] using congrArg Subtype.val (E.retract_apply n x)
  exact simplyConnectedSpace_of_leftInverse (i := i) (r := E.retract n) h

/-- The base point lies in the interior of every stage. -/
theorem basepoint_mem_interior (E : A3RetractionExhaustion X) (n : ℕ) :
    E.basepoint ∈ interior (E.stage n) :=
  interior_mono (E.exhaustion.subset (Nat.zero_le n)) E.basepoint_mem

/-- Passing from a closed-stage retraction exhaustion to the open-stage topological A3 exhaustion
in a simply connected noncompact ambient space. The open stages are `interior (E.stage n)`. Each
closed stage is simply connected because the ambient space is (`isSimplyConnected_stage`); the
simple connectivity of each open stage then comes from the bridge hypothesis `hIntSimplyConnected`,
the only data not supplied by the closed stages, and nonempty frontiers rest on the noncompactness
of the ambient space. Openness, compactness of closures, strict nestedness and coverage are
inherited from `E` and its `CompactExhaustion`, and the base point is that of `E`. -/
def toA3Exhaustion [SimplyConnectedSpace X] [NoncompactSpace X]
    (E : A3RetractionExhaustion X)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) : A3Exhaustion X where
  stage := fun n => interior (E.stage n)
  isOpen := fun _ => isOpen_interior
  isSimplyConnected := fun n => hIntSimplyConnected n (E.isSimplyConnected_stage n)
  isCompact_closure := fun n => by
    have hsub : closure (interior (E.stage n)) ⊆ E.stage n :=
      (E.isClosed n).closure_interior_subset
    exact (E.exhaustion.isCompact n).of_isClosed_subset isClosed_closure hsub
  frontier_nonempty := fun n => by
    refine nonempty_frontier_iff.mpr ⟨⟨E.basepoint, E.basepoint_mem_interior n⟩, ?_⟩
    intro hUniv
    exact (E.exhaustion.isCompact n).ne_univ (interior_eq_univ.mp hUniv)
  nested := fun n => by
    have hsub : closure (interior (E.stage n)) ⊆ E.stage n :=
      (E.isClosed n).closure_interior_subset
    exact hsub.trans (E.exhaustion.subset_interior_succ n)
  covering := fun x =>
    (E.exhaustion.exists_mem_nhds x).imp fun _ h => mem_interior_iff_mem_nhds.mpr h
  basepoint := E.basepoint
  basepoint_mem := E.basepoint_mem

@[simp]
theorem toA3Exhaustion_stage [SimplyConnectedSpace X] [NoncompactSpace X]
    (E : A3RetractionExhaustion X)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) (n : ℕ) :
    (E.toA3Exhaustion hIntSimplyConnected).stage n = interior (E.stage n) :=
  (rfl)

@[simp]
theorem toA3Exhaustion_basepoint [SimplyConnectedSpace X] [NoncompactSpace X]
    (E : A3RetractionExhaustion X)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (E.stage n) →
      IsSimplyConnected (interior (E.stage n))) :
    (E.toA3Exhaustion hIntSimplyConnected).basepoint = E.basepoint :=
  (rfl)

end A3RetractionExhaustion

end TauCeti
