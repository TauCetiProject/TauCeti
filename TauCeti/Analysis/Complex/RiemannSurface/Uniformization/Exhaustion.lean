/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Retraction.ClosedCover

/-!
# Exhaustions by retractions and by simply connected open sets

This file records two topological exhaustion interfaces.

* `TauCeti.SimplyConnectedExhaustion`: an increasing sequence of open, simply connected (hence
  preconnected) relatively compact sets with nonempty frontier, whose closures are nested strictly
  inside the next stage, covering the ambient space, together with a base point in the first stage.
* `TauCeti.RetractionExhaustion`: a compact exhaustion by closed stages, together with continuous
  retractions of the ambient space onto the stages fixing each stage pointwise, and a base point
  in the interior of the first stage.

Every compact subset of a `SimplyConnectedExhaustion` lies in a stage
(`SimplyConnectedExhaustion.exists_superset_of_isCompact`), the base point lies in every stage
(`SimplyConnectedExhaustion.basepoint_mem_stage`), and the ambient space is preconnected
(`SimplyConnectedExhaustion.preconnectedSpace`) and connected
(`SimplyConnectedExhaustion.connectedSpace`). Every stage of a `RetractionExhaustion` is
preconnected when the ambient space is preconnected (`RetractionExhaustion.isPreconnected_stage`)
and simply connected when the ambient space is simply connected
(`RetractionExhaustion.isSimplyConnected_stage`). In a noncompact space, the open interiors of the
closed stages of a compact exhaustion with closed stages are the stages of a
`SimplyConnectedExhaustion` once each interior is simply connected
(`CompactExhaustion.toSimplyConnectedExhaustion`); inward-homotopy data on the closed stages
supply that hypothesis (`RetractionExhaustion.toSimplyConnectedExhaustion_of_inwardFlow`).
A `RetractionExhaustion` can be assembled from compatible maps on locally finite closed families
covering the ambient space together with the stages
(`RetractionExhaustion.exists_of_locallyFinite_closed_cover`); its stages and base point are the
given ones, and each stage admits a retraction agreeing with the given maps on their pieces.

In a Hausdorff space, a retraction of the space onto a proper open subset with nonempty frontier is
impossible: by continuity such a retraction would fix every frontier point, which lies outside the
open set. For this reason retractions are stated for the closed compact stages `stage n`, while
the open exhaustion is formed by their interiors `interior (stage n)`.

## Main declarations

* `TauCeti.SimplyConnectedExhaustion`: an exhaustion by open, simply connected (hence preconnected)
  stages with a base point in the first stage.
* `TauCeti.SimplyConnectedExhaustion.isPreconnected_stage`: every stage of an exhaustion is
  preconnected.
* `TauCeti.SimplyConnectedExhaustion.exists_superset_of_isCompact`: every compact subset of the
  ambient space is contained in some stage.
* `TauCeti.SimplyConnectedExhaustion.basepoint_mem_stage`: the base point lies in every stage.
* `TauCeti.SimplyConnectedExhaustion.preconnectedSpace` and
  `TauCeti.SimplyConnectedExhaustion.connectedSpace`: the ambient space is preconnected and
  connected.
* `TauCeti.RetractionExhaustion`: a compact exhaustion by closed stages such that each stage admits
  a continuous retraction of the ambient space onto it.
* `TauCeti.RetractionExhaustion.isPreconnected_stage`: in a preconnected space, every stage of a
  retraction exhaustion is preconnected.
* `TauCeti.RetractionExhaustion.isSimplyConnected_stage`: in a simply connected space, every stage
  of a retraction exhaustion is simply connected.
* `CompactExhaustion.toSimplyConnectedExhaustion`: in a noncompact space, a compact exhaustion
  with closed stages and simply connected stage interiors gives a `SimplyConnectedExhaustion`.
* `TauCeti.RetractionExhaustion.toSimplyConnectedExhaustion_of_inwardFlow`: inward-homotopy data
  on the closed stages of a retraction exhaustion give the simply connected exhaustion by their
  interiors.
* `TauCeti.RetractionExhaustion.exists_of_locallyFinite_closed_cover`: a retraction exhaustion
  with prescribed closed stages and base point, whose stages admit retractions agreeing with
  compatible piece maps on locally finite closed families covering the ambient space.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6, Theorem 12 (pp. 8–10). Their surface exhaustion theorem exhausts a
  noncompact simply connected Riemann surface by compact simply connected bordered subsurfaces
  with nested interiors. `TauCeti.RetractionExhaustion` records the compact closed stages `L n`
  together with retractions of the ambient space onto them, and
  `TauCeti.SimplyConnectedExhaustion` records open simply connected stages, such as the interiors
  of the `L n`. The analytic construction of the bordered subsurfaces is not part of this file.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-- An exhaustion of a space by open simply connected subsets: an increasing sequence of open and
simply connected (hence preconnected) relatively compact sets with nonempty frontier, whose
closures are nested strictly inside the next stage and which cover the ambient space, together
with a base point in the first stage.

For instance, the stages can be the interiors of compact bordered subsurfaces of a surface. -/
@[ext]
structure SimplyConnectedExhaustion (X : Type*) [TopologicalSpace X] where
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
  /-- A distinguished point of the first stage. -/
  basepoint : X
  /-- The base point lies in the first stage. -/
  basepoint_mem : basepoint ∈ stage 0

namespace SimplyConnectedExhaustion

variable {X : Type*} [TopologicalSpace X] (E : SimplyConnectedExhaustion X)

/-- Every stage of an exhaustion is preconnected, since it is simply connected. -/
theorem isPreconnected_stage (n : ℕ) : IsPreconnected (E.stage n) :=
  (E.isSimplyConnected n).isPathConnected.isConnected.isPreconnected

/-- The stages of an exhaustion are monotone. -/
theorem stage_mono : Monotone E.stage :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (E.nested n)

/-- The base point lies in every stage. -/
theorem basepoint_mem_stage (n : ℕ) : E.basepoint ∈ E.stage n :=
  E.stage_mono (Nat.zero_le n) E.basepoint_mem

/-- Every compact subset of the ambient space is contained in some stage of an exhaustion. -/
theorem exists_superset_of_isCompact (K : Set X) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ E.stage n := by
  have hcover : K ⊆ ⋃ n : ℕ, E.stage n := fun x _ => Set.mem_iUnion.mpr (E.covering x)
  exact hK.elim_directed_cover E.stage E.isOpen hcover E.stage_mono.directed_le

/-- The ambient space of a simply connected exhaustion is preconnected: the preconnected stages
cover it and all contain the base point. -/
theorem preconnectedSpace (E : SimplyConnectedExhaustion X) : PreconnectedSpace X := by
  have hcover : (⋃ n, E.stage n) = univ := Set.iUnion_eq_univ_iff.mpr E.covering
  rw [preconnectedSpace_iff_univ, ← hcover]
  exact isPreconnected_iUnion
    ⟨E.basepoint, Set.mem_iInter.mpr E.basepoint_mem_stage⟩
    fun n => E.isPreconnected_stage n

/-- The ambient space of a simply connected exhaustion is connected. -/
theorem connectedSpace (E : SimplyConnectedExhaustion X) : ConnectedSpace X where
  toPreconnectedSpace := E.preconnectedSpace
  toNonempty := ⟨E.basepoint⟩

end SimplyConnectedExhaustion

end TauCeti

namespace CompactExhaustion

variable {X : Type*} [TopologicalSpace X]

/-- If the interior of every closed stage of a compact exhaustion is simply connected and a base
point lies in the interior of the first stage, the ambient space is preconnected: the interiors
cover the space and all contain the base point. -/
private theorem preconnectedSpace_of_isSimplyConnected_interior (K : CompactExhaustion X)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) : PreconnectedSpace X := by
  have hcover : (⋃ n, interior (K n)) = univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    exact Set.mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr hn⟩
  rw [preconnectedSpace_iff_univ, ← hcover]
  exact isPreconnected_iUnion
    ⟨x₀, Set.mem_iInter.mpr fun n => interior_mono (K.subset (Nat.zero_le n)) hx₀⟩
    fun n => (hInt n).isPathConnected.isConnected.isPreconnected

/-- The `SimplyConnectedExhaustion` of a noncompact space whose stages are the interiors
`interior (K n)` of a compact exhaustion `K` with closed stages, with base point `x₀ ∈ interior
(K 0)`. The hypothesis `hInt` says that every `interior (K n)` is simply connected. In a simply
connected ambient space, inward-homotopy data on the closed stages supply `hInt` through
`RetractionExhaustion.toSimplyConnectedExhaustion_of_inwardFlow`. -/
def toSimplyConnectedExhaustion [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) :
    TauCeti.SimplyConnectedExhaustion X where
  stage := fun n => interior (K n)
  isOpen := fun _ => isOpen_interior
  isSimplyConnected := hInt
  isCompact_closure := fun n => by
    have hsub : closure (interior (K n)) ⊆ K n := (hK n).closure_interior_subset
    exact (K.isCompact n).of_isClosed_subset isClosed_closure hsub
  frontier_nonempty := fun n => by
    -- In a preconnected space, an open set with compact closure cannot be the whole space.
    have hpre : PreconnectedSpace X := preconnectedSpace_of_isSimplyConnected_interior K hx₀ hInt
    refine (@nonempty_frontier_iff X _ hpre (interior (K n))).mpr
      ⟨⟨x₀, interior_mono (K.subset (Nat.zero_le n)) hx₀⟩, ?_⟩
    intro hUniv
    exact (K.isCompact n).ne_univ (interior_eq_univ.mp hUniv)
  nested := fun n => by
    have hsub : closure (interior (K n)) ⊆ K n := (hK n).closure_interior_subset
    exact hsub.trans (K.subset_interior_succ n)
  covering := fun x =>
    (K.exists_mem_nhds x).imp fun _ h => mem_interior_iff_mem_nhds.mpr h
  basepoint := x₀
  basepoint_mem := hx₀

@[simp]
theorem toSimplyConnectedExhaustion_stage [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) (n : ℕ) :
    (K.toSimplyConnectedExhaustion hK hx₀ hInt).stage n = interior (K n) :=
  (rfl)

@[simp]
theorem toSimplyConnectedExhaustion_basepoint [NoncompactSpace X] (K : CompactExhaustion X)
    (hK : ∀ n, IsClosed (K n)) {x₀ : X} (hx₀ : x₀ ∈ interior (K 0))
    (hInt : ∀ n, IsSimplyConnected (interior (K n))) :
    (K.toSimplyConnectedExhaustion hK hx₀ hInt).basepoint = x₀ :=
  (rfl)

end CompactExhaustion

namespace TauCeti

/-- A retraction exhaustion: a compact exhaustion by compact **closed** stages `stage n` such that
each stage admits a continuous retraction of the ambient space onto it fixing the stage pointwise,
and a base point in the interior of the first stage.

In the surface exhaustion theorem of Anghel–Stan (Theorem 12; see the module references), the
stages are the compact closed hulls `L n`; the open stages obtained from them are their interiors
`interior (stage n)` (see `CompactExhaustion.toSimplyConnectedExhaustion`). The base point lies in
the interior of the first stage, hence in the interior of every stage. -/
@[ext]
structure RetractionExhaustion (X : Type*) [TopologicalSpace X] where
  /-- The underlying compact exhaustion of the ambient space. -/
  exhaustion : CompactExhaustion X
  /-- Every stage is closed. -/
  isClosed : ∀ n, IsClosed (exhaustion n)
  /-- Each stage admits a continuous retraction of the ambient space onto it fixing the stage
  pointwise. -/
  exists_retract : ∀ n, ∃ r : C(X, exhaustion n), ∀ x : exhaustion n, r x = x
  /-- A distinguished point of the interior of the first stage. -/
  basepoint : X
  /-- The base point lies in the interior of the first stage. -/
  basepoint_mem : basepoint ∈ interior (exhaustion 0)

namespace RetractionExhaustion

variable {X : Type*} [TopologicalSpace X]

/-- The stages of a retraction exhaustion. -/
abbrev stage (E : RetractionExhaustion X) (n : ℕ) : Set X := E.exhaustion n

/-- In a preconnected space, every stage of a retraction exhaustion is preconnected, being a
retract of the ambient space. -/
theorem isPreconnected_stage [PreconnectedSpace X] (E : RetractionExhaustion X) (n : ℕ) :
    IsPreconnected (E.stage n) := by
  obtain ⟨r, hr⟩ := E.exists_retract n
  have hsurj : Function.Surjective r := fun x => ⟨x, hr x⟩
  exact isPreconnected_iff_preconnectedSpace.mpr
    (hsurj.denseRange.preconnectedSpace r.continuous)

/-- In a simply connected space, every stage of a retraction exhaustion is simply connected. -/
theorem isSimplyConnected_stage [SimplyConnectedSpace X] (E : RetractionExhaustion X) (n : ℕ) :
    IsSimplyConnected (E.stage n) := by
  obtain ⟨r, hr⟩ := E.exists_retract n
  let i : C(E.stage n, X) := ContinuousMap.subtypeVal (E.stage n)
  have h : r.comp i = ContinuousMap.id (E.stage n) := by
    ext x
    simpa only [ContinuousMap.comp_apply, ContinuousMap.id_apply, i,
      ContinuousMap.subtypeVal_apply] using congrArg Subtype.val (hr x)
  exact simplyConnectedSpace_of_leftInverse (i := i) (r := r) h

/-- The base point lies in the interior of every stage. -/
theorem basepoint_mem_interior (E : RetractionExhaustion X) (n : ℕ) :
    E.basepoint ∈ interior (E.stage n) :=
  interior_mono (E.exhaustion.subset (Nat.zero_le n)) E.basepoint_mem

/-- The simply connected exhaustion of a simply connected noncompact space by the open stages
`interior (E.stage n)`, given inward-homotopy data on the closed stages `E.stage n`. The data are
a homotopy `H n : I × ↥(E.stage n) → X` from the identity on `E.stage n` into
`interior (E.stage n)` which stays in `E.stage n` and preserves `interior (E.stage n)`. The base
point is `E.basepoint`. -/
def toSimplyConnectedExhaustion_of_inwardFlow [SimplyConnectedSpace X] [NoncompactSpace X]
    (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n)) (hHB : ∀ n p, H n p ∈ E.stage n)
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) :
    SimplyConnectedExhaustion X :=
  E.exhaustion.toSimplyConnectedExhaustion E.isClosed E.basepoint_mem fun n =>
    (ContinuousMap.HomotopyEquiv.isSimplyConnected_iff_of_weakDeformationRetraction
      (A := interior (E.stage n)) (B := E.stage n) interior_subset (hH n) (hHB n) (h₀ n)
      (h₁ n) (hHA n)).mpr (E.isSimplyConnected_stage n)

@[simp]
theorem toSimplyConnectedExhaustion_of_inwardFlow_stage [SimplyConnectedSpace X]
    [NoncompactSpace X] (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n)) (hHB : ∀ n p, H n p ∈ E.stage n)
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) (n : ℕ) :
    (E.toSimplyConnectedExhaustion_of_inwardFlow hH hHB h₀ h₁ hHA).stage n =
      interior (E.stage n) :=
  (rfl)

@[simp]
theorem toSimplyConnectedExhaustion_of_inwardFlow_basepoint [SimplyConnectedSpace X]
    [NoncompactSpace X] (E : RetractionExhaustion X) {H : ∀ n, I × ↥(E.stage n) → X}
    (hH : ∀ n, Continuous (H n)) (hHB : ∀ n p, H n p ∈ E.stage n)
    (h₀ : ∀ n x, H n (0, x) = x) (h₁ : ∀ n x, H n (1, x) ∈ interior (E.stage n))
    (hHA : ∀ n t (x : ↥(E.stage n)), (x : X) ∈ interior (E.stage n) →
      H n (t, x) ∈ interior (E.stage n)) :
    (E.toSimplyConnectedExhaustion_of_inwardFlow hH hHB h₀ h₁ hHA).basepoint = E.basepoint :=
  (rfl)

/-- **A retraction exhaustion from a locally finite closed cover.** Let `K` be a compact
exhaustion by closed stages, and for each stage `n` let `Z n i` be a locally finite closed family
which, together with `K n`, covers `X`. If each `Z n i` carries a continuous map `r n i` into
`K n` fixing `K n ∩ Z n i` pointwise and the maps agree on overlaps, then there is a
`RetractionExhaustion` with stages `K n` and base point `x₀`, together with retractions `ρ n`
of `X` onto `K n` fixing `K n` pointwise and agreeing with `r n i` on each `Z n i`. -/
theorem exists_of_locallyFinite_closed_cover (K : CompactExhaustion X)
    (hKclosed : ∀ n, IsClosed (K n))
    {ι : ℕ → Type*} (Z : ∀ n, ι n → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i)) (hfin : ∀ n, LocallyFinite (Z n))
    (hcover : ∀ n x, x ∈ K n ∨ ∃ i, x ∈ Z n i)
    (r : ∀ n i, C(Z n i, K n))
    (hrcompat : ∀ n i j (x : X) (hxi : x ∈ Z n i) (hxj : x ∈ Z n j),
      r n i ⟨x, hxi⟩ = r n j ⟨x, hxj⟩)
    (hr : ∀ n i (x : Z n i), (x : X) ∈ K n → (r n i x : X) = x)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K 0)) :
    ∃ (E : RetractionExhaustion X) (ρ : ∀ n, C(X, K n)),
      E.exhaustion = K ∧ E.basepoint = x₀ ∧
        (∀ n (x : K n), ρ n x = x) ∧ ∀ n i (x : Z n i), ρ n x = r n i x := by
  have hρ : ∀ n, ∃ ρ : C(X, K n), (∀ x : K n, ρ x = x) ∧
      ∀ i (x : Z n i), ρ x = r n i x := fun n =>
    (hKclosed n).exists_retraction_of_locallyFinite_closed_cover (Z n) (hZclosed n) (hfin n)
      (hcover n) (r n) (hrcompat n) (hr n)
  choose ρ hρL hρr using hρ
  exact ⟨⟨K, hKclosed, fun n => ⟨ρ n, hρL n⟩, x₀, hx₀⟩, ρ, rfl, rfl, hρL, hρr⟩

end RetractionExhaustion

end TauCeti

end
