/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.Space
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.Topology.Homotopy.HurewiczFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.Homotopy
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Acyclic maps

A continuous map `f : X → Y` is **acyclic** (`ContinuousMap.IsAcyclicMap`) if each of its
homotopy fibres `MappingPathFiber f y`, the space of pairs of a point `x` of `X` and a path from
`f x` to `y`, is an acyclic space: it is path-connected with the integral homology of a point.
Acyclic maps are the maps that the plus construction produces: they are surjective on fundamental
groups with perfect kernel, and between connected spaces of CW type they are exactly the maps
inducing isomorphisms in homology with every local coefficient system of the target.

This file proves the basic closure properties of acyclic maps.

* Weak homotopy equivalences are acyclic
  (`ContinuousMap.IsWeakHomotopyEquivalence.isAcyclicMap`); in particular homotopy equivalences
  and the identity are. The homotopy fibres of a weak homotopy equivalence are the fibres of its
  endpoint fibration, which is again a weak homotopy equivalence, so they are weakly contractible.
* Acyclicity depends only on the homotopy class of the map
  (`ContinuousMap.Homotopic.isAcyclicMap_iff`), since homotopic maps have homotopy equivalent
  homotopy fibres.
* A map to a point is acyclic exactly when its source is an acyclic space
  (`ContinuousMap.isAcyclicMap_iff_isAcyclicSpace`).
* Composites of acyclic maps are acyclic (`ContinuousMap.IsAcyclicMap.comp`).
* Acyclic maps induce isomorphisms on integral homology
  (`ContinuousMap.IsAcyclicMap.isIso_singularHomologyMap`). The converse fails: the inclusion of
  a point into the Poincaré homology sphere with a point removed is an integral homology
  isomorphism, but its homotopy fibre, the loop space, is not even path-connected.

The last two results rest on the comparison theorem for Serre fibrations: a Serre fibration whose
fibres are acyclic induces isomorphisms on integral homology
(`TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber`). For an acyclic map `f`
this applies to the endpoint fibration of the mapping-path replacement of `f`. For a composite
`g ∘ f`, replacing `f` by that endpoint fibration `e` does not change the homotopy fibres of
`g ∘ f` up to weak homotopy equivalence, and the map `hofib(g ∘ e, z) → hofib(g, z)` induced by
`e` is a Hurewicz fibration whose fibres are the homotopy fibres of `f`. Its base `hofib(g, z)` is
acyclic, hence so is its total space.

All spaces lie in a single universe `u`, and integral homology is taken with coefficients in
`ULift ℤ`, as for `TauCeti.IsAcyclicSpace`.

## Main definitions

* `ContinuousMap.IsAcyclicMap`: every homotopy fibre is an acyclic space.

## Main results

* `TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber`: a Serre fibration with
  acyclic fibres is an integral homology isomorphism.
* `ContinuousMap.IsWeakHomotopyEquivalence.isAcyclicMap`,
  `ContinuousMap.HomotopyEquiv.isAcyclicMap`, `ContinuousMap.isAcyclicMap_id`: weak homotopy
  equivalences, homotopy equivalences and the identity are acyclic.
* `ContinuousMap.Homotopic.isAcyclicMap_iff`: homotopy invariance.
* `ContinuousMap.isAcyclicMap_iff_isAcyclicSpace`: a map to a point is acyclic exactly when its
  source is acyclic.
* `ContinuousMap.IsAcyclicMap.comp`: composites of acyclic maps are acyclic.
* `ContinuousMap.IsAcyclicMap.isIso_singularHomologyMap`: acyclic maps are integral homology
  isomorphisms.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.
* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75.
-/

public section

open CategoryTheory AlgebraicTopology TauCeti

universe u

namespace TauCeti.TopCat

/-- **A Serre fibration with acyclic fibres is an integral homology isomorphism.** If every fibre
of a Serre fibration `p : E ⟶ B` is an acyclic space, then `p` induces isomorphisms on integral
singular homology in every degree. -/
theorem isIso_singularHomologyMap_of_isAcyclicSpace_fiber {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : serreFibrations p) (hfib : ∀ b, IsAcyclicSpace (p.fiber b)) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map p) :=
  isIso_singularHomologyMap_of_isZero_fiber hp (ULift.{u} ℤ) n
    (fun b ↦ (hfib b).toPathConnectedSpace) fun b q hq _ ↦ by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      exact (hfib b).isZero_singularHomology q

end TauCeti.TopCat

namespace ContinuousMap

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map is **acyclic** if each of its homotopy fibres `MappingPathFiber f y` is an
acyclic space: path-connected, with the integral homology of a point. -/
def IsAcyclicMap (f : C(X, Y)) : Prop :=
  ∀ y : Y, IsAcyclicSpace (MappingPathFiber f y)

theorem isAcyclicMap_iff {f : C(X, Y)} :
    f.IsAcyclicMap ↔ ∀ y : Y, IsAcyclicSpace (MappingPathFiber f y) :=
  Iff.rfl

/-- The homotopy fibres of an acyclic map are acyclic spaces. -/
theorem IsAcyclicMap.isAcyclicSpace {f : C(X, Y)} (hf : f.IsAcyclicMap) (y : Y) :
    IsAcyclicSpace (MappingPathFiber f y) :=
  hf y

/-- The homotopy fibres of `f` are the fibres of the endpoint fibration of its mapping-path
replacement, so these are acyclic when `f` is. -/
private theorem IsAcyclicMap.isAcyclicSpace_fiber_endpoint {f : C(X, Y)} (hf : f.IsAcyclicMap)
    (y : Y) : IsAcyclicSpace {p // MappingPathSpace.endpoint f p = y} :=
  have := hf y
  (MappingPathFiber.endpointHomeomorph f y).toHomotopyEquiv.isAcyclicSpace

/-- **Acyclic maps are integral homology isomorphisms.** The converse fails without conditions on
fundamental groups. -/
theorem IsAcyclicMap.isIso_singularHomologyMap {f : C(X, Y)} (hf : f.IsAcyclicMap) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  -- `f` is the constant-path inclusion, a homotopy equivalence, followed by the endpoint
  -- fibration, whose fibres are the homotopy fibres of `f`.
  have := (MappingPathSpace.isWeakHomotopyEquivalence_incl f).isIso_singularHomologyMap
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n
  have := TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber
    (p := TopCat.ofHom (MappingPathSpace.endpoint f))
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
    hf.isAcyclicSpace_fiber_endpoint n
  rw [← MappingPathSpace.endpoint_comp_incl f, TopCat.ofHom_comp, Functor.map_comp]
  infer_instance

/-- **Weak homotopy equivalences are acyclic.** The homotopy fibres of a weak homotopy equivalence
are weakly contractible, hence acyclic. -/
theorem IsWeakHomotopyEquivalence.isAcyclicMap {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    f.IsAcyclicMap := by
  intro y
  -- The endpoint fibration of `f` is a weak homotopy equivalence over `Y`, so its fibre over `y`
  -- is weakly equivalent to a point.
  have he : (MappingPathSpace.endpoint f).IsWeakHomotopyEquivalence :=
    (MappingPathSpace.isWeakHomotopyEquivalence_incl f).of_precomp
      (by rwa [MappingPathSpace.endpoint_comp_incl])
  have hfib := ((MappingPathSpace.isHurewiczFibration_endpoint.{0} f
    ).isWeakHomotopyEquivalence_iff_forall_fiberMap isHurewiczFibration_id.{0}
      (ContinuousMap.id_comp _)).1 he y
  have : Subsingleton {y' : Y // ContinuousMap.id Y y' = y} :=
    ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  have : Nonempty {y' : Y // ContinuousMap.id Y y' = y} := ⟨⟨y, rfl⟩⟩
  have := hfib.isAcyclicSpace_iff.2 inferInstance
  exact (MappingPathFiber.endpointHomeomorph f y).symm.toHomotopyEquiv.isAcyclicSpace

/-- **Homotopy equivalences are acyclic.** -/
theorem HomotopyEquiv.isAcyclicMap (e : X ≃ₕ Y) : e.toFun.IsAcyclicMap :=
  e.isWeakHomotopyEquivalence.isAcyclicMap

/-- **The identity is acyclic.** -/
theorem isAcyclicMap_id : (ContinuousMap.id X).IsAcyclicMap :=
  IsWeakHomotopyEquivalence.id.isAcyclicMap

/-- **Acyclicity is invariant under homotopy**: homotopic maps have homotopy equivalent homotopy
fibres. -/
theorem Homotopic.isAcyclicMap_iff {f g : C(X, Y)} (h : f.Homotopic g) :
    f.IsAcyclicMap ↔ g.IsAcyclicMap :=
  forall_congr' fun y ↦ (h.some.mappingPathFiberHomotopyEquiv y).isAcyclicSpace_iff

/-- **A map to a point is acyclic exactly when its source is acyclic**: its homotopy fibre is the
source. -/
theorem isAcyclicMap_iff_isAcyclicSpace [Unique Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ IsAcyclicSpace X :=
  ⟨fun hf ↦ have := hf default
    (MappingPathFiber.projHomeomorph f default).toHomotopyEquiv.isAcyclicSpace, fun _ y ↦
    (MappingPathFiber.projHomeomorph f y).symm.toHomotopyEquiv.isAcyclicSpace⟩

/-- **Composites of acyclic maps are acyclic.** -/
theorem IsAcyclicMap.comp {f : C(X, Y)} {g : C(Y, Z)} (hg : g.IsAcyclicMap) (hf : f.IsAcyclicMap) :
    (g.comp f).IsAcyclicMap := by
  intro z
  -- Replacing `f` by its endpoint fibration `e` changes the homotopy fibre of `g ∘ f` only up to
  -- weak homotopy equivalence.
  let e := MappingPathSpace.endpoint f
  have hgf : g.comp f = (g.comp e).comp (MappingPathSpace.incl f) := by
    rw [ContinuousMap.comp_assoc, MappingPathSpace.endpoint_comp_incl]
  rw [(MappingPathFiber.isWeakHomotopyEquivalence_map
    (MappingPathSpace.isWeakHomotopyEquivalence_incl f) hgf z).isAcyclicSpace_iff]
  -- The map `hofib(g ∘ e, z) → hofib(g, z)` induced by `e` is a fibration whose fibres are the
  -- homotopy fibres of `f`, and its base is acyclic.
  have hm := MappingPathFiber.isHurewiczFibration_map.{0} z g
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f)
  have := hg z
  refine (isAcyclicSpace_iff_of_isIso_singularHomologyMap _
    (TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber hm.mem_serreFibrations
      fun w ↦ ?_)).2 inferInstance
  have := hf.isAcyclicSpace_fiber_endpoint (MappingPathFiber.proj g z w)
  exact (MappingPathFiber.mapFiberHomeomorph e g w).symm.toHomotopyEquiv.isAcyclicSpace

end ContinuousMap
