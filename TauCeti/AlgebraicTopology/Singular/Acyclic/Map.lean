/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.Space
public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Acyclic maps

A continuous map `f : X → Y` is **acyclic** (`ContinuousMap.IsAcyclicMap`) if each of its
homotopy fibres `MappingPathFiber f y`, the space of pairs of a point `x` of `X` and a path from
`f x` to `y`, is an acyclic space: it is path-connected with the integral homology of a point.
Acyclic maps are the maps that the plus construction produces: they are surjective on fundamental
groups with perfect kernel (see `TauCeti.AlgebraicTopology.Singular.Acyclic.FundamentalGroup`), and
a map to a path-connected space is acyclic exactly when it induces isomorphisms in homology with
every local coefficient system of the target (see
`TauCeti.AlgebraicTopology.Singular.Acyclic.LocalCoefficients`).

This file proves the basic closure properties of acyclic maps.

* Weak homotopy equivalences are acyclic
  (`ContinuousMap.IsWeakHomotopyEquivalence.isAcyclicMap`); in particular homotopy equivalences
  and the identity are. The homotopy fibres of a weak homotopy equivalence are weakly equivalent
  to those of the identity, which are contractible.
* Acyclicity depends only on the homotopy class of the map
  (`ContinuousMap.Homotopic.isAcyclicMap_iff`), since homotopic maps have homotopy equivalent
  homotopy fibres.
* A map to a contractible space, such as a point, is acyclic exactly when its source is an
  acyclic space (`ContinuousMap.isAcyclicMap_iff_isAcyclicSpace`).
* Composites of acyclic maps are acyclic (`ContinuousMap.IsAcyclicMap.comp`). More precisely,
  precomposing with an acyclic map preserves and reflects acyclicity
  (`ContinuousMap.IsAcyclicMap.precomp_iff`).
* Acyclic maps induce isomorphisms on integral homology
  (`ContinuousMap.IsAcyclicMap.isIso_singularHomologyMap`). The converse fails: the inclusion of
  a point into the Poincaré homology sphere with a point removed is an integral homology
  isomorphism, but its homotopy fibre, the loop space, is not even path-connected.

The last two results rest on the comparison theorem for Serre fibrations: a Serre fibration whose
fibres are acyclic induces isomorphisms on integral homology
(`TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber`, in
`TauCeti.AlgebraicTopology.Singular.Fibration.Comparison`). For an acyclic map `f`
this applies to the endpoint fibration of the mapping-path replacement of `f`. For a composite
`g ∘ f`, replacing `f` by that endpoint fibration `e` does not change the homotopy fibres of
`g ∘ f` up to weak homotopy equivalence, and the map `hofib(g ∘ e, z) → hofib(g, z)` induced by
`e` is a Hurewicz fibration whose fibres are the homotopy fibres of `f`. It is therefore an
integral homology isomorphism, so its total space is acyclic exactly when its base `hofib(g, z)` is.

All spaces lie in a single universe `u`, and integral homology is taken with coefficients in
`ULift ℤ`, as for `TauCeti.IsAcyclicSpace`.

## Main definitions

* `ContinuousMap.IsAcyclicMap`: every homotopy fibre is an acyclic space.

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.isAcyclicMap`,
  `ContinuousMap.HomotopyEquiv.isAcyclicMap`, `ContinuousMap.isAcyclicMap_id`: weak homotopy
  equivalences, homotopy equivalences and the identity are acyclic.
* `ContinuousMap.Homotopic.isAcyclicMap_iff`: homotopy invariance.
* `ContinuousMap.isAcyclicMap_iff_isAcyclicSpace`: a map to a contractible space is acyclic exactly
  when its source is acyclic.
* `ContinuousMap.IsAcyclicMap.precomp_iff`, `ContinuousMap.IsAcyclicMap.comp`: precomposing with
  an acyclic map preserves and reflects acyclicity; composites of acyclic maps are acyclic.
* `ContinuousMap.IsWeakHomotopyEquivalence.isAcyclicMap_comp_iff`: postcomposing with a weak
  homotopy equivalence preserves and reflects acyclicity.
* `ContinuousMap.IsAcyclicMap.of_isHomotopyCartesian`,
  `ContinuousMap.isAcyclicMap_iff_of_isHomotopyCartesian`: acyclicity is invariant under homotopy
  base change along a map meeting every path component.
* `ContinuousMap.IsAcyclicMap.isIso_singularHomologyMap`: acyclic maps are integral homology
  isomorphisms.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4.
* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75.
-/

public section

open CategoryTheory AlgebraicTopology TauCeti

universe u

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
are weakly equivalent to those of the identity, which are contractible, hence acyclic. -/
theorem IsWeakHomotopyEquivalence.isAcyclicMap {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    f.IsAcyclicMap := fun y ↦
  (MappingPathFiber.isWeakHomotopyEquivalence_map (f' := .id Y) hf .id rfl
    (ContinuousMap.id_apply y)).isAcyclicSpace_iff.2 inferInstance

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

/-- **A map to a contractible space is acyclic exactly when its source is acyclic**: each of its
homotopy fibres is weakly equivalent to the source. -/
theorem isAcyclicMap_iff_isAcyclicSpace [ContractibleSpace Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ IsAcyclicSpace X := by
  -- The map `c : Y → Unit` is a weak homotopy equivalence, so the homotopy fibres of `f` are weakly
  -- equivalent to those of `c ∘ f`, which are `X` because `Unit` is a point.
  let c := (ContractibleSpace.hequiv_unit Y).some
  have key (y : Y) : IsAcyclicSpace (MappingPathFiber f y) ↔ IsAcyclicSpace X :=
    (MappingPathFiber.isWeakHomotopyEquivalence_map .id c.isWeakHomotopyEquivalence
      (ContinuousMap.comp_id (c.toFun.comp f)).symm rfl).isAcyclicSpace_iff.trans
      (MappingPathFiber.projHomeomorph _ _).toHomotopyEquiv.isAcyclicSpace_iff
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact ⟨fun hf ↦ (key y).1 (hf y), fun hX y ↦ (key y).2 hX⟩

/-- **Precomposing with an acyclic map preserves and reflects acyclicity.** If `f` is acyclic,
then `g ∘ f` is acyclic exactly when `g` is. -/
theorem IsAcyclicMap.precomp_iff {f : C(X, Y)} {g : C(Y, Z)} (hf : f.IsAcyclicMap) :
    (g.comp f).IsAcyclicMap ↔ g.IsAcyclicMap := by
  refine forall_congr' fun z ↦ ?_
  -- Replacing `f` by its endpoint fibration `e` changes the homotopy fibre of `g ∘ f` only up to
  -- weak homotopy equivalence.
  let e := MappingPathSpace.endpoint f
  have hgf : g.comp f = (g.comp e).comp (MappingPathSpace.incl f) := by
    rw [ContinuousMap.comp_assoc, MappingPathSpace.endpoint_comp_incl]
  rw [(MappingPathFiber.isWeakHomotopyEquivalence_map
    (MappingPathSpace.isWeakHomotopyEquivalence_incl f) .id ((ContinuousMap.id_comp _).trans hgf)
    (ContinuousMap.id_apply z)).isAcyclicSpace_iff]
  -- The map `hofib(g ∘ e, z) → hofib(g, z)` induced by `e` is a fibration whose fibres are the
  -- homotopy fibres of `f`, so it is an integral homology isomorphism.
  have hm := MappingPathFiber.isHurewiczFibration_map.{0} z g
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f)
  refine ContinuousMap.isAcyclicSpace_iff_of_isIso_singularHomologyMap _
    (TauCeti.TopCat.isIso_singularHomologyMap_of_isAcyclicSpace_fiber hm.mem_serreFibrations
      fun w ↦ ?_)
  have := hf.isAcyclicSpace_fiber_endpoint (MappingPathFiber.proj g z w)
  exact (MappingPathFiber.mapFiberHomeomorph e w).symm.toHomotopyEquiv.isAcyclicSpace

/-- **Composites of acyclic maps are acyclic.** -/
theorem IsAcyclicMap.comp {f : C(X, Y)} {g : C(Y, Z)} (hg : g.IsAcyclicMap) (hf : f.IsAcyclicMap) :
    (g.comp f).IsAcyclicMap :=
  hf.precomp_iff.2 hg

/-- **Postcomposing with a weak homotopy equivalence preserves and reflects acyclicity.** -/
theorem IsWeakHomotopyEquivalence.isAcyclicMap_comp_iff {f : C(X, Y)} {g : C(Y, Z)}
    (hg : g.IsWeakHomotopyEquivalence) : (g.comp f).IsAcyclicMap ↔ f.IsAcyclicMap :=
  -- The homotopy fibre of `f` over `y` is weakly equivalent to that of `g ∘ f` over `g y`.
  ⟨fun h y ↦ (MappingPathFiber.isWeakHomotopyEquivalence_map .id hg
    (ContinuousMap.comp_id (g.comp f)).symm rfl).isAcyclicSpace_iff.2 (h (g y)),
    hg.isAcyclicMap.comp⟩

/-- **Homotopy base change preserves acyclicity**: in a homotopy-cartesian square, the map opposite
to an acyclic map is acyclic. -/
theorem IsAcyclicMap.of_isHomotopyCartesian {E E' B B' : Type u} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}
    {α : C(E', E)} {h : C(B', B)} {hcomm : p.comp α = h.comp p'}
    (hc : TauCeti.IsHomotopyCartesian hcomm) (hp : p.IsAcyclicMap) : p'.IsAcyclicMap := fun b ↦
  -- The homotopy fibre of `p'` over `b` is weakly equivalent to that of `p` over `h b`.
  ((TauCeti.isHomotopyCartesian_iff_forall_mappingPathFiber hcomm).1 hc b).isAcyclicSpace_iff.2
    (hp (h b))

/-- **Homotopy base change along a map meeting every path component preserves and reflects
acyclicity.** -/
theorem isAcyclicMap_iff_of_isHomotopyCartesian {E E' B B' : Type u} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}
    {α : C(E', E)} {h : C(B', B)} {hcomm : p.comp α = h.comp p'}
    (hc : TauCeti.IsHomotopyCartesian hcomm) (hh : ∀ b, ∃ b', Joined (h b') b) :
    p'.IsAcyclicMap ↔ p.IsAcyclicMap := by
  refine ⟨fun hp' b ↦ ?_, .of_isHomotopyCartesian hc⟩
  obtain ⟨b', ⟨ω⟩⟩ := hh b
  exact (MappingPathFiber.isWeakHomotopyEquivalence_transport p ω).isAcyclicSpace_iff.1
    (((TauCeti.isHomotopyCartesian_iff_forall_mappingPathFiber hcomm).1 hc b').isAcyclicSpace_iff.1
      (hp' b'))

end ContinuousMap
