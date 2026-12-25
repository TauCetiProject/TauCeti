/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Incompressible embeddings

An embedding of a surface in a 3-manifold is incompressible when it is injective on the
fundamental group.  This file records the dimension-independent topological core of that
condition.  The embedding and π₁-injectivity conditions are stated independently of surface and
manifold hypotheses so that this API can be reused in their presence.

The main predicate `IsIncompressible` combines a topological embedding with injectivity of the
fundamental-group map at every basepoint.  A continuous retraction supplies both properties, and
the product inclusion `x ↦ (x, y₀)` is the basic example.

A continuous retraction also makes a simply connected space's retract simply connected
(`simplyConnectedSpace_of_leftInverse`); more generally, it suffices that the composite of the
inclusion and the retraction is homotopic to the identity. In that case the inclusion is injective
on fundamental groups (`fundamentalGroup_map_injective_of_homotopyRetract`) and the retract is
simply connected (`simplyConnectedSpace_of_homotopyRetract`).

The definition follows the standard usage in 3-manifold topology; see A. Hatcher,
*Algebraic Topology*, §1.2, and W. Jaco, *Lectures on Three-Manifold Topology*, Chapter II.
-/

public section

namespace TauCeti

open Topology

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

/-- A continuous map is incompressible when it is a topological embedding and induces an injective
map on fundamental groups at every basepoint.  The separate embedding conjunct is intentional:
π₁-injectivity alone does not prevent a map from identifying points. -/
def IsIncompressible (f : C(S, M)) : Prop :=
  IsEmbedding f ∧ ∀ s : S, Function.Injective (FundamentalGroup.map f s)

/-- The defining embedding and fundamental-group injectivity conditions for an incompressible
map. -/
theorem isIncompressible_iff {f : C(S, M)} :
    IsIncompressible f ↔
      IsEmbedding f ∧ ∀ s : S, Function.Injective (FundamentalGroup.map f s) :=
  Iff.rfl

namespace IsIncompressible

variable {f : C(S, M)}

/-- The embedding part of an incompressible map. -/
theorem isEmbedding (h : IsIncompressible f) : IsEmbedding f :=
  h.1

/-- The induced map on `π₁` is injective at every basepoint. -/
theorem fundamentalGroup_injective (h : IsIncompressible f) (s : S) :
    Function.Injective (FundamentalGroup.map f s) :=
  h.2 s

/-- The composition of incompressible maps is incompressible. -/
theorem comp {T : Type*} [TopologicalSpace T] {g : C(M, T)}
    (hg : IsIncompressible g) (hf : IsIncompressible f) :
    IsIncompressible (g.comp f) := by
  refine ⟨hg.isEmbedding.comp hf.isEmbedding, fun s => ?_⟩
  intro γ₁ γ₂ hγ
  apply hf.fundamentalGroup_injective s
  apply hg.fundamentalGroup_injective (f s)
  have hcomp (γ : FundamentalGroup S s) :
      FundamentalGroup.map (g.comp f) s γ =
        FundamentalGroup.map g (f s) (FundamentalGroup.map f s γ) := by
    exact CategoryTheory.End.ext (FundamentalGroupoid.map_comp_map g f γ.asHom)
  rw [hcomp γ₁, hcomp γ₂] at hγ
  exact hγ

end IsIncompressible

/-- **A homotopy retract inclusion is injective on fundamental groups.** Let `i : C(X, Y)` and
`r : C(Y, X)` be continuous maps with `r ∘ i` homotopic to the identity of `X`. Then `i` induces an
injective map on `π₁` at every basepoint: composing with `r` and applying the homotopy trace
identifies `π₁(X, x)` with `π₁(X, r (i x))` through basepoint change. -/
theorem fundamentalGroup_map_injective_of_homotopyRetract {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {i : C(X, Y)} {r : C(Y, X)}
    (H : (ContinuousMap.id X).Homotopy (r.comp i)) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  have hEq : ∀ a : FundamentalGroup X x,
      FundamentalGroup.map (r.comp i) x a =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x) a := by
    intro a
    have h := ContinuousMap.Homotopy.mapOfEq_eq_fundamentalGroupMulEquivOfPath H
      (x := x) (y₀ := x) (y₁ := (r.comp i) x) (hf₀ := ContinuousMap.id_apply x)
      (hf₁ := rfl) (γ := H.evalAt x) (hγ := rfl) a
    rw [FundamentalGroup.mapOfEq_id] at h
    rw [FundamentalGroup.mapOfEq_rfl] at h
    exact h
  intro a b hab
  have h' : FundamentalGroup.map (r.comp i) x a = FundamentalGroup.map (r.comp i) x b := by
    rw [FundamentalGroup.map_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hab]
  rw [hEq a, hEq b] at h'
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)).injective h'

/-- A continuous left inverse makes an embedding incompressible. -/
theorem isIncompressible_of_leftInverse {f : C(S, M)} {r : C(M, S)}
    (h : r.comp f = ContinuousMap.id S) : IsIncompressible f := by
  refine ⟨?_, fun s => ?_⟩
  · apply IsEmbedding.of_leftInverse (f := r) (g := f)
    · intro x
      exact congrFun (congrArg DFunLike.coe h) x
    · exact r.continuous
    · exact f.continuous
  · exact fundamentalGroup_map_injective_of_homotopyRetract (i := f) (r := r) (by
      rw [h]
      exact ContinuousMap.Homotopy.refl _) s

/-- **A homotopy retract of a simply connected space is simply connected.** Let `i : C(X, Y)` and
`r : C(Y, X)` be continuous maps with `r ∘ i` homotopic to the identity of `X`. If `Y` is simply
connected, then so is `X`: the homotopy makes `X` a path connected retract of `Y` up to homotopy,
and the inclusion is injective on fundamental groups
(`fundamentalGroup_map_injective_of_homotopyRetract`), while `π₁(Y)` is trivial; hence `π₁(X, x)`
is trivial. -/
theorem simplyConnectedSpace_of_homotopyRetract {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {i : C(X, Y)} {r : C(Y, X)}
    (H : (ContinuousMap.id X).Homotopy (r.comp i)) : SimplyConnectedSpace X := by
  have hpc : PathConnectedSpace X :=
    ContinuousMap.Homotopic.pathConnectedSpace_of_comp_homotopic_id (f := i) (g := r) ⟨H.symm⟩
  obtain ⟨x₀⟩ := hpc.nonempty
  have hsub : Subsingleton (FundamentalGroup X x₀) :=
    (fundamentalGroup_map_injective_of_homotopyRetract H x₀).subsingleton
  exact @simplyConnectedSpace_of_subsingleton_fundamentalGroup X _ hpc x₀ hsub

/-- **A retract of a simply connected space is simply connected.** Let `i : B → A` and
`r : A → B` be continuous with `r ∘ i = id`. If `A` is simply connected, then so is `B`. This is
the strict left-inverse case of `simplyConnectedSpace_of_homotopyRetract`. -/
theorem simplyConnectedSpace_of_leftInverse {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] {i : C(B, A)} {r : C(A, B)}
    (h : r.comp i = ContinuousMap.id B) : SimplyConnectedSpace B :=
  simplyConnectedSpace_of_homotopyRetract (i := i) (r := r) (by
    rw [h]
    exact ContinuousMap.Homotopy.refl _)

/-- The product inclusion into a slice is incompressible. -/
theorem isIncompressible_prodMk (y₀ : M) :
    IsIncompressible (ContinuousMap.prodMk (ContinuousMap.id S)
      (ContinuousMap.const S y₀)) := by
  apply isIncompressible_of_leftInverse (f :=
    ContinuousMap.prodMk (ContinuousMap.id S) (ContinuousMap.const S y₀))
    (r := ContinuousMap.fst)
  ext x
  rfl

/-- A map from a space with a nontrivial fundamental group into a simply connected space is not
incompressible. -/
theorem not_isIncompressible_of_simplyConnectedSpace [SimplyConnectedSpace M] (f : C(S, M))
    (s : S) [Nontrivial (FundamentalGroup S s)] : ¬ IsIncompressible f := fun h ↦
  not_subsingleton (FundamentalGroup S s) (h.fundamentalGroup_injective s).subsingleton

end TauCeti
