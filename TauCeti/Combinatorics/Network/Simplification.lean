/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk

/-!
# Simplifying an arrow family

For an arrow family `Q : V → V → Type*`, its simplification `SimplificationHom Q` has one arrow
from `v` to `w` exactly when `Q v w` is inhabited. Thus all parallel-arrow identities are
forgotten while the directed adjacency relation is unchanged.

Every walk along `Q` maps canonically to a walk along `SimplificationHom Q`. Conversely, choosing
one representative of each inhabited arrow type lifts every simplified walk back to `Q`. Both
operations preserve the vertex list, and hence preserve paths and vertex-avoidance. In particular,
vertex separators can be computed after simplification even when the original arrow types are
infinite.

## Main definitions

* `TauCeti.SimplificationHom`: one arrow for each inhabited arrow type of `Q`.
* `TauCeti.ArrowWalk.toSimplification`: forget the identities of the arrows of a walk.
* `TauCeti.ArrowWalk.liftSimplification`: choose original arrows lifting a simplified walk.

## Main results

* `TauCeti.ArrowWalk.vertices_toSimplification` and
  `TauCeti.ArrowWalk.vertices_liftSimplification`: both operations preserve vertex lists.
* `TauCeti.ArrowWalk.toSimplification_liftSimplification`: forgetting the arrows of a lifted
  simplified walk returns the original simplified walk.
* `TauCeti.ArrowWalk.isPath_toSimplification_iff` and
  `TauCeti.ArrowWalk.isPath_liftSimplification_iff`: both operations preserve the path property.
* `TauCeti.reachableAvoiding_simplification_iff`: simplification preserves reachability after
  deleting any set of vertices.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-- The simplification of an arrow family: there is one arrow from `x` to `y` exactly when
`Q x y` is inhabited. -/
abbrev SimplificationHom (Q : V → V → Type v) (x y : V) : Type :=
  PLift (Nonempty (Q x y))

namespace SimplificationHom

/-- Forget the identity of an arrow, retaining only its endpoints. -/
def toPrefunctor (Q : V → V → Type v) :
    @Prefunctor V ⟨Q⟩ V ⟨SimplificationHom Q⟩ :=
  @Prefunctor.mk V ⟨Q⟩ V ⟨SimplificationHom Q⟩ id fun e ↦ ⟨⟨e⟩⟩

/-- Choose an original arrow for each arrow of the simplification. -/
noncomputable def liftPrefunctor (Q : V → V → Type v) :
    @Prefunctor V ⟨SimplificationHom Q⟩ V ⟨Q⟩ :=
  @Prefunctor.mk V ⟨SimplificationHom Q⟩ V ⟨Q⟩ id fun e ↦ Classical.choice e.down

end SimplificationHom

namespace ArrowWalk

/-- Forget the identities of the arrows traversed by a walk. -/
def toSimplification (p : ArrowWalk Q s t) : ArrowWalk (SimplificationHom Q) s t :=
  @Prefunctor.mapPath V ⟨Q⟩ V ⟨SimplificationHom Q⟩
    (SimplificationHom.toPrefunctor Q) s t p

/-- Lift a simplified walk by choosing an original arrow over each arrow it traverses. -/
noncomputable def liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    ArrowWalk Q s t :=
  @Prefunctor.mapPath V ⟨SimplificationHom Q⟩ V ⟨Q⟩
    (SimplificationHom.liftPrefunctor Q) s t p

/-- Forgetting arrow identities preserves the vertex list of a walk. -/
@[simp]
theorem vertices_toSimplification (p : ArrowWalk Q s t) :
    p.toSimplification.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id (SimplificationHom.toPrefunctor Q) rfl p

/-- Lifting a simplified walk preserves its vertex list. -/
@[simp]
theorem vertices_liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id (SimplificationHom.liftPrefunctor Q) rfl p

/-- Forgetting the chosen lifts of a simplified walk returns that simplified walk. -/
@[simp]
theorem toSimplification_liftSimplification (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.toSimplification = p := by
  apply vertices_injective
  simp

/-- Lifting simplified walks is injective. -/
theorem liftSimplification_injective :
    Function.Injective
      (liftSimplification (Q := Q) : ArrowWalk (SimplificationHom Q) s t → ArrowWalk Q s t) :=
  Function.LeftInverse.injective fun p ↦ toSimplification_liftSimplification p

/-- Forgetting arrow identities preserves whether a walk is a path. -/
@[simp]
theorem isPath_toSimplification_iff (p : ArrowWalk Q s t) :
    p.toSimplification.IsPath ↔ p.IsPath := by
  rw [isPath_def, vertices_toSimplification, isPath_def]

/-- Lifting a simplified walk preserves whether it is a path. -/
@[simp]
theorem isPath_liftSimplification_iff (p : ArrowWalk (SimplificationHom Q) s t) :
    p.liftSimplification.IsPath ↔ p.IsPath := by
  rw [isPath_def, vertices_liftSimplification, isPath_def]

end ArrowWalk

/-- Simplifying an arrow family preserves reachability after deleting any set of vertices. -/
@[simp]
theorem reachableAvoiding_simplification_iff {X : Set V} :
    ReachableAvoiding (SimplificationHom Q) X s t ↔ ReachableAvoiding Q X s t := by
  rw [reachableAvoiding_def, reachableAvoiding_def]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.liftSimplification, by simpa using hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.toSimplification, by simpa using hp⟩

end TauCeti
