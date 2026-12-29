/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Action.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Smooth `G`-sets

For a topological group `G`, a `G`-set is *smooth* when the stabilizer of every point is open.
For the discrete topology on the set, this is continuity of the action. For compact `G`, every
orbit of a smooth `G`-set is finite.

## Main declarations

* `Action.isSmooth G`: the `G`-sets whose stabilizers are open.
* `Action.SmoothSet G`: the category of smooth `G`-sets.
* `Action.SmoothSet.forgetToType G`: the underlying set of a smooth `G`-set.
* `Action.isSmooth G` is closed under isomorphisms.
* `OpenSubgroup.isSmooth_ofMulAction_quotient`: the cosets of an open subgroup form a smooth set.
* `Action.isSmooth.finite_orbit`: for compact `G`, orbits in a smooth `G`-set are finite.
-/

public section

open CategoryTheory

universe u

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A `G`-set is smooth when every stabilizer is open; for the discrete topology on the set,
this is continuity of the action (`continuousSMul_iff_stabilizer_isOpen`). -/
def isSmooth : ObjectProperty (Action (Type u) G) :=
  fun X ↦ ∀ x : X.V, IsOpen (MulAction.stabilizer G x : Set G)

/-- The category of smooth `G`-sets: sets with an action of `G` whose stabilizers are open. -/
abbrev SmoothSet : Type (u + 1) := (isSmooth G).FullSubcategory

/-- The underlying set of a smooth `G`-set. -/
-- An `abbrev`, so that instances for the two composed functors apply to it.
abbrev SmoothSet.forgetToType : SmoothSet G ⥤ Type u :=
  (isSmooth G).ι ⋙ Action.forget (Type u) G

variable {G}

/-- A `G`-set is smooth exactly when the stabilizer of every point is open. -/
theorem isSmooth_iff (X : Action (Type u) G) :
    isSmooth G X ↔ ∀ x : X.V, IsOpen (MulAction.stabilizer G x : Set G) :=
  Iff.rfl

/-- Smoothness of a bundled action can be tested using its original stabilizers. -/
theorem isSmooth_ofMulAction_iff (S : Type u) [MulAction G S] :
    isSmooth G (ofMulAction G S) ↔ ∀ x : S, IsOpen (MulAction.stabilizer G x : Set G) :=
  Iff.rfl

/-- Smooth maps agree if their underlying equivariant maps agree at every point. -/
theorem SmoothSet.hom_ext {X Y : SmoothSet G} {f g : X ⟶ Y}
    (h : ∀ x : X.obj.V, f.hom.toMulActionHom x = g.hom.toMulActionHom x) : f = g := by
  apply (isSmooth G).ι.map_injective
  -- The inclusion takes a morphism to its underlying action morphism.
  change f.hom = g.hom
  apply Action.homEquivMulActionHom.injective
  rw [Action.homEquivMulActionHom_apply, Action.homEquivMulActionHom_apply]
  exact MulActionHom.ext h

/-- The left action on the cosets of an open subgroup is smooth. -/
theorem _root_.OpenSubgroup.isSmooth_ofMulAction_quotient [ContinuousConstSMul (ConjAct G) G]
    (H : OpenSubgroup G) :
    isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))) :=
  (isSmooth_iff _).2 H.isOpen_stabilizer_quotient

/-- A `G`-set isomorphic to a smooth `G`-set is smooth. -/
instance : (isSmooth G).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := (isSmooth_iff Y).2 fun y ↦ by
    have hinj : Function.Injective e.inv.toMulActionHom := fun a b h ↦
      ((Action.forget (Type u) G).mapIso e).symm.toEquiv.injective (by simpa using h)
    rw [← TauCeti.MulAction.stabilizer_eq_of_injective _ hinj fun g ↦ map_smul _ g y]
    exact (isSmooth_iff X).1 hX _

/-- For compact `G`, orbits in a smooth `G`-set are finite. -/
theorem isSmooth.finite_orbit [SeparatelyContinuousMul G] [CompactSpace G]
    {X : Action (Type u) G} (hX : isSmooth G X) (x : X.V) : Finite (MulAction.orbit G x) :=
  have := Subgroup.quotient_finite_of_isOpen _ (hX x)
  (MulAction.orbitEquivQuotientStabilizer G x).finite_iff.2 this

end Action
