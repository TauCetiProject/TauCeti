/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Action.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.GroupTheory.Coset.Basic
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
* `Action.SmoothSet.openCosets`: the smooth coset diagram indexed by open subgroups.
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

namespace SmoothSet

variable (h : ∀ H : OpenSubgroup G, isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))))

/-- The coset actions of open subgroups, assumed smooth, with projections along inclusions. -/
-- Expose the coset type for the value formulas.
@[expose] def openCosets : OpenSubgroup G ⥤ SmoothSet G := by
  let X : OpenSubgroup G → SmoothSet G := fun H ↦ ⟨_, h H⟩
  let proj {H K : OpenSubgroup G} (f : H ⟶ K) : X H ⟶ X K := by
    let φ : (G ⧸ (H : Subgroup G)) →[G] (G ⧸ (K : Subgroup G)) :=
      ⟨Subgroup.quotientMapOfLE (leOfHom f), fun g x ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact Subgroup.quotientMapOfLE_apply_mk (leOfHom f) (g * a)⟩
    exact ⟨Action.Hom.ofMulActionHom (X := ofMulAction G (G ⧸ (H : Subgroup G)))
      (Y := ofMulAction G (G ⧸ (K : Subgroup G))) φ⟩
  have proj_mk {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
      (forgetToType G).map (proj f) (a : G ⧸ (H : Subgroup G)) =
        (a : G ⧸ (K : Subgroup G)) :=
    Subgroup.quotientMapOfLE_apply_mk (leOfHom f) a
  refine { obj := X, map := fun f ↦ proj f, map_id := ?_, map_comp := ?_ }
  · intro H
    apply (forgetToType G).map_injective
    rw [(forgetToType G).map_id]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (x : G ⧸ (H : Subgroup G))
    exact proj_mk (𝟙 H) a
  · intro H K L f g
    apply (forgetToType G).map_injective
    rw [Functor.map_comp]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (x : G ⧸ (H : Subgroup G))
    refine Eq.trans ?_ (types_comp_apply ((forgetToType G).map (proj f))
      ((forgetToType G).map (proj g)) (a : G ⧸ (H : Subgroup G))).symm
    simp only [proj_mk]
    exact Eq.refl (a : G ⧸ (L : Subgroup G))

/-- At each open subgroup the coset diagram has the corresponding smooth coset action. -/
theorem openCosets_obj (H : OpenSubgroup G) :
    (openCosets h).obj H = ⟨_, h H⟩ := (rfl)

/-- The map of smooth coset actions for an inclusion sends a coset to the coset of the
same representative. -/
@[simp]
theorem openCosets_map {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
    ((openCosets h).map f).hom.hom (a : G ⧸ (H : Subgroup G)) =
      (a : G ⧸ (K : Subgroup G)) :=
  (Action.Hom.ofMulActionHom_hom_apply _ _).trans
    (Subgroup.quotientMapOfLE_apply_mk (leOfHom f) a)

end SmoothSet

end Action
