/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Action.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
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
    have fixed : (QuotientGroup.mk 1 : G ⧸ (K : Subgroup G)) ∈
        MulAction.fixedPoints (H : Subgroup G) (G ⧸ (K : Subgroup G)) :=
      (Subgroup.mk_mem_fixedPoints_quotient_iff _ _ 1).2 fun k hk ↦ by
        simpa using leOfHom f hk
    exact ⟨Action.Hom.ofMulActionHom (X := ofMulAction G (G ⧸ (H : Subgroup G)))
      (Y := ofMulAction G (G ⧸ (K : Subgroup G))) ((H : Subgroup G).quotientLift _ fixed)⟩
  have proj_mk {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
      (proj f).hom.hom (a : G ⧸ (H : Subgroup G)) = (a : G ⧸ (K : Subgroup G)) := by
    exact (Action.Hom.ofMulActionHom_hom_apply _ _).trans <|
      (Subgroup.quotientLift_mk a).trans (congrFun QuotientGroup.smul_mk_one_eq_mk a)
  refine { obj := X, map := fun f ↦ proj f, map_id := ?_, map_comp := ?_ }
  · intro H
    apply ObjectProperty.hom_ext
    apply Action.homEquivMulActionHom.injective
    apply Subgroup.quotientHom_ext
    simp only [Action.homEquivMulActionHom_apply, ObjectProperty.FullSubcategory.id_hom]
    exact proj_mk (𝟙 H) 1
  · intro H K L f g
    apply ObjectProperty.hom_ext
    apply Action.homEquivMulActionHom.injective
    apply Subgroup.quotientHom_ext
    simp only [Action.homEquivMulActionHom_apply, ObjectProperty.FullSubcategory.comp_hom]
    exact (proj_mk (f ≫ g) 1).trans
      ((congrArg (fun z ↦ (proj g).hom.hom z) (proj_mk f 1)).trans (proj_mk g 1)).symm

/-- At each open subgroup the coset diagram has the corresponding smooth coset action. -/
theorem openCosets_obj (H : OpenSubgroup G) :
    (openCosets h).obj H = ⟨_, h H⟩ := (rfl)

/-- The map of smooth coset actions for an inclusion sends a coset to the coset of the
same representative. -/
@[simp]
theorem openCosets_map_apply_mk {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
    ((openCosets h).map f).hom.hom (a : G ⧸ (H : Subgroup G)) =
      (a : G ⧸ (K : Subgroup G)) :=
  by
    exact (Action.Hom.ofMulActionHom_hom_apply _ _).trans <|
      (Subgroup.quotientLift_mk a).trans (congrFun QuotientGroup.smul_mk_one_eq_mk a)

end SmoothSet

end Action
