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
import TauCeti.GroupTheory.GroupAction.Orbit.Sigma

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
* `Action.isSmooth.orbit`: each orbit in a smooth set is smooth.
* `Action.SmoothSet.smoothOrbit` and `Action.SmoothSet.orbitι`: an orbit and its inclusion.
* `Action.SmoothSet.smoothOrbitEquiv`: the orbit carrier equivalence respects the action.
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

/-- The forgetful functor acts on elements by the underlying equivariant map. -/
theorem SmoothSet.forgetToType_map_apply {X Y : SmoothSet G} (f : X ⟶ Y) (x : X.obj.V) :
    (forgetToType G).map f x = f.hom.toMulActionHom x := by
  -- The inclusion of smooth actions followed by Action.forget retains the underlying map.
  change f.hom.hom x = f.hom.toMulActionHom x
  exact (Action.Hom.toMulActionHom_apply f.hom x).symm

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

/-- The orbit of a point in a smooth set inherits open stabilizers. -/
theorem isSmooth.orbit {X : Action (Type u) G} (hX : isSmooth G X) (z : X.V) :
    isSmooth G (ofMulAction G (MulAction.orbit G z)) := by
  -- ofMulAction bundles the subtype action on the orbit, so its stabilizers are unchanged.
  have h (w : MulAction.orbit G z) : IsOpen (MulAction.stabilizer G w : Set G) := by
    rw [TauCeti.stabilizer_orbit_coe]
    exact (isSmooth_iff X).mp hX w.val
  exact (isSmooth_iff _).2 h

namespace SmoothSet

variable (Z : SmoothSet G)

/-- The orbit of a point with its induced smooth action. -/
noncomputable def smoothOrbit (z : Z.obj.V) : SmoothSet G :=
  ⟨ofMulAction G (MulAction.orbit G z), isSmooth.orbit Z.property z⟩

/-- The equivariant inclusion of an orbit into its ambient smooth set. -/
noncomputable def orbitι (z : Z.obj.V) : smoothOrbit Z z ⟶ Z :=
  ⟨Action.Hom.ofMulActionHom (TauCeti.MulAction.orbitInclusion G z)⟩

/-- Identify the carrier of a bundled smooth orbit with the orbit subtype. -/
noncomputable def smoothOrbitEquiv (z : Z.obj.V) :
    (smoothOrbit Z z).obj.V ≃ MulAction.orbit G z :=
  -- Bundling the smooth action keeps the orbit subtype as its carrier.
  Equiv.refl (MulAction.orbit G z)

/-- The orbit inclusion acts by coercion on the underlying set. -/
@[simp]
theorem orbitι_apply (z : Z.obj.V) (w : (smoothOrbit Z z).obj.V) :
    (orbitι Z z).hom.hom w = (smoothOrbitEquiv Z z w).val := by
  -- smoothOrbitEquiv is the identity on the underlying orbit subtype.
  exact (Action.Hom.ofMulActionHom_hom_apply (TauCeti.MulAction.orbitInclusion G z) w).trans
    (TauCeti.MulAction.orbitInclusion_apply G z w)

/-- The orbit carrier equivalence preserves the action. -/
@[simp]
theorem smoothOrbitEquiv_smul (z : Z.obj.V) (g : G) (w : (smoothOrbit Z z).obj.V) :
    smoothOrbitEquiv Z z (g • w) = g • smoothOrbitEquiv Z z w := by
  apply Subtype.ext
  simpa only [Action.Hom.toMulActionHom_apply, orbitι_apply, MulAction.orbit.coe_smul] using
    _root_.map_smul (orbitι Z z).hom.toMulActionHom g w

/-- The inverse orbit carrier equivalence preserves the action. -/
@[simp]
theorem smoothOrbitEquiv_symm_smul (z : Z.obj.V) (g : G) (w : MulAction.orbit G z) :
    (smoothOrbitEquiv Z z).symm (g • w) = g • (smoothOrbitEquiv Z z).symm w := by
  apply (smoothOrbitEquiv Z z).injective
  rw [Equiv.apply_symm_apply, smoothOrbitEquiv_smul, Equiv.apply_symm_apply]

/-- The orbit inclusion has image exactly the orbit of the chosen point. -/
@[simp]
theorem range_orbitι (z : Z.obj.V) :
    Set.range (orbitι Z z).hom.toMulActionHom = MulAction.orbit G z := by
  have h : ⇑(orbitι Z z).hom.toMulActionHom = Subtype.val ∘ smoothOrbitEquiv Z z := by
    funext w
    rw [Action.Hom.toMulActionHom_apply, orbitι_apply, Function.comp_apply]
  rw [h, EquivLike.range_comp, Subtype.range_val]

end SmoothSet

/-- For compact `G`, orbits in a smooth `G`-set are finite. -/
theorem isSmooth.finite_orbit [SeparatelyContinuousMul G] [CompactSpace G]
    {X : Action (Type u) G} (hX : isSmooth G X) (x : X.V) : Finite (MulAction.orbit G x) :=
  have := Subgroup.quotient_finite_of_isOpen _ (hX x)
  (MulAction.orbitEquivQuotientStabilizer G x).finite_iff.2 this

end Action
