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
* `Action.SmoothSet.cosetHom_ext`: maps from a smooth coset action agree at all cosets
  if they agree at the base coset.
* `Action.SmoothSet.cosetLift`: an equivariant map from a smooth coset action to a smooth
  set for each point fixed by the subgroup.
* `Action.SmoothSet.cosetProj`: the projection for nested subgroups with smooth coset actions.
* `Action.SmoothSet.openCosets`: the coset diagram when all open coset actions are smooth.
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

namespace SmoothSet

section Coset

variable {H K : Subgroup G} (hH : isSmooth G (ofMulAction G (G ⧸ H)))
  (hK : isSmooth G (ofMulAction G (G ⧸ K))) {Y : SmoothSet G}

/-- Maps from a smooth coset action are determined by the image of the base coset. -/
theorem cosetHom_ext {f g : (⟨_, hH⟩ : SmoothSet G) ⟶ Y}
    (he : f.hom.hom (QuotientGroup.mk 1) = g.hom.hom (QuotientGroup.mk 1)) : f = g := by
  apply ObjectProperty.hom_ext
  apply Action.homEquivMulActionHom.injective
  apply Subgroup.quotientHom_ext
  simp only [Action.homEquivMulActionHom_apply]
  -- Match the carrier of ofMulAction with the quotient at the base coset.
  erw [Action.Hom.toMulActionHom_apply f.hom, Action.Hom.toMulActionHom_apply g.hom]
  exact he

/-- An `H`-fixed point defines a map from the smooth coset action on `G ⧸ H`. -/
def cosetLift (y : Y.obj.V) (hy : y ∈ MulAction.fixedPoints H Y.obj.V) :
    (⟨_, hH⟩ : SmoothSet G) ⟶ Y :=
  ⟨Action.Hom.ofMulActionHom (X := ofMulAction G (G ⧸ H)) (H.quotientLift y hy)⟩

/-- The coset lift sends the coset of `a` to the translate by `a` of the fixed point. -/
@[simp]
theorem cosetLift_apply_mk (y : Y.obj.V) (hy : y ∈ MulAction.fixedPoints H Y.obj.V)
    (a : G) : (cosetLift hH (Y := Y) y hy).hom.hom (QuotientGroup.mk a) = a • y := by
  -- The full subcategory stores the bundled equivariant map as its hom field.
  exact (Action.Hom.ofMulActionHom_hom_apply (X := ofMulAction G (G ⧸ H)) (Y := Y.obj)
    (H.quotientLift y hy) (QuotientGroup.mk a)).trans (Subgroup.quotientLift_mk a)

/-- The projection of smooth coset actions associated to a subgroup inclusion. -/
def cosetProj (i : H ≤ K) : (⟨_, hH⟩ : SmoothSet G) ⟶ (⟨_, hK⟩ : SmoothSet G) :=
  cosetLift hH (Y := ⟨_, hK⟩) (QuotientGroup.mk 1)
    ((Subgroup.mk_mem_fixedPoints_quotient_iff K H 1).2 fun k hk ↦ by simpa using i hk)

/-- Projection preserves the representative of a coset. -/
@[simp]
theorem cosetProj_apply_mk (i : H ≤ K) (a : G) :
    (cosetProj hH hK i).hom.hom (QuotientGroup.mk a) = (a : G ⧸ K) := by
  -- The fixed point has type G ⧸ K, the carrier of the bundled target of cosetLift.
  erw [cosetProj, cosetLift_apply_mk]
  -- The target action is the left action on the quotient.
  exact congrFun QuotientGroup.smul_mk_one_eq_mk a

end Coset

variable (h : ∀ H : OpenSubgroup G, isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))))

/-- The coset actions of open subgroups, assumed smooth, with projections along inclusions. -/
-- Expose the coset type for the value formulas.
@[expose] def openCosets : OpenSubgroup G ⥤ SmoothSet G where
  obj H := ⟨_, h H⟩
  map {H K} f := cosetProj (h H) (h K) (leOfHom f)
  map_id H := by
    apply cosetHom_ext (h H)
    simp only [ObjectProperty.FullSubcategory.id_hom, Action.id_hom]
    -- Fix the inclusion before evaluating the identity on the carrier of ofMulAction.
    erw [cosetProj_apply_mk (h H) (h H) (leOfHom (𝟙 H)) 1, types_id_apply]
  map_comp {H K L} f g := by
    apply cosetHom_ext (h H)
    simp only [ObjectProperty.FullSubcategory.comp_hom, Action.comp_hom]
    -- Match the three bundled carriers with their quotients to evaluate the composite.
    erw [types_comp_apply, cosetProj_apply_mk, cosetProj_apply_mk, cosetProj_apply_mk]

/-- At each open subgroup the coset diagram has the corresponding smooth coset action. -/
theorem openCosets_obj (H : OpenSubgroup G) :
    (openCosets h).obj H = ⟨_, h H⟩ := (rfl)

/-- The map of smooth coset actions for an inclusion sends a coset to the coset of the
same representative. -/
@[simp]
theorem openCosets_map_apply_mk {H K : OpenSubgroup G} (f : H ⟶ K) (a : G) :
    ((openCosets h).map f).hom.hom (a : G ⧸ (H : Subgroup G)) =
      (a : G ⧸ (K : Subgroup G)) :=
  -- The map field of openCosets is the projection for the underlying inclusion.
  cosetProj_apply_mk (h H) (h K) (leOfHom f) a

end SmoothSet

end Action
