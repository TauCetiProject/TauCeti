/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# Local rings of an integral scheme as subrings of the function field

For an integral scheme `X` and a point `x : X`, the canonical algebra map
`𝒪_{X,x} → k(X)` is injective, identifying the stalk `𝒪_{X,x}` with a subring
`X.stalkSubring x : Subring X.functionField`.

Viewing local rings as subrings of `k(X)` provides diamond-free `Module (X.stalkSubring x) V`
and `IsScalarTower (X.stalkSubring x) X.functionField V` instances on every `k(X)`-vector space
`V`, avoiding a conflicting `𝒪_{X,η}`-module instance at the generic point `η`. It also records
the fraction-field and discrete-valuation-ring properties, the characterization of regular
functions on an open subset as elements lying in every stalk subring, and the transport of stalk
subrings along scheme isomorphisms.
-/

public section

open CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- The local ring `𝒪_{X,x}` embedded as a subring of the function field `k(X)`. -/
noncomputable def stalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- An element of `k(X)` lies in `X.stalkSubring x` iff it is in the image of `𝒪_{X,x}`. -/
@[simp]
theorem mem_stalkSubring_iff (x : X) (f : X.functionField) :
    f ∈ X.stalkSubring x ↔
      ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = f :=
  Iff.rfl

/-- The ring equivalence `𝒪_{X,x} ≃+* X.stalkSubring x`. -/
noncomputable def stalkSubringEquiv (X : Scheme.{u}) [IsIntegral X] (x : X) :
    X.presheaf.stalk x ≃+* X.stalkSubring x :=
  { Equiv.ofBijective (fun a ↦ (⟨algebraMap (X.presheaf.stalk x) X.functionField a, ⟨a, rfl⟩⟩ :
        X.stalkSubring x))
      ⟨fun _ _ h ↦ IsFractionRing.injective (X.presheaf.stalk x) X.functionField
        (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩ with
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

/-- Coercion of `X.stalkSubringEquiv x a` to `k(X)` is `algebraMap 𝒪_{X,x} k(X) a`. -/
@[simp]
theorem coe_stalkSubringEquiv_apply (x : X) (a : X.presheaf.stalk x) :
    ((X.stalkSubringEquiv x a : X.stalkSubring x) : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  (rfl)

/-- Applying `algebraMap 𝒪_{X,x} k(X)` after `(X.stalkSubringEquiv x).symm` is coercion. -/
@[simp]
theorem algebraMap_stalkSubringEquiv_symm (x : X) (a : X.stalkSubring x) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.stalkSubringEquiv x).symm a) =
      (a : X.functionField) := by
  rw [← coe_stalkSubringEquiv_apply x, RingEquiv.apply_symm_apply]

/-- The function field `k(X)` is the fraction field of each stalk subring `X.stalkSubring x`. -/
noncomputable instance instIsFractionRingStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsFractionRing (X.stalkSubring x) X.functionField where
  map_units s := IsUnit.mk0 (s : X.functionField) fun h0 ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (Subtype.ext h0)
  surj z := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (X.presheaf.stalk x)) z
    refine ⟨⟨X.stalkSubringEquiv x a, ⟨X.stalkSubringEquiv x b,
      mem_nonZeroDivisors_iff_ne_zero.mpr <|
        (map_ne_zero_iff _ (X.stalkSubringEquiv x).injective).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp b.property)⟩⟩, ?_⟩
    simpa [show ∀ c : X.stalkSubring x, algebraMap (X.stalkSubring x) X.functionField c =
      (c : X.functionField) from fun _ ↦ rfl, coe_stalkSubringEquiv_apply] using hab
  exists_of_eq {a b} h := ⟨1, by simpa using Subtype.ext h⟩

/-- If the stalk `𝒪_{X,x}` is a discrete valuation ring, so is its image `X.stalkSubring x`. -/
instance instIsDiscreteValuationRingStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    IsDiscreteValuationRing (X.stalkSubring x) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (X.stalkSubringEquiv x)

/-- Every regular function on a nonempty open `U` lies in `X.stalkSubring x` for each `x ∈ U`. -/
theorem germToFunctionField_mem_stalkSubring {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) : X.germToFunctionField U r ∈ X.stalkSubring x :=
  ⟨X.presheaf.germ U x hx r, Scheme.algebraMap_germ_eq_germToFunctionField X hx r⟩

/-- At a point of coheight zero, the stalk subring is the entire function field. -/
theorem stalkSubring_eq_top_of_coheight_eq_zero {x : X} (hx : Order.coheight x = 0) :
    X.stalkSubring x = ⊤ :=
  eq_top_iff.mpr fun f _ ↦
    TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_coheight_eq_zero hx f

/-- A rational function is regular on a nonempty open `U` iff it lies in `X.stalkSubring y` for all
`y ∈ U`. -/
theorem exists_germToFunctionField_eq_iff_forall_mem_stalkSubring {U : X.Opens} [Nonempty U]
    (f : X.functionField) :
    (∃ a : Γ(X, U), X.germToFunctionField U a = f) ↔ ∀ y ∈ U, f ∈ X.stalkSubring y :=
  ⟨fun ⟨a, ha⟩ _ hy ↦ ha ▸ germToFunctionField_mem_stalkSubring hy a,
    TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range⟩

/-- A scheme isomorphism `e : X ≅ Y` induces `Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x` by
restricting `e.hom.functionFieldMap`. -/
noncomputable def stalkSubringIsoOfIso {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X) :
    Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x :=
  have hc₁ : e.inv.functionFieldMap ≫ e.hom.functionFieldMap = 𝟙 X.functionField := by
    simp [← Scheme.Hom.functionFieldMap_comp]
  have hc₂ : e.hom.functionFieldMap ≫ e.inv.functionFieldMap = 𝟙 Y.functionField := by
    simp [← Scheme.Hom.functionFieldMap_comp]
  { toFun := fun a ↦ ⟨e.hom.functionFieldMap a.val, by
      obtain ⟨b, hb⟩ := a.property
      exact ⟨e.hom.stalkMap x b, by rw [← hb, ← e.hom.functionFieldMap_algebraMap_stalk x b]⟩⟩
    invFun := fun a ↦ ⟨e.inv.functionFieldMap a.val, by
      obtain ⟨b, hb⟩ := a.property
      refine ⟨(asIso (e.hom.stalkMap x)).inv b, e.hom.functionFieldMap.hom.injective ?_⟩
      rw [e.hom.functionFieldMap_algebraMap_stalk x]
      exact (congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
        (ConcreteCategory.congr_hom (asIso (e.hom.stalkMap x)).inv_hom_id b)).trans
        (hb.trans (ConcreteCategory.congr_hom hc₁ a.val).symm)⟩
    left_inv := fun a ↦ Subtype.ext (ConcreteCategory.congr_hom hc₂ a.val)
    right_inv := fun a ↦ Subtype.ext (ConcreteCategory.congr_hom hc₁ a.val)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

instance instRingHomSurjectiveStalkSubringIsoOfIso {Y : Scheme.{u}} [IsIntegral Y]
    (e : X ≅ Y) (x : X) :
    RingHomSurjective (stalkSubringIsoOfIso e x).toRingHom :=
  ⟨(stalkSubringIsoOfIso e x).surjective⟩

/-- `stalkSubringIsoOfIso e x` acts as `e.hom.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringIsoOfIso_apply {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X)
    (a : Y.stalkSubring (e.hom x)) :
    ((stalkSubringIsoOfIso e x a : X.stalkSubring x) : X.functionField) =
      e.hom.functionFieldMap (a : Y.functionField) := (rfl)

/-- `(stalkSubringIsoOfIso e x).symm` acts as `e.inv.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringIsoOfIso_symm_apply {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X)
    (a : X.stalkSubring x) :
    (((stalkSubringIsoOfIso e x).symm a : Y.stalkSubring (e.hom x)) : Y.functionField) =
      e.inv.functionFieldMap (a : X.functionField) := (rfl)

end AlgebraicGeometry.Scheme
