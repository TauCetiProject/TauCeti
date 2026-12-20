/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField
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
noncomputable abbrev stalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Subring X.functionField :=
  Hom.stalkSubringOver (𝟙 X) x

/-- An element of `k(X)` lies in `X.stalkSubring x` iff it is in the image of `𝒪_{X,x}`. -/
@[simp]
theorem mem_stalkSubring_iff (x : X) (f : X.functionField) :
    f ∈ X.stalkSubring x ↔
      ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = f :=
  by simp only [stalkSubring, Hom.mem_stalkSubringOver_iff, Hom.stalkToBaseFunctionField_apply,
    Hom.functionFieldMap_id, IsIso.inv_id, CommRingCat.hom_id, RingHom.id_apply]

/-- The ring equivalence `𝒪_{X,x} ≃+* X.stalkSubring x`. -/
noncomputable def stalkSubringEquiv (X : Scheme.{u}) [IsIntegral X] (x : X) :
    X.presheaf.stalk x ≃+* X.stalkSubring x :=
  Hom.stalkEquivStalkSubringOver (𝟙 X) x

/-- Coercion of `X.stalkSubringEquiv x a` to `k(X)` is `algebraMap 𝒪_{X,x} k(X) a`. -/
@[simp]
theorem coe_stalkSubringEquiv_apply (x : X) (a : X.presheaf.stalk x) :
    ((X.stalkSubringEquiv x a : X.stalkSubring x) : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  by simp [stalkSubringEquiv]

/-- The stalk embedding sends a germ to the corresponding rational function. -/
@[simp↓]
theorem coe_stalkSubringEquiv_germ {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) :
    ((X.stalkSubringEquiv x (X.presheaf.germ U x hx r) : X.stalkSubring x) : X.functionField) =
      X.germToFunctionField U r := by
  rw [coe_stalkSubringEquiv_apply, algebraMap_germ_eq_germToFunctionField]

/-- Applying `algebraMap 𝒪_{X,x} k(X)` after `(X.stalkSubringEquiv x).symm` is coercion. -/
@[simp]
theorem algebraMap_stalkSubringEquiv_symm (x : X) (a : X.stalkSubring x) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.stalkSubringEquiv x).symm a) =
      (a : X.functionField) := by
  rw [← coe_stalkSubringEquiv_apply x, RingEquiv.apply_symm_apply]

/-- The function field `k(X)` is the fraction field of each stalk subring `X.stalkSubring x`. -/
noncomputable instance instIsFractionRingStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X) :
    IsFractionRing (X.stalkSubring x) X.functionField :=
  IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, ha, b, hb, _, hab⟩ := Hom.exists_eq_div_stalkSubringOver (𝟙 X) x z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

/-- If the stalk `𝒪_{X,x}` is a discrete valuation ring, so is its image `X.stalkSubring x`. -/
instance instIsDiscreteValuationRingStalkSubring (X : Scheme.{u}) [IsIntegral X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    IsDiscreteValuationRing (X.stalkSubring x) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (X.stalkSubringEquiv x)

/-- Every regular function on a nonempty open `U` lies in `X.stalkSubring x` for each `x ∈ U`. -/
theorem germToFunctionField_mem_stalkSubring {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) : X.germToFunctionField U r ∈ X.stalkSubring x :=
  (mem_stalkSubring_iff x _).mpr
    ⟨X.presheaf.germ U x hx r, Scheme.algebraMap_germ_eq_germToFunctionField X hx r⟩

/-- At a point of coheight zero, the stalk subring is the entire function field. -/
theorem stalkSubring_eq_top_of_coheight_eq_zero {x : X} (hx : Order.coheight x = 0) :
    X.stalkSubring x = ⊤ :=
  by
    rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hx)]
    exact Hom.stalkSubringOver_genericPoint (𝟙 X)

/-- A rational function is regular on a nonempty open `U` iff it lies in `X.stalkSubring y` for all
`y ∈ U`. -/
theorem exists_germToFunctionField_eq_iff_forall_mem_stalkSubring {U : X.Opens} [Nonempty U]
    (f : X.functionField) :
    (∃ a : Γ(X, U), X.germToFunctionField U a = f) ↔ ∀ y ∈ U, f ∈ X.stalkSubring y :=
  ⟨fun ⟨a, ha⟩ _ hy ↦ ha ▸ germToFunctionField_mem_stalkSubring hy a,
    fun h ↦ TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      fun x hx ↦ (mem_stalkSubring_iff x _).mp (h x hx)⟩

/-- A scheme isomorphism `e : X ≅ Y` induces `Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x` by
restricting `e.hom.functionFieldMap`. -/
noncomputable def stalkSubringEquivOfIso {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X) :
    Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x :=
  have hc₁ : e.inv.functionFieldMap ≫ e.hom.functionFieldMap = 𝟙 X.functionField := by
    simp [← Scheme.Hom.functionFieldMap_comp]
  have hc₂ : e.hom.functionFieldMap ≫ e.inv.functionFieldMap = 𝟙 Y.functionField := by
    simp [← Scheme.Hom.functionFieldMap_comp]
  { toFun := fun a ↦ ⟨e.hom.functionFieldMap a.val, by
      obtain ⟨b, hb⟩ := (mem_stalkSubring_iff _ _).mp a.property
      apply (mem_stalkSubring_iff _ _).mpr
      exact ⟨e.hom.stalkMap x b, by rw [← hb, ← e.hom.functionFieldMap_algebraMap_stalk x b]⟩⟩
    invFun := fun a ↦ ⟨e.inv.functionFieldMap a.val, by
      obtain ⟨b, hb⟩ := (mem_stalkSubring_iff _ _).mp a.property
      apply (mem_stalkSubring_iff _ _).mpr
      refine ⟨(asIso (e.hom.stalkMap x)).inv b, e.hom.functionFieldMap.hom.injective ?_⟩
      rw [e.hom.functionFieldMap_algebraMap_stalk x]
      exact (congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
        (ConcreteCategory.congr_hom (asIso (e.hom.stalkMap x)).inv_hom_id b)).trans
        (hb.trans (ConcreteCategory.congr_hom hc₁ a.val).symm)⟩
    left_inv := fun a ↦ Subtype.ext (ConcreteCategory.congr_hom hc₂ a.val)
    right_inv := fun a ↦ Subtype.ext (ConcreteCategory.congr_hom hc₁ a.val)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

/-- `stalkSubringEquivOfIso e x` acts as `e.hom.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringEquivOfIso_apply {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X)
    (a : Y.stalkSubring (e.hom x)) :
    ((stalkSubringEquivOfIso e x a : X.stalkSubring x) : X.functionField) =
      e.hom.functionFieldMap (a : Y.functionField) := (rfl)

/-- `(stalkSubringEquivOfIso e x).symm` acts as `e.inv.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringEquivOfIso_symm_apply {Y : Scheme.{u}} [IsIntegral Y] (e : X ≅ Y) (x : X)
    (a : X.stalkSubring x) :
    (((stalkSubringEquivOfIso e x).symm a : Y.stalkSubring (e.hom x)) : Y.functionField) =
      e.inv.functionFieldMap (a : X.functionField) := (rfl)

end AlgebraicGeometry.Scheme
