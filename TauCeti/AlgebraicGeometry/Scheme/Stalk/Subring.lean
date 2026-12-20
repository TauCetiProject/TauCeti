/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField

/-!
# Local rings of an integral scheme as subrings of the function field

For an integral scheme `X` and a point `x : X`, the canonical algebra map
`𝒪_{X,x} → k(X)` is injective, identifying the stalk `𝒪_{X,x}` with a subring
`X.stalkSubring x : Subring X.functionField`.

Viewing local rings as subrings of `k(X)` provides diamond-free `Module (X.stalkSubring x) V`
and `IsScalarTower (X.stalkSubring x) X.functionField V` instances on every `k(X)`-vector space
`V`, avoiding a conflicting `𝒪_{X,η}`-module instance at the generic point `η`. It also records
the fraction-field and discrete-valuation-ring properties, the fact that regular functions
on an open `U` lie in `X.stalkSubring x` for every `x ∈ U`, and transport along isomorphisms.
-/

public section

open CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The image of the stalk at `x` in the stalk at the generic point. -/
noncomputable abbrev stalkSubring (X : Scheme.{u}) [IrreducibleSpace X] (x : X) :
    Subring X.functionField :=
  Hom.stalkSubringOver (𝟙 X) x

/-- An element of `k(X)` lies in `X.stalkSubring x` iff it is in the image of `𝒪_{X,x}`. -/
@[simp]
theorem mem_stalkSubring_iff (x : X) (f : X.functionField) :
    f ∈ X.stalkSubring x ↔
      ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = f :=
  by simp only [stalkSubring, Hom.mem_stalkSubringOver_iff, Hom.stalkToBaseFunctionField_apply,
    Hom.functionFieldMap_id, IsIso.inv_id, CommRingCat.hom_id, RingHom.id_apply]

section

variable {X : Scheme.{u}} [IsIntegral X]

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



variable {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]

/-- The stalk image of a birational map has the target function field as fraction field. -/
noncomputable instance (y : Y) : IsFractionRing (p.stalkSubringOver y) X.functionField :=
  IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, ha, b, hb, _, hab⟩ := p.exists_eq_div_stalkSubringOver y z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

end

section

variable {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]

/-- An integral source identifies its stalk image with a domain, even for a nonreduced target. -/
instance (y : Y) : IsDomain (p.stalkSubringOver y) :=
  (p.stalkEquivStalkSubringOver y).symm.injective.isDomain (p.stalkEquivStalkSubringOver y).symm

/-- The image of a discrete valuation stalk is a discrete valuation ring. -/
instance (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)] :
    IsDiscreteValuationRing (p.stalkSubringOver y) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (p.stalkEquivStalkSubringOver y)

end

section

variable {Y : Scheme.{u}} [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]

/-- At a point of coheight zero the stalk image is the target function field. -/
theorem Hom.stalkSubringOver_eq_top_of_coheight_eq_zero {y : Y} (hy : Order.coheight y = 0) :
    p.stalkSubringOver y = ⊤ := by
  rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hy)]
  exact p.stalkSubringOver_genericPoint

end

/-- Every regular function on a nonempty open `U` lies in `X.stalkSubring x` for each `x ∈ U`. -/
theorem germToFunctionField_mem_stalkSubring {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) : X.germToFunctionField U r ∈ X.stalkSubring x :=
  (mem_stalkSubring_iff x _).mpr
    ⟨X.presheaf.germ U x hx r, Scheme.algebraMap_germ_eq_germToFunctionField X hx r⟩

/-- A dominant map pulls rational functions regular at the image back to regular functions. -/
theorem Hom.functionFieldMap_mem_stalkSubring {Y : Scheme.{u}} [IrreducibleSpace Y]
    (g : X ⟶ Y) [IsDominant g] (x : X) {f : Y.functionField} (hf : f ∈ Y.stalkSubring (g x)) :
    g.functionFieldMap f ∈ X.stalkSubring x := by
  obtain ⟨b, hb⟩ := (mem_stalkSubring_iff _ _).mp hf
  apply (mem_stalkSubring_iff _ _).mpr
  exact ⟨g.stalkMap x b, by rw [← hb, ← g.functionFieldMap_algebraMap_stalk x b]⟩

/-- A scheme isomorphism `e : X ≅ Y` induces `Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x` by
restricting `e.hom.functionFieldMap`. -/
noncomputable def stalkSubringEquivOfIso {Y : Scheme.{u}} [IrreducibleSpace Y] (e : X ≅ Y) (x : X) :
    Y.stalkSubring (e.hom x) ≃+* X.stalkSubring x :=
  e.hom.functionFieldEquiv.restrict _ _ fun a ↦ by
    rw [Hom.functionFieldEquiv_apply]
    exact
      ⟨e.hom.functionFieldMap_mem_stalkSubring x, fun ha ↦ by
        have hb := e.inv.functionFieldMap_mem_stalkSubring (e.hom x)
          (f := e.hom.functionFieldMap a) (by
            rw [show e.inv (e.hom x) = x by simp]
            exact ha)
        have hc : e.inv.functionFieldMap (e.hom.functionFieldMap a) = a :=
          ConcreteCategory.congr_hom (show e.hom.functionFieldMap ≫ e.inv.functionFieldMap = 𝟙 _ by
            simp [← Scheme.Hom.functionFieldMap_comp]) a
        exact hc ▸ hb⟩

/-- `stalkSubringEquivOfIso e x` acts as `e.hom.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringEquivOfIso_apply {Y : Scheme.{u}} [IrreducibleSpace Y] (e : X ≅ Y) (x : X)
    (a : Y.stalkSubring (e.hom x)) :
    ((stalkSubringEquivOfIso e x a : X.stalkSubring x) : X.functionField) =
      e.hom.functionFieldMap (a : Y.functionField) :=
  e.hom.functionFieldEquiv_apply (a : Y.functionField)

/-- `(stalkSubringEquivOfIso e x).symm` acts as `e.inv.functionFieldMap` on underlying elements. -/
@[simp]
theorem coe_stalkSubringEquivOfIso_symm_apply {Y : Scheme.{u}} [IrreducibleSpace Y]
    (e : X ≅ Y) (x : X)
    (a : X.stalkSubring x) :
    (((stalkSubringEquivOfIso e x).symm a : Y.stalkSubring (e.hom x)) : Y.functionField) =
      e.inv.functionFieldMap (a : X.functionField) := by
  have he : inv e.hom.functionFieldMap = e.inv.functionFieldMap :=
    IsIso.inv_eq_of_hom_inv_id (by simp [← Scheme.Hom.functionFieldMap_comp])
  exact (e.hom.functionFieldEquiv_symm_apply (a : X.functionField)).trans
    (ConcreteCategory.congr_hom he _)

end AlgebraicGeometry.Scheme
