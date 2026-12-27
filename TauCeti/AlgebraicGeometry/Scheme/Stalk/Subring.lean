/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField

/-!
# Local rings of an integral scheme as subrings of the function field

For an integral scheme `X` and a point `x : X`, the canonical algebra map
`𝒪_{X,x} → k(X)` is injective, identifying the stalk `𝒪_{X,x}` with a subring
`X.stalkSubring x : Subring X.functionField`.

Viewing local rings as subrings of `k(X)` provides diamond-free `Module (X.stalkSubring x) V`
and `IsScalarTower (X.stalkSubring x) X.functionField V` instances on every `k(X)`-vector space
`V`, avoiding a conflicting `𝒪_{X,η}`-module instance at the generic point `η`. The abbreviation
`stalkSubring` inherits the fraction-field and discrete-valuation-ring instances for
`stalkSubringOver` from `TauCeti.AlgebraicGeometry.Scheme.Stalk.FunctionField`. This file also
shows that regular functions on an open `U` lie in `X.stalkSubring x` for every `x ∈ U`, and
describes pullback along dominant morphisms and transport along isomorphisms.

Membership in the stalk subring and in spans over it defines open loci.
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

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The ring equivalence `𝒪_{X,x} ≃+* X.stalkSubring x`. -/
noncomputable def stalkSubringEquiv (X : Scheme.{u}) [IrreducibleSpace X] (x : X)
    [IsDomain (X.presheaf.stalk x)] :
    X.presheaf.stalk x ≃+* X.stalkSubring x :=
  Hom.stalkEquivStalkSubringOver (𝟙 X) x

/-- Coercion of `X.stalkSubringEquiv x a` to `k(X)` is `algebraMap 𝒪_{X,x} k(X) a`. -/
@[simp]
theorem coe_stalkSubringEquiv_apply (x : X) [IsDomain (X.presheaf.stalk x)]
    (a : X.presheaf.stalk x) :
    ((X.stalkSubringEquiv x a : X.stalkSubring x) : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  by simp [stalkSubringEquiv]

/-- The stalk embedding sends a germ to the corresponding rational function. -/
@[simp↓]
theorem coe_stalkSubringEquiv_germ {U : X.Opens} [Nonempty U] {x : X}
    [IsDomain (X.presheaf.stalk x)] (hx : x ∈ U)
    (r : Γ(X, U)) :
    ((X.stalkSubringEquiv x (X.presheaf.germ U x hx r) : X.stalkSubring x) : X.functionField) =
      X.germToFunctionField U r := by
  rw [coe_stalkSubringEquiv_apply, algebraMap_germ_eq_germToFunctionField]

/-- Applying `algebraMap 𝒪_{X,x} k(X)` after `(X.stalkSubringEquiv x).symm` is coercion. -/
@[simp]
theorem algebraMap_stalkSubringEquiv_symm (x : X) [IsDomain (X.presheaf.stalk x)]
    (a : X.stalkSubring x) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.stalkSubringEquiv x).symm a) =
      (a : X.functionField) := by
  rw [← coe_stalkSubringEquiv_apply x, RingEquiv.apply_symm_apply]

/-- The embedding of the stalk at the generic point into the function field is the identity. -/
@[simp↓] theorem coe_stalkSubringEquiv_genericPoint
    [IsDomain (X.presheaf.stalk (genericPoint X))] (a : X.functionField) :
    ((X.stalkSubringEquiv (genericPoint X) a : X.stalkSubring _) : X.functionField) = a := by
  rw [coe_stalkSubringEquiv_apply, RingHom.algebraMap_toAlgebra,
    TopCat.Presheaf.stalkSpecializes_refl]
  -- Under the identification of the generic stalk with X.functionField, the identity
  -- in CommRingCat acts by the identity ring homomorphism.
  rfl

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

/-- **Regularity of a rational function can be checked after pullback** along a dominant morphism
`g : X ⟶ Y` of integral schemes, at a point `x` for which the local ring of `Y` at `g x` is a
valuation ring. -/
theorem Hom.functionFieldMap_mem_stalkSubring_iff {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] (x : X) [ValuationRing (Y.presheaf.stalk (g x))]
    {f : Y.functionField} :
    g.functionFieldMap f ∈ X.stalkSubring x ↔ f ∈ Y.stalkSubring (g x) := by
  refine ⟨fun h ↦ ?_, g.functionFieldMap_mem_stalkSubring x⟩
  obtain ⟨a, ha⟩ := (mem_stalkSubring_iff _ _).1 h
  rcases ValuationRing.isInteger_or_isInteger (Y.presheaf.stalk (g x)) f with hf | ⟨b, hb⟩
  · exact (mem_stalkSubring_iff _ _).2 hf
  rcases eq_or_ne f 0 with rfl | hf₀
  · exact zero_mem _
  -- The inverse `b` of `f` is regular at `g x`, and its pullback is a unit at `x`.
  have hab : g.stalkMap x b * a = 1 :=
    FaithfulSMul.algebraMap_injective (X.presheaf.stalk x) X.functionField <| by
      rw [map_mul, map_one, ha, ← g.functionFieldMap_algebraMap_stalk x b, hb, ← map_mul,
        inv_mul_cancel₀ hf₀, map_one]
  obtain ⟨c, hc⟩ := (isUnit_of_map_unit (g.stalkMap x).hom b (.of_mul_eq_one a hab)).exists_left_inv
  refine (mem_stalkSubring_iff _ _).2 ⟨c, ?_⟩
  rw [eq_comm, ← mul_one f, ← map_one (algebraMap (Y.presheaf.stalk (g x)) _), ← hc, map_mul, hb,
    mul_comm (algebraMap _ _ c), mul_inv_cancel_left₀ hf₀]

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

open Filter
open scoped Topology

namespace AlgebraicGeometry.Scheme

/-- A spanning set over the function field spans over the stalk subring
at a point of coheight zero. -/
theorem span_stalkSubring_eq_top_of_coheight_eq_zero (X : Scheme.{u})
    [IrreducibleSpace X] {V : Type*} [AddCommMonoid V]
    [Module X.functionField V] {s : Set V} {x : X} (hx : Order.coheight x = 0)
    (hs : Submodule.span X.functionField s = ⊤) :
    Submodule.span (X.stalkSubring x) s = ⊤ := by
  have ht : X.stalkSubring x = ⊤ :=
    Scheme.Hom.stalkSubringOver_eq_top_of_coheight_eq_zero (𝟙 X) hx
  have hsur : Function.Surjective (algebraMap (X.stalkSubring x) X.functionField) :=
    fun a ↦ ⟨⟨a, ht ▸ Subring.mem_top a⟩, rfl⟩
  rw [← Submodule.restrictScalars_span _ _ hsur, hs, Submodule.restrictScalars_top]

/-- At a point of coheight zero, every full lattice is the entire ambient module. -/
theorem fullLattice_eq_top_of_coheight_eq_zero (X : Scheme.{u}) [IrreducibleSpace X]
    {V : Type*} [AddCommGroup V] [Module X.functionField V] {x : X} (hx : Order.coheight x = 0)
    (M : Submodule (X.stalkSubring x) V) [M.IsFullLattice X.functionField] : M = ⊤ := by
  rw [← Submodule.span_eq M]
  exact X.span_stalkSubring_eq_top_of_coheight_eq_zero hx
    (Submodule.IsFullLattice.span_eq_top (A := X.functionField) (M := M))

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- The locus where a generic germ lies in the image of the local ring is open. -/
theorem isOpen_setOfPred_mem_stalkSubring (f : X.functionField) :
    IsOpen {x : X | f ∈ X.stalkSubring x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := (mem_stalkSubring_iff x f).mp hx
  obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [algebraMap_germ_eq_germToFunctionField X hxU]
  exact Filter.mem_of_superset (U.isOpen.mem_nhds hxU) fun y hy ↦
    germToFunctionField_mem_stalkSubring hy s

/-- Membership in the local span of a fixed set of generic vectors is an open condition.
The generating set need not be finite. -/
theorem isOpen_setOfPred_mem_span_stalkSubring {V : Type*} [AddCommMonoid V]
    [Module X.functionField V] (s : Set V) (v : V) :
    IsOpen {x : X | v ∈ Submodule.span (X.stalkSubring x) s} := by
  refine isOpen_iff_eventually.mpr fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  induction hx
      using Submodule.span_induction with
  | mem z hz => exact Eventually.of_forall fun _ ↦ Submodule.subset_span hz
  | zero => exact Eventually.of_forall fun _ ↦ Submodule.zero_mem _
  | add u v _ _ hu hv => exact (hu.and hv).mono fun _ h ↦ Submodule.add_mem _ h.1 h.2
  | smul a z _ hz =>
    have ha : ∀ᶠ y in 𝓝 x, (a : X.functionField) ∈ X.stalkSubring y :=
      (isOpen_setOfPred_mem_stalkSubring (a : X.functionField)).mem_nhds a.property
    exact (ha.and hz).mono fun y h ↦
      (Submodule.span (X.stalkSubring y) s).smul_mem ⟨a.val, h.1⟩ h.2

end AlgebraicGeometry.Scheme
