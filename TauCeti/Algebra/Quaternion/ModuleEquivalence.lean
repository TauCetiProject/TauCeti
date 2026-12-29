/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.Algebra.Quaternion.ConjLinear
public import TauCeti.Algebra.Quaternion.LinearMap

/-!
# Complex spaces with a quaternionic structure

Restricting a left Hamilton module to complex scalars gives a conjugate-linear operator
squaring to minus the identity. Complex-linear maps commuting with the operator recover
exactly the Hamilton-linear maps. Extending the operator to a Hamilton action proves
essential surjectivity, without a dimension bound.
-/

public noncomputable section

open CategoryTheory Quaternion

universe u

namespace TauCeti.Quaternion

/-- A complex vector space with a conjugate-linear square root of minus the identity. -/
structure ConjLinearSpace where
  /-- The underlying complex space. -/
  space : ModuleCat.{u} ℂ
  /-- The action of the second quaternion generator. -/
  j : space →ₛₗ[starRingEnd ℂ] space
  /-- The square relation. -/
  j_sq : ∀ x, j (j x) = -x

namespace ConjLinearSpace

/-- Morphisms are complex-linear maps that commute with the operators. -/
instance : Category.{u} ConjLinearSpace.{u} where
  Hom X Y := {f : X.space →ₗ[ℂ] Y.space // ∀ x, f (X.j x) = Y.j (f x)}
  id _ := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.val.comp f.val, fun x ↦ by
    rw [LinearMap.comp_apply, f.property, g.property, LinearMap.comp_apply]⟩
  id_comp _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

local notation "𝐣" => (⟨0, 0, 1, 0⟩ : ℍ)

-- The type of restrictHamiltonObj_j needs the carrier to reduce to M.
/-- Restrict scalars along the complex subfield and retain the second generator. -/
@[expose] def restrictHamiltonObj (M : ModuleCat.{u} ℍ) : ConjLinearSpace.{u} :=
  letI := Module.compHom M ofComplex.toRingHom
  letI := Module.restrictScalars ℝ ℍ M
  letI := IsScalarTower.restrictScalars ℝ ℍ M
  letI : IsScalarTower ℝ ℂ M := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    -- The restricted scalar actions hide both algebra maps from the commutes rewrite.
    change ofComplex (algebraMap ℝ ℂ r) • x = (algebraMap ℝ ℍ r) • x
    rw [ofComplex.commutes]
  let ρ : ℍ →ₐ[ℝ] Module.End ℝ M := Algebra.lsmul ℝ ℝ M
  have h : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ M :=
    AlgHom.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  -- The morphism equivalence uses the actual scalar action in its subtype predicate.
  let hj : (fun x : M ↦ 𝐣 • x) = ⇑(conjLinearOfAction ρ h) :=
    funext fun x ↦ (conjLinearOfAction_apply ρ h x).symm
  ⟨ModuleCat.of ℂ M, (conjLinearOfAction ρ h).copy _ hj, by
    rw [LinearMap.copy_eq]
    exact conjLinearOfAction_conjLinearOfAction ρ h⟩

/-- The operator on a restricted module is left multiplication by the second generator. -/
@[simp] theorem restrictHamiltonObj_j (M : ModuleCat.{u} ℍ) (x : M) :
    (restrictHamiltonObj M).j x = 𝐣 • x := (rfl)

/-- Restriction on morphisms is bijective by the two-generator criterion. -/
def restrictHamiltonHomEquiv (M N : ModuleCat.{u} ℍ) :
    (M ⟶ N) ≃ (restrictHamiltonObj M ⟶ restrictHamiltonObj N) :=
  letI := Module.compHom M ofComplex.toRingHom
  letI := Module.compHom N ofComplex.toRingHom
  ModuleCat.homEquiv.trans
    (linearMapEquivCommuteJ (V := M) (W := N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

/-- The bijection on morphisms keeps the underlying function. -/
@[simp] theorem restrictHamiltonHomEquiv_apply {M N : ModuleCat.{u} ℍ} (f : M ⟶ N) (x : M) :
    (restrictHamiltonHomEquiv M N f).val x = f x := by
  let := Module.compHom M ofComplex.toRingHom
  let := Module.compHom N ofComplex.toRingHom
  exact linearMapEquivCommuteJ_apply (V := M) (W := N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) f.hom x

-- The type of restrictHamilton_map_apply uses the carrier of the image object.
/-- Restriction from left Hamilton modules to complex spaces with operator. -/
@[expose] def restrictHamilton : ModuleCat.{u} ℍ ⥤ ConjLinearSpace.{u} where
  obj := restrictHamiltonObj
  map := fun {M N} ↦ restrictHamiltonHomEquiv M N
  map_id M := Subtype.ext (LinearMap.ext fun x ↦
    (restrictHamiltonHomEquiv_apply (𝟙 M) x).trans (ModuleCat.id_apply M x))
  map_comp f g := by
    refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
    exact (restrictHamiltonHomEquiv_apply (f ≫ g) x).trans
      ((ModuleCat.comp_apply f g x).trans
        ((restrictHamiltonHomEquiv_apply g (f x)).symm.trans
          (congrArg (restrictHamiltonHomEquiv _ _ g).val
            (restrictHamiltonHomEquiv_apply f x).symm)))

/-- Restriction preserves the values of maps. -/
@[simp] theorem restrictHamilton_map_apply {M N : ModuleCat.{u} ℍ} (f : M ⟶ N) (x : M) :
    (restrictHamilton.map f).val x = f x :=
  restrictHamiltonHomEquiv_apply f x

/-- The hom equivalences give full faithfulness. Extending the operator gives a preimage
whose restriction is isomorphic to the original object by the identity on vectors. -/
instance : restrictHamilton.{u}.IsEquivalence where
  faithful := ⟨fun {M N} ↦ (restrictHamiltonHomEquiv M N).injective⟩
  full := ⟨fun {M N} ↦ (restrictHamiltonHomEquiv M N).surjective⟩
  essSurj := ⟨fun X ↦ by
    let := Module.restrictScalars ℝ ℂ X.space
    let := IsScalarTower.restrictScalars ℝ ℂ X.space
    let ρ := actionOfConjLinear X.j X.j_sq
    let := Module.compHom X.space ρ.toRingHom
    let M := ModuleCat.of ℍ X.space
    let f : (restrictHamiltonObj M).space →ₗ[ℂ] X.space :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun z x ↦ actionOfConjLinear_coeComplex X.j X.j_sq z x }
    let g : X.space →ₗ[ℂ] (restrictHamiltonObj M).space :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun z x ↦ (actionOfConjLinear_coeComplex X.j X.j_sq z x).symm }
    exact ⟨M, ⟨{
      hom := ⟨f, fun x ↦ actionOfConjLinear_j X.j X.j_sq x⟩
      inv := ⟨g, fun x ↦ (actionOfConjLinear_j X.j X.j_sq x).symm⟩
      hom_inv_id := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      inv_hom_id := Subtype.ext (LinearMap.ext fun _ ↦ rfl) }⟩⟩⟩

/-- Left Hamilton modules are equivalent to complex spaces with a conjugate-linear
operator squaring to minus the identity and complex-linear maps commuting with it. -/
def moduleEquivalence : ModuleCat.{u} ℍ ≌ ConjLinearSpace.{u} :=
  restrictHamilton.asEquivalence

end ConjLinearSpace

end TauCeti.Quaternion
