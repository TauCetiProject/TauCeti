/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.Lattice.Morphism
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.PrincipallyPolarized
public import TauCeti.NumberTheory.NumberField.CMField.HermitianLine.TraceForm
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Skew-hermitian lines and principally polarized lattices with complex multiplication

Let `K` be a CM field. A *principally polarized CM lattice* is a principally polarized lattice
`(Λ, J, E)` with an action of `𝓞 K` for which `Λ` is an invertible module, the action commutes with
`J`, and the Rosati involution of `E` is complex conjugation: `E(a x, y) = E(x, conj a y)`. These
are the period lattices of principally polarized abelian varieties with complex multiplication by
`𝓞 K`.

A skew-hermitian line `(X, b)` over `𝓞 K`, with values in the inverse different, gives such a
lattice: the module `X`, the trace form `E = -Tr b`, and the complex structure of the CM type of
`(X, b)`. This construction is functorial in isometries, and it is an equivalence of groupoids.

## Main definitions

* `TauCeti.NumberField.IsCMField.PrincipallyPolarizedCMLattice`: the groupoid of principally
  polarized CM lattices.
* `TauCeti.NumberField.IsCMField.PrincipallyPolarizedCMLattice.forget`: the functor forgetting the
  action of `𝓞 K`.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.realization`: the functor sending a
  skew-hermitian line to its principally polarized CM lattice.

## Main results

* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.isEquivalence_realization`: the realization
  functor is an equivalence.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.3.
-/

public section

open CategoryTheory Module NumberField
open scoped TensorProduct

universe u

namespace TauCeti.NumberField.IsCMField

variable (K : Type u) [Field K] [NumberField K] [IsCMField K]

/-- A *principally polarized CM lattice* for a CM field `K`: a principally polarized lattice which
is an invertible `𝓞 K`-module, such that `𝓞 K` commutes with the complex structure and
multiplication by `a` is adjoint to multiplication by `conj a` for the polarization. -/
structure PrincipallyPolarizedCMLattice extends PrincipallyPolarizedLattice.{u} where
  [module : Module (𝓞 K) carrier]
  [invertible : Module.Invertible (𝓞 K) carrier]
  /-- The ring of integers acts by complex linear maps. -/
  commute_complexStructure (a : 𝓞 K) :
    Commute complexStructure.toLinearMap (baseChangeToModuleEnd ℤ ℝ (𝓞 K) carrier a)
  /-- The Rosati involution of the polarization is complex conjugation. -/
  form_smul_left (a : 𝓞 K) (x y : carrier) : form (a • x) y = form x (star a • y)

namespace PrincipallyPolarizedCMLattice

attribute [instance] module invertible

variable {K}

instance : CoeSort (PrincipallyPolarizedCMLattice K) (Type u) := ⟨fun V ↦ V.carrier⟩

/-- An *isomorphism* of principally polarized CM lattices: an `𝓞 K`-linear isometry whose real
extension is complex linear. -/
@[ext]
structure Hom (V W : PrincipallyPolarizedCMLattice K) where
  /-- The underlying linear equivalence. -/
  toLinearEquiv : V ≃ₗ[𝓞 K] W
  /-- An isomorphism preserves the polarizations. -/
  form_map (x y : V) : W.form (toLinearEquiv x) (toLinearEquiv y) = V.form x y
  /-- An isomorphism is complex linear. -/
  isComplexLinearMap : IsComplexLinearMap V.complexStructure W.complexStructure
    ((toLinearEquiv.restrictScalars ℤ).toLinearMap.baseChange ℝ)

attribute [simp] Hom.form_map

omit [NumberField K] [IsCMField K] in
private theorem restrictScalars_refl_toLinearMap (V : Type*) [AddCommGroup V] [Module (𝓞 K) V] :
    ((LinearEquiv.refl (𝓞 K) V).restrictScalars ℤ).toLinearMap = LinearMap.id := by
  rw [LinearEquiv.restrictScalars_toLinearMap, LinearEquiv.refl_toLinearMap,
    LinearMap.restrictScalars_id]

/-- Principally polarized CM lattices and their isomorphisms form a groupoid. -/
@[simps! comp_toLinearEquiv id_toLinearEquiv]
instance : Groupoid (PrincipallyPolarizedCMLattice K) where
  Hom := Hom
  id V := ⟨.refl _ V, fun _ _ ↦ rfl, by
    rw [restrictScalars_refl_toLinearMap]
    exact AlmostComplexStructure.isComplexLinearMap_baseChange_id _⟩
  comp f g := ⟨f.toLinearEquiv.trans g.toLinearEquiv, fun x y ↦ by simp, by
    have h := AlmostComplexStructure.isComplexLinearMap_baseChange_comp g.isComplexLinearMap
      f.isComplexLinearMap
    rwa [LinearEquiv.restrictScalars_toLinearMap, LinearEquiv.restrictScalars_toLinearMap,
      ← LinearMap.restrictScalars_comp, ← LinearEquiv.coe_trans,
      ← LinearEquiv.restrictScalars_toLinearMap] at h⟩
  inv f := ⟨f.toLinearEquiv.symm, fun x y ↦ by simp [← f.form_map], by
    rw [← LinearEquiv.symm_restrictScalars]
    exact AlmostComplexStructure.isComplexLinearMap_baseChange_symm f.isComplexLinearMap⟩

/-- An isomorphism is determined by its underlying linear equivalence. -/
@[ext]
theorem hom_ext {V W : PrincipallyPolarizedCMLattice K} {f g : V ⟶ W}
    (h : f.toLinearEquiv = g.toLinearEquiv) : f = g :=
  Hom.ext h

/-- The inverse direction of an isomorphism is given by the inverse linear equivalence. -/
@[simp]
theorem iso_inv_toLinearEquiv {V W : PrincipallyPolarizedCMLattice K} (e : V ≅ W) :
    e.inv.toLinearEquiv = e.hom.toLinearEquiv.symm := by
  ext y
  rw [LinearEquiv.eq_symm_apply, ← LinearEquiv.trans_apply, ← comp_toLinearEquiv,
    e.inv_hom_id, id_toLinearEquiv, LinearEquiv.refl_apply]

/-- The inverse of an isomorphism is given by the inverse linear equivalence. -/
@[simp]
theorem inv_toLinearEquiv {V W : PrincipallyPolarizedCMLattice K} (f : V ⟶ W) :
    (inv f).toLinearEquiv = f.toLinearEquiv.symm := by
  rw [← asIso_inv, iso_inv_toLinearEquiv, asIso_hom]

/-- The isomorphism of principally polarized CM lattices given by an `𝓞 K`-linear isometry whose
real extension is complex linear. -/
def isoMk {V W : PrincipallyPolarizedCMLattice K} (e : V ≃ₗ[𝓞 K] W)
    (h : ∀ x y, W.form (e x) (e y) = V.form x y)
    (hJ : IsComplexLinearMap V.complexStructure W.complexStructure
      ((e.restrictScalars ℤ).toLinearMap.baseChange ℝ)) : V ≅ W :=
  (Groupoid.isoEquivHom V W).symm ⟨e, h, hJ⟩

@[simp]
theorem isoMk_hom_toLinearEquiv {V W : PrincipallyPolarizedCMLattice K} (e : V ≃ₗ[𝓞 K] W)
    (h : ∀ x y, W.form (e x) (e y) = V.form x y)
    (hJ : IsComplexLinearMap V.complexStructure W.complexStructure
      ((e.restrictScalars ℤ).toLinearMap.baseChange ℝ)) :
    (isoMk e h hJ).hom.toLinearEquiv = e :=
  (rfl)

variable (K) in
-- `forget` is exposed because the statement of `forget_map_toLinearEquiv` typechecks only by
-- unfolding `(forget K).obj`.
/-- The functor from principally polarized CM lattices to principally polarized lattices which
forgets the action of `𝓞 K`. -/
@[expose, simps obj map_toLinearEquiv]
def forget : PrincipallyPolarizedCMLattice K ⥤ PrincipallyPolarizedLattice.{u} where
  obj V := V.toPrincipallyPolarizedLattice
  map f := ⟨f.toLinearEquiv.restrictScalars ℤ, f.form_map, f.isComplexLinearMap⟩

instance : (forget K).Faithful where
  map_injective h := hom_ext <| LinearEquiv.ext fun x ↦
    congr(PrincipallyPolarizedLattice.Hom.toLinearEquiv $h x)

end PrincipallyPolarizedCMLattice

namespace SkewHermitianCMLine

variable {K}

/-- The principally polarized CM lattice of a skew-hermitian line `(X, b)`: the module `X` with the
complex structure of its CM type and the trace form `-Tr b`. -/
noncomputable abbrev realizationObj (X : SkewHermitianCMLine K) :
    PrincipallyPolarizedCMLattice K where
  carrier := X
  finite := .trans (𝓞 K) X
  free :=
    have := Module.Finite.trans (R := ℤ) (𝓞 K) X
    have := IsReflexive.to_isTorsionFree (𝓞 K) X
    have := Module.IsTorsionFree.trans_faithfulSMul ℤ (𝓞 K) X
    inferInstance
  complexStructure := X.complexStructure
  form := X.traceForm
  isRiemannForm := X.isRiemannForm_traceForm
  commute_complexStructure := X.commute_complexStructure
  form_smul_left := X.traceForm_smul_left

/-- Isometries of skew-hermitian lines are complex linear for the complex structures of their CM
types. -/
theorem isComplexLinearMap_complexStructure {X Y : SkewHermitianCMLine K} (f : X ⟶ Y) :
    IsComplexLinearMap X.complexStructure Y.complexStructure
      ((f.toLinearEquiv.restrictScalars ℤ).toLinearMap.baseChange ℝ) := by
  rw [complexStructure_def, complexStructure_def, cmType_congr f]
  exact Y.cmType.isComplexLinearMap_latticeComplexStructure f.toLinearEquiv.toLinearMap

variable (K) in
-- `realization` is exposed because the statement of `realization_map_toLinearEquiv` typechecks only
-- by unfolding `(realization K).obj`.
/-- **CM realization.** The functor sending a skew-hermitian line `(X, b)` over a CM field to the
principally polarized CM lattice `X`, with the complex structure of its CM type and the trace form
`-Tr b`. -/
@[expose, simps obj map_toLinearEquiv]
noncomputable def realization : SkewHermitianCMLine K ⥤ PrincipallyPolarizedCMLattice K where
  obj := realizationObj
  map f := ⟨f.toLinearEquiv, traceForm_hom_apply_apply f, isComplexLinearMap_complexStructure f⟩

instance : (realization K).Faithful where
  map_injective h := HermitianLine.hom_ext congr(PrincipallyPolarizedCMLattice.Hom.toLinearEquiv $h)

instance : (realization K).Full where
  map_surjective f :=
    ⟨⟨f.toLinearEquiv, form_apply_apply_of_traceForm f.toLinearEquiv.toLinearMap f.form_map⟩, rfl⟩

instance : (realization K).EssSurj where
  mem_essImage V := by
    let X := ofTraceForm V.form V.isRiemannForm.isAlt V.form_smul_left
    have hE : X.traceForm = V.form := traceForm_ofTraceForm ..
    have hJ : V.complexStructure = X.complexStructure :=
      X.eq_complexStructure V.commute_complexStructure (hE ▸ V.isRiemannForm)
    have hid : IsComplexLinearMap X.complexStructure V.complexStructure
        (((LinearEquiv.refl (𝓞 K) V).restrictScalars ℤ).toLinearMap.baseChange ℝ) := by
      rw [PrincipallyPolarizedCMLattice.restrictScalars_refl_toLinearMap, ← hJ]
      exact AlmostComplexStructure.isComplexLinearMap_baseChange_id _
    exact ⟨X, ⟨PrincipallyPolarizedCMLattice.isoMk (.refl _ V) (fun x y ↦ congr($hE x y).symm) hid⟩⟩

/-- **Skew-hermitian lines are principally polarized CM lattices.** The realization functor is an
equivalence between the groupoid of skew-hermitian lines over a CM field `K`, with values in the
inverse different, and the groupoid of principally polarized CM lattices for `K`. -/
instance isEquivalence_realization : (realization K).IsEquivalence where

end SkewHermitianCMLine

end TauCeti.NumberField.IsCMField
