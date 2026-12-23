/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# The map from a `k`-algebra to the stalks of its spectrum

For a `k`-algebra `R`, the scheme `Spec R` lies over `Spec k` (Mathlib's
`AlgebraicGeometry.specOverSpec`), so each of its stalks is a `k`-algebra
(`Scheme.stalkBaseAlgebra`). This file shows that the localization map
`StructureSheaf.toStalk R x` is a `k`-algebra map for that structure, and that at the closed
point of a local ring it is bijective. At the generic point of a domain, the function field, the
`k`-algebra structure factors through `R`.

This lives apart from `TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra` because importing
`specOverSpec` there makes it a second `Over` instance on `Spec k` over itself, which breaks
instance search for `Scheme.Hom.IsOver` in importers of that file.

## Main declarations

* `TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom`: the map from `R` to the stalk of
  `Spec R` at `x`, as a `k`-algebra map.
* `TauCeti.AlgebraicGeometry.StructureSheaf.isLocalization_atPrime_stalk_Spec`: the stalk of
  `Spec R` at `x` is the localization of `R` at the prime ideal of `x`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom_mem_maximalIdeal_iff`: the germ of `r`
  at `x` is a nonunit exactly when `r` lies in the prime ideal of `x`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom_closedPoint_bijective`: for a local
  `k`-algebra `R`, the map to the stalk at the closed point is bijective.
* `TauCeti.AlgebraicGeometry.StructureSheaf.isScalarTower_functionField_Spec`: for a `k`-algebra
  `A` that is a domain, the `k`-algebra structure of the function field of `Spec A` factors
  through `A`.

## References

The scalar tower follows the computation of base scalars in
`QPainleve/AlgebraicGeometry/OrderOfVanishing/Base.lean` from QPainleve
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.StructureSheaf

variable (k : Type u) [CommRing k] (R : CommRingCat.{u}) [Algebra k R]

/-- For a `k`-algebra `R`, the map `StructureSheaf.toStalk R x` from `R` to the stalk of `Spec R`
at `x`, as a `k`-algebra map for the base-ring algebra structure `Scheme.stalkBaseAlgebra` of the
stalk of `Spec R` over `Spec k`. -/
def toStalkAlgHom (x : Spec R) : R →ₐ[k] (Spec R).presheaf.stalk x where
  __ := (StructureSheaf.toStalk R x).hom
  commutes' c := by
    -- `Scheme.fromSpecStalk_comp_over` identifies the stalk's algebra map `k → 𝒪_{Spec R, x}`
    -- with the ring map underlying `Spec 𝒪_{Spec R, x} ⟶ Spec R ⟶ Spec k`, which by
    -- `Spec.fromSpecStalk_eq'` and `specOverSpec_over` is `toStalk R x` composed with
    -- `algebraMap k R`.
    have h := Scheme.fromSpecStalk_comp_over k (Spec R) x
    rw [Spec.fromSpecStalk_eq', specOverSpec_over] at h
    exact congr($(Spec.map_injective ((Spec.map_comp _ _).trans h)) c)

/-- The `k`-algebra map `toStalkAlgHom k R x` is `StructureSheaf.toStalk R x`. -/
@[simp]
lemma coe_toStalkAlgHom (x : Spec R) :
    ⇑(toStalkAlgHom k R x) = StructureSheaf.toStalk R x :=
  (rfl)

/-- The stalk of `Spec R` at `x` as an `R`-algebra, through `Spec R` lying over itself, has algebra
map `StructureSheaf.toStalk R x`. -/
lemma algebraMap_stalk_Spec_apply (x : Spec R) (r : R) :
    algebraMap R ((Spec R).presheaf.stalk x) r = StructureSheaf.toStalk R x r :=
  ((toStalkAlgHom R R x).commutes r).symm

/-- The `k`-algebra structure of the stalk of `Spec R` at `x` factors through `R`. -/
instance isScalarTower_stalk_Spec (x : Spec R) :
    IsScalarTower k R ((Spec R).presheaf.stalk x) :=
  .of_algebraMap_eq fun c ↦ ((toStalkAlgHom k R x).commutes c).symm.trans
    (algebraMap_stalk_Spec_apply R x _).symm

/-- The stalk of `Spec R` at `x` is the localization of `R` at the prime ideal of `x`, for the
`R`-algebra structure `Scheme.stalkBaseAlgebra` coming from `Spec R` lying over itself. -/
instance isLocalization_atPrime_stalk_Spec (x : Spec R) :
    haveI := x.isPrime
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal := by
  have h : Scheme.stalkBaseAlgebra R (Spec R) x = StructureSheaf.stalkAlgebra R x :=
    Algebra.algebra_ext _ _ (algebraMap_stalk_Spec_apply R x)
  rw [h]
  exact StructureSheaf.IsLocalization.to_stalk R x

/-- The germ at `x` of an element `r` of `R` lies in the maximal ideal exactly when `r` lies in the
prime ideal of `x`. -/
lemma toStalkAlgHom_mem_maximalIdeal_iff (x : Spec R) (r : R) :
    toStalkAlgHom k R x r ∈ IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x) ↔
      r ∈ x.asIdeal := by
  have := x.isPrime
  rw [coe_toStalkAlgHom, ← algebraMap_stalk_Spec_apply]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff ((Spec R).presheaf.stalk x) x.asIdeal r

/-- For a local `k`-algebra `R`, the map from `R` to the stalk of `Spec R` at its closed point is
bijective. -/
lemma toStalkAlgHom_closedPoint_bijective [IsLocalRing R] :
    Function.Bijective (toStalkAlgHom k R (IsLocalRing.closedPoint R)) := by
  have h := ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).inv
  rw [stalkClosedPointIso_inv] at h
  exact coe_toStalkAlgHom k R _ ▸ h

/-- For a domain `A` that is a `k`-algebra, the function field of `Spec A`, the stalk at the
generic point, is a `k`-algebra through `A`: the base-ring map is `k → A → K(Spec A)`. -/
instance isScalarTower_functionField_Spec (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] :
    IsScalarTower k A (Spec (.of A)).functionField := by
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_Spec_apply]
  exact StructureSheaf.algebraMap_germ_apply ⊤ (genericPoint (Spec (.of A))) trivial
    (algebraMap k A c)

end TauCeti.AlgebraicGeometry.StructureSheaf

end
