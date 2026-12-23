/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# Local systems of modules as local systems of abelian groups

Restricting scalars along `ℤ → R` regards a local system of `R`-modules as a local system of
abelian groups (`TauCeti.LocalCoefficientSystem.restrictScalarsInt`). This commutes with pullback
along continuous maps (`TauCeti.LocalCoefficientSystem.pullbackRestrictScalarsIntIso`), with the
identity on every fibre.

## Main definitions

* `TauCeti.LocalCoefficientSystem.restrictScalarsInt`: a local system of `R`-modules regarded as a
  local system of abelian groups.
* `TauCeti.LocalCoefficientSystem.pullbackRestrictScalarsIntIso`: restricting scalars to `ℤ`
  commutes with pullback.
-/

public section

noncomputable section

open CategoryTheory

universe u w v₁ v₂

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R]

/-- The local system `L` regarded as a local system of abelian groups. -/
abbrev restrictScalarsInt {X : TopCat.{v₁}} (L : LocalCoefficientSystem.{u, v₁, w} R X) :
    LocalCoefficientSystem.{0, v₁, w} ℤ X :=
  L ⋙ ModuleCat.restrictScalars (algebraMap ℤ R)

section Pullback

variable {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
  (L : LocalCoefficientSystem.{u, v₂, w} R Y)

/-- Pulling back `L` regarded as a local system of abelian groups is pulling back `L` and then
regarding it as a local system of abelian groups. -/
def pullbackRestrictScalarsIntIso :
    (pullback f).obj (restrictScalarsInt L) ≅ restrictScalarsInt ((pullback f).obj L) :=
  Iso.refl _

/-- `TauCeti.LocalCoefficientSystem.pullbackRestrictScalarsIntIso` is the identity on fibres. -/
-- Not `@[simp]`: the left-hand side is not in simp normal form, since `simp` rewrites the fibre of
-- the pulled-back system by `pullback_obj_obj`; use `rw`.
theorem pullbackRestrictScalarsIntIso_hom_app_apply (x : FundamentalGroupoid X)
    (a : ((pullback f).obj (restrictScalarsInt L)).obj x) :
    (pullbackRestrictScalarsIntIso f L).hom.app x a = a :=
  (rfl)

/-- The inverse of `TauCeti.LocalCoefficientSystem.pullbackRestrictScalarsIntIso` is the identity
on fibres. -/
-- Not `@[simp]`, for the same reason as `pullbackRestrictScalarsIntIso_hom_app_apply`.
theorem pullbackRestrictScalarsIntIso_inv_app_apply (x : FundamentalGroupoid X)
    (a : (restrictScalarsInt ((pullback f).obj L)).obj x) :
    (pullbackRestrictScalarsIntIso f L).inv.app x a = a :=
  (rfl)

end Pullback

end TauCeti.LocalCoefficientSystem
