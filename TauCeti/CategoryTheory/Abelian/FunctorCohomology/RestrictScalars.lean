/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Restriction of scalars on the cohomology of module-valued coefficients

For module-valued coefficients `Φ : C ⥤ ModuleCat S` and a ring map `f : S' →+* S`, restricting
scalars along `f` does not change the underlying abelian-group functor
(`CategoryTheory.Functor.moduleCoeff_comp_restrictScalars`). So the two cohomology groups
`Extⁿ(N, Φ ⋙ restrictScalars f)` and `Extⁿ(N, Φ)` are the same group, and `S'` acts on the first
through `f`.

This is used with `f := ULift.ringEquiv`, to change the scalar ring `ℤ_ℓ` of `ℓ`-adic coefficients
to `ULift ℤ_ℓ`, which lies in the universe of the coefficients (as the monoidal structure of
`ModuleCat` needs for base change).

## Main definitions

* `CategoryTheory.Functor.extWithActionRestrictScalarsAddEquiv Φ f N n` and
  `CategoryTheory.Functor.extWithActionRestrictScalars Φ f N n`: the identity of
  `Extⁿ(N, moduleCoeff Φ)`, from the cohomology with scalars restricted along `f` to the
  cohomology of `Φ`, as an additive equivalence and as an `f`-semilinear map. The latter is
  `TauCeti.Abelian.ExtWithAction.restrictScalars` for the actions of `Φ` and of its restriction.

## Main results

* `CategoryTheory.Functor.extWithActionRestrictScalars_bijective`: this map is bijective.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian

namespace CategoryTheory.Functor

universe t w v u

variable {C : Type u} [Category.{v} C] {S S' : Type*} [Ring S] [Ring S']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The identity of `Extⁿ(N, moduleCoeff Φ)`, as an additive equivalence from the cohomology of `Φ`
with scalars restricted along `f` to the cohomology of `Φ`. -/
noncomputable def extWithActionRestrictScalarsAddEquiv (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n ≃+
      ExtWithAction (moduleScalarAction Φ) N n :=
  -- the two `Ext` groups agree by `moduleCoeff_comp_restrictScalars`, which holds by `rfl`
  (ExtWithAction.toExt _).trans
    ((AddEquiv.refl (Ext N (moduleCoeff Φ) n) :
      Ext N (moduleCoeff (Φ ⋙ ModuleCat.restrictScalars.{w} f)) n ≃+ Ext N (moduleCoeff Φ) n).trans
      (ExtWithAction.toExt _).symm)

/-- `extWithActionRestrictScalarsAddEquiv` does not change the underlying `Ext` class. -/
@[simp]
theorem toExt_extWithActionRestrictScalarsAddEquiv (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n) :
    ExtWithAction.toExt _ (extWithActionRestrictScalarsAddEquiv Φ f N n x) =
      ExtWithAction.toExt _ x :=
  AddEquiv.apply_symm_apply _ _

/-- The inverse of `extWithActionRestrictScalarsAddEquiv` does not change the underlying `Ext`
class. -/
@[simp]
theorem toExt_extWithActionRestrictScalarsAddEquiv_symm (Φ : C ⥤ ModuleCat.{w} S)
    (f : S' →+* S) (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : ExtWithAction (moduleScalarAction Φ) N n) :
    ExtWithAction.toExt _ ((extWithActionRestrictScalarsAddEquiv Φ f N n).symm x) =
      ExtWithAction.toExt _ x :=
  AddEquiv.apply_symm_apply _ _

/-- The identity of `Extⁿ(N, moduleCoeff Φ)`, from the cohomology of `Φ` with scalars restricted
along `f` to the cohomology of `Φ`; it is `f`-semilinear. -/
noncomputable def extWithActionRestrictScalars (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n →ₛₗ[f]
      ExtWithAction (moduleScalarAction Φ) N n :=
  -- the action of `Φ ⋙ restrictScalars f` is on `moduleCoeff Φ`, by
  -- `moduleCoeff_comp_restrictScalars`, which holds by `rfl`
  ExtWithAction.restrictScalars (moduleScalarAction Φ) f
    (moduleScalarAction_comp_restrictScalars Φ f) N n

/-- `extWithActionRestrictScalars` does not change the underlying `Ext` class. -/
@[simp]
theorem toExt_extWithActionRestrictScalars (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n) :
    ExtWithAction.toExt _ (extWithActionRestrictScalars Φ f N n x) = ExtWithAction.toExt _ x :=
  ExtWithAction.toExt_restrictScalars _ _ _ _ _ x

/-- `extWithActionRestrictScalars` is bijective: it is the identity of `Extⁿ(N, moduleCoeff Φ)`. -/
theorem extWithActionRestrictScalars_bijective (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (extWithActionRestrictScalars Φ f N n) :=
  ExtWithAction.restrictScalars_bijective _ _ _ _ _

end CategoryTheory.Functor
