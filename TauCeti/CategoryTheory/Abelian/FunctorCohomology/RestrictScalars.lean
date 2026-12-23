/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Restriction of scalars on the cohomology of module-valued coefficients

For a ring map `f : S' →+* S` and module-valued coefficients `Φ : C ⥤ ModuleCat S`, restricting
scalars along `f` does not change the underlying abelian-group functor:
`moduleCoeff (Φ ⋙ ModuleCat.restrictScalars f) = moduleCoeff Φ`. So the two cohomology groups
`Extⁿ(N, Φ ⋙ restrictScalars f)` and `Extⁿ(N, Φ)` are the same group, and `S'` acts on the first
through `f`.

This is used with `f := ULift.ringEquiv`, to change the scalar ring `ℤ_ℓ` of `ℓ`-adic coefficients
to `ULift ℤ_ℓ`, which lies in the universe of the coefficients (as the monoidal structure of
`ModuleCat` needs for base change).

## Main definitions

* `CategoryTheory.Functor.extWithActionRestrictScalarsAddEquiv f Φ N n` and
  `CategoryTheory.Functor.extWithActionRestrictScalars f Φ N n`: the identity of
  `Extⁿ(N, moduleCoeff Φ)`, from the cohomology with scalars restricted along `f` to the
  cohomology of `Φ`, as an additive equivalence and as an `f`-semilinear map.

## Main results

* `CategoryTheory.Functor.bijective_extWithActionRestrictScalars`: this map is bijective.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian

namespace CategoryTheory.Functor

universe t w v u

variable {C : Type u} [Category.{v} C] {S S' : Type*} [Ring S] [Ring S']

/-- Restricting scalars does not change the underlying abelian-group functor. -/
theorem moduleCoeff_comp_restrictScalars (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S) :
    moduleCoeff (Φ ⋙ ModuleCat.restrictScalars.{w} f) = moduleCoeff Φ :=
  -- `ModuleCat.restrictScalars f` keeps the underlying abelian group of each module
  rfl

/-- The scalar action restricted along `f` is the scalar action of `Φ` composed with `f`. -/
theorem moduleScalarAction_comp_restrictScalars (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S)
    (s : S') :
    moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f) s = moduleScalarAction Φ (f s) :=
  End.ext (by
    ext c x
    exact (moduleScalarAction_app_apply _ s c x).trans
      (moduleScalarAction_app_apply Φ (f s) c x).symm)

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The identity of `Extⁿ(N, moduleCoeff Φ)`, as an additive equivalence from the cohomology of `Φ`
with scalars restricted along `f` to the cohomology of `Φ`. -/
noncomputable def extWithActionRestrictScalarsAddEquiv (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n ≃+
      ExtWithAction (moduleScalarAction Φ) N n :=
  -- the two `Ext` groups agree by `moduleCoeff_comp_restrictScalars`
  (ExtWithAction.toExt _).trans
    ((AddEquiv.refl (Ext N (moduleCoeff Φ) n) :
      Ext N (moduleCoeff (Φ ⋙ ModuleCat.restrictScalars.{w} f)) n ≃+ Ext N (moduleCoeff Φ) n).trans
      (ExtWithAction.toExt _).symm)

/-- `extWithActionRestrictScalarsAddEquiv` does not change the underlying `Ext` class. -/
@[simp]
theorem toExt_extWithActionRestrictScalarsAddEquiv (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n) :
    ExtWithAction.toExt _ (extWithActionRestrictScalarsAddEquiv f Φ N n x) =
      ExtWithAction.toExt _ x :=
  AddEquiv.apply_symm_apply _ _

/-- The identity of `Extⁿ(N, moduleCoeff Φ)`, from the cohomology of `Φ` with scalars restricted
along `f` to the cohomology of `Φ`; it is `f`-semilinear. -/
noncomputable def extWithActionRestrictScalars (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    ExtWithAction (moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f)) N n →ₛₗ[f]
      ExtWithAction (moduleScalarAction Φ) N n where
  __ := (extWithActionRestrictScalarsAddEquiv f Φ N n).toAddMonoidHom
  map_smul' s x := by
    apply (ExtWithAction.toExt (moduleScalarAction Φ)).injective
    simp only [AddMonoidHom.toFun_eq_coe, AddEquiv.coe_toAddMonoidHom, ExtWithAction.toExt_smul,
      toExt_extWithActionRestrictScalarsAddEquiv]
    rw [moduleScalarAction_comp_restrictScalars]
    -- both sides are now the action of `moduleScalarAction Φ (f s)` on the same `Ext` class
    rfl

/-- `extWithActionRestrictScalars` is bijective: it is the identity of `Extⁿ(N, moduleCoeff Φ)`. -/
theorem bijective_extWithActionRestrictScalars (f : S' →+* S) (Φ : C ⥤ ModuleCat.{w} S)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (extWithActionRestrictScalars f Φ N n) :=
  (extWithActionRestrictScalarsAddEquiv f Φ N n).bijective

end CategoryTheory.Functor
