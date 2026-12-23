/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# `Ext` and flat extension of scalars

Let `S` be a flat `R`-algebra. Extension of scalars `X ↦ S ⊗[R] X` and restriction of scalars
are then adjoint exact functors between `R`-modules and `S`-modules, so Mathlib's
`CategoryTheory.Adjunction.extEquiv` identifies, for an `R`-module `X` and an `S`-module `P`,
```
  Ext_S(S ⊗[R] X, P) ≃ Ext_R(X, P),
```
where on the right `P` is viewed as an `R`-module. This bijection is `R`-linear
(`ModuleCat.extendScalarsExtLinearEquiv`) and natural in both `X` and `P`
(`ModuleCat.extendScalarsExtIso`, an isomorphism of functors of the two variables).

The comparison is the change-of-rings input for local cohomology along flat ring maps: it turns
the groups `Ext_S(S ⧸ (J S)ⁿ, P)` into the groups `Ext_R(R ⧸ Jⁿ, P)`.
-/

public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For a flat `R`-algebra `S`, an `R`-module `X` and an `S`-module `P`, the `R`-linear bijection
`Ext_S(S ⊗[R] X, P) ≃ Ext_R(X, P)` given by the adjunction between extension and restriction of
scalars. -/
def extendScalarsExtLinearEquiv (X : ModuleCat.{u} R) (P : ModuleCat.{u} S) (n : ℕ) :
    (restrictScalars (algebraMap R S)).obj
        (of S (Ext ((extendScalars (algebraMap R S)).obj X) P n)) ≃ₗ[R]
      Ext X ((restrictScalars (algebraMap R S)).obj P) n :=
  AddEquiv.toLinearEquiv (extendRestrictScalarsAdj (algebraMap R S)).extEquiv fun r x ↦ by
    -- `r` acts on the restriction of scalars through `algebraMap R S r`; the statement is
    -- restated for `Ext` classes, whose type carries the `S`-module structure.
    have key (y : Ext ((extendScalars (algebraMap R S)).obj X) P n) :
        (extendRestrictScalarsAdj (algebraMap R S)).extEquiv (algebraMap R S r • y) =
          r • (extendRestrictScalarsAdj (algebraMap R S)).extEquiv y := by
      rw [Ext.smul_eq_comp_mk₀, Adjunction.extEquiv_naturality_right₀, Ext.smul_eq_comp_mk₀]
      -- restriction of scalars sends multiplication by `algebraMap R S r` to multiplication by `r`
      congr 2
    exact key x

/-- `ModuleCat.extendScalarsExtLinearEquiv` is the adjunction bijection. -/
@[simp]
theorem extendScalarsExtLinearEquiv_apply (X : ModuleCat.{u} R) (P : ModuleCat.{u} S) (n : ℕ)
    (x : Ext ((extendScalars (algebraMap R S)).obj X) P n) :
    extendScalarsExtLinearEquiv X P n x = (extendRestrictScalarsAdj (algebraMap R S)).extEquiv x :=
  (rfl)

/-- The inverse of `ModuleCat.extendScalarsExtLinearEquiv` is the inverse adjunction bijection. -/
@[simp]
theorem extendScalarsExtLinearEquiv_symm_apply (X : ModuleCat.{u} R) (P : ModuleCat.{u} S)
    (n : ℕ) (y : Ext X ((restrictScalars (algebraMap R S)).obj P) n) :
    (extendScalarsExtLinearEquiv X P n).symm y =
      (extendRestrictScalarsAdj (algebraMap R S)).extEquiv.symm y :=
  (rfl)

/-- For a flat `R`-algebra `S`, the bijections `Ext_S(S ⊗[R] X, P) ≃ Ext_R(X, P)`
(`ModuleCat.extendScalarsExtLinearEquiv`) as an isomorphism of functors of the `R`-module `X` and
the `S`-module `P`. -/
def extendScalarsExtIso (n : ℕ) :
    (extendScalars.{u, u, u} (algebraMap R S)).op ⋙ linearExtFunctor S (ModuleCat.{u} S) n ⋙
        (Functor.whiskeringRight _ _ _).obj (restrictScalars (algebraMap R S)) ≅
      linearExtFunctor R (ModuleCat.{u} R) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (restrictScalars (algebraMap R S)) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun P ↦ (extendScalarsExtLinearEquiv X.unop P n).toModuleIso)
      fun {_ _} g ↦ by
        ext x
        exact (extendRestrictScalarsAdj (algebraMap R S)).extEquiv_naturality_right₀ x g)
    fun {_ _} f ↦ by
      ext P x
      exact (extendRestrictScalarsAdj (algebraMap R S)).extEquiv_naturality_left₀ f.unop x

/-- The components of `ModuleCat.extendScalarsExtIso` are the adjunction bijections. -/
theorem extendScalarsExtIso_hom_app_app_apply (n : ℕ) (X : (ModuleCat.{u} R)ᵒᵖ)
    (P : ModuleCat.{u} S) (x : Ext ((extendScalars (algebraMap R S)).obj X.unop) P n) :
    (((extendScalarsExtIso n).hom.app X).app P) x =
      (extendRestrictScalarsAdj (algebraMap R S)).extEquiv x :=
  (rfl)

/-- The components of the inverse of `ModuleCat.extendScalarsExtIso` are the inverse adjunction
bijections. -/
theorem extendScalarsExtIso_inv_app_app_apply (n : ℕ) (X : (ModuleCat.{u} R)ᵒᵖ)
    (P : ModuleCat.{u} S) (y : Ext X.unop ((restrictScalars (algebraMap R S)).obj P) n) :
    (((extendScalarsExtIso n).inv.app X).app P) y =
      (extendRestrictScalarsAdj (algebraMap R S)).extEquiv.symm y :=
  (rfl)

end ModuleCat
