/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Ext.FlatTensor
import TauCeti.Algebra.Homology.Ext.Map.Adjunction

/-!
# `Ext` and flat extension of scalars

Let `S` be a flat `R`-algebra. Extension of scalars `X ↦ S ⊗[R] X` and restriction of scalars
are then adjoint exact functors between `R`-modules and `S`-modules, so Mathlib's
`CategoryTheory.Adjunction.extEquiv` identifies, for an `R`-module `X` and an `S`-module `P`,
```
  Ext_S(S ⊗[R] X, P) ≃ Ext_R(X, P),
```
where on the right `P` is viewed as an `R`-module. This bijection is `R`-linear
(`ModuleCat.extendScalarsExtLinearEquiv`, from Mathlib's `CategoryTheory.Adjunction.extLinearEquiv`)
and natural in both `X` and `P` (`ModuleCat.extendScalarsExtIso`, an isomorphism of functors of the
two variables). On the class `S ⊗[R] e` of an `R`-linear class `e : Ext_R(X, M)` it is `e` followed
by `m ↦ 1 ⊗ m` (`ModuleCat.extendScalarsExtLinearEquiv_mapExactFunctor_comp`).

The comparison is the change-of-rings input for local cohomology along flat ring maps: it turns
the groups `Ext_S(S ⧸ (J S)ⁿ, P)` into the groups `Ext_R(R ⧸ Jⁿ, P)`.
-/

public section

noncomputable section

open CategoryTheory Limits Abelian
open scoped ModuleCat.Algebra TensorProduct

universe u

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For a flat `R`-algebra `S`, an `R`-module `X` and an `S`-module `P`, the `R`-linear bijection
`Ext_S(S ⊗[R] X, P) ≃ Ext_R(X, P)` given by the adjunction between extension and restriction of
scalars. It is Mathlib's `CategoryTheory.Adjunction.extLinearEquiv`, with the `R`-module structure
of the source written as the restriction of scalars of its `S`-module structure. -/
def extendScalarsExtLinearEquiv (X : ModuleCat.{u} R) (P : ModuleCat.{u} S) (n : ℕ) :
    (restrictScalars (algebraMap R S)).obj
        (of S (Ext ((extendScalars (algebraMap R S)).obj X) P n)) ≃ₗ[R]
      Ext X ((restrictScalars (algebraMap R S)).obj P) n :=
  letI : (restrictScalars (algebraMap R S)).Linear R :=
    inferInstanceAs ((restrictScalars (Algebra.ofId R S).toRingHom).Linear R)
  AddEquiv.toLinearEquiv (extendRestrictScalarsAdj (algebraMap R S)).extEquiv fun r x ↦ by
    -- On the restriction of scalars `r` acts as `algebraMap R S r`, while `extLinearEquiv` is
    -- linear for the action of `r` through the `R`-linear structure of `S`-modules
    -- (`ModuleCat.Algebra`). Both actions are composition with multiplication by `r` on `P`
    -- (`Ext.smul_eq_comp_mk₀`), and these two endomorphisms of `P` agree (`algebraMap_smul`).
    have h (y : Ext ((extendScalars (algebraMap R S)).obj X) P n) :
        algebraMap R S r • y = r • y := by
      rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀]
      exact congrArg (fun f ↦ y.comp (Ext.mk₀ f) (add_zero n))
        (hom_ext (LinearMap.ext fun p ↦ (algebraMap_smul S r p).symm))
    exact (congrArg _ (h x)).trans
      (((extendRestrictScalarsAdj (algebraMap R S)).extLinearEquiv R).map_smul r x)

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

/-- For `e : Extⁱ_R(X, M)`, the adjunction bijection `ModuleCat.extendScalarsExtLinearEquiv` sends
`S ⊗[R] e`, written with the target `S ⊗[R] M`, to `e` followed by `m ↦ 1 ⊗ m`
(`ModuleCat.tensorExt`), written with the target `S ⊗[R] M` viewed as an `R`-module. -/
theorem extendScalarsExtLinearEquiv_mapExactFunctor_comp {X M : ModuleCat.{u} R} {n : ℕ}
    (e : Ext X M n) :
    extendScalarsExtLinearEquiv X (of S (S ⊗[R] M)) n
      ((e.mapExactFunctor (extendScalars (algebraMap R S))).comp
        (Ext.mk₀ (extendScalarsAlgebraMapIso M).hom) (add_zero n)) =
      (tensorExt S X M n (1 ⊗ₜ e)).comp
        (Ext.mk₀ (restrictScalarsAlgebraMapIso (S := S) (S ⊗[R] M)).inv) (add_zero n) := by
  rw [extendScalarsExtLinearEquiv_apply, Adjunction.extEquiv_naturality_right₀,
    Adjunction.extEquiv_mapExactFunctor, tensorExt_tmul, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  -- both maps `M ⟶ S ⊗[R] M` send `m` to `1 ⊗ m`
  congr 2
  ext m
  exact (extendScalarsAlgebraMapIso_hom_tmul M 1 m).trans
    (restrictScalarsAlgebraMapIso_inv_apply (S := S) (S ⊗[R] M) _).symm

end ModuleCat
