/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent

/-!
# The transfer on projective `K₀` along a homomorphism into a finite product

Let `f : R →+* Π j, S j` be a homomorphism of possibly noncommutative rings into a finite product,
making the product a finite projective left `R`-module. A module `M` over the product is the product
of its extensions of scalars `S j ⊗ M` along the evaluations
(`TauCeti.BalancedExtension.piEvalEquiv`), so the transfer along `f` is the sum of the transfers
along the components `R → S j` of `f`:

```text
f_* x = ∑ j, (evⱼ ∘ f)_* (evⱼ^* x).
```

The empty product is included: the transfer from the zero ring is zero.

## Main results

* `RingHom.finiteProjectiveModulesK0Restrict_pi`: the transfer along a homomorphism into a finite
  product is the sum of the transfers along its components, with
  `RingHom.finiteProjectiveModulesK0Restrict_algebraMap_pi` its form for a product of algebras.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2.8, for
  the transfer on `K₀`, and Examples 2.1.2–2.1.4 for `K₀` of a finite product of rings.
-/

public section

open CategoryTheory TauCeti

universe u

namespace RingHom

variable {J : Type} [Fintype J] {R : Type u} {S : J → Type u} [Ring R] [∀ j, Ring (S j)]
  (f : R →+* ∀ j, S j)
  (hfin : letI := f.toModule; Module.Finite R (∀ j, S j))
  (hproj : letI := f.toModule; Module.Projective R (∀ j, S j))
  (hfin' : ∀ j, letI := ((Pi.evalRingHom S j).comp f).toModule; Module.Finite R (S j))
  (hproj' : ∀ j, letI := ((Pi.evalRingHom S j).comp f).toModule; Module.Projective R (S j))

/-- **The transfer from a finite product of rings.** The transfer along `f : R →+* Π j, S j` is the
sum over `j` of extension of scalars along the evaluation at `j` followed by the transfer along the
component `R → S j` of `f`. -/
theorem finiteProjectiveModulesK0Restrict_pi
    (x : SplitK0.{u} (finiteProjectiveModules (∀ j, S j)).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj x =
      ∑ j, ((Pi.evalRingHom S j).comp f).finiteProjectiveModulesK0Restrict (hfin' j) (hproj' j)
        (SplitK0.map.{u, u} (Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars x) := by
  suffices h : f.finiteProjectiveModulesK0Restrict hfin hproj =
      ∑ j, (((Pi.evalRingHom S j).comp f).finiteProjectiveModulesK0Restrict (hfin' j)
        (hproj' j)).comp (SplitK0.map.{u, u}
          (Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars) by
    simpa using DFunLike.congr_fun h x
  refine SplitK0.hom_ext fun M ↦ ?_
  -- `r : R` acts on `M` as `f r` and on `S j ⊗ M` as `f r j`, so `M ≃ Π j, S j ⊗ M` is `R`-linear
  let e : (ModuleCat.restrictScalars f).obj M.obj ≃ₗ[R]
      ∀ j, (ModuleCat.restrictScalars ((Pi.evalRingHom S j).comp f)).obj
        (ModuleCat.of (S j) (BalancedExtension (Pi.evalRingHom S j) M.obj)) :=
    { (BalancedExtension.piEvalEquiv M.obj).toAddEquiv with
      map_smul' := fun r m ↦ (BalancedExtension.piEvalEquiv M.obj).map_smul (f r) m }
  -- the finite projective modules in the statement have these underlying modules
  let e' (j : J) := (((Pi.evalRingHom S j).comp f).finiteProjectiveModulesRestrictScalarsCompιIso
      (hfin' j) (hproj' j)).app ((Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars.obj M) ≪≫
    (ModuleCat.restrictScalars _).mapIso
      (eqToIso ((Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars_obj_obj M))
  have h := SplitK0.of_eq_sum_of_linearEquiv_pi
    (X := (f.finiteProjectiveModulesRestrictScalars hfin hproj).obj M)
    (fun j ↦ (((Pi.evalRingHom S j).comp f).finiteProjectiveModulesRestrictScalars (hfin' j)
      (hproj' j)).obj ((Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars.obj M))
    (((f.finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).app M).toLinearEquiv ≪≫ₗ e ≪≫ₗ
      LinearEquiv.piCongrRight fun j ↦ (e' j).symm.toLinearEquiv)
  simpa using h

/-- **The transfer from a finite product of algebras.** For a finite family of algebras `S j` over a
commutative ring `R`, the transfer from `Π j, S j` to `R` is the sum over `j` of extension of
scalars to `S j` followed by the transfer from `S j` to `R`. -/
theorem finiteProjectiveModulesK0Restrict_algebraMap_pi {R : Type u} [CommRing R]
    [∀ j, Algebra R (S j)]
    (hfin : letI := (algebraMap R (∀ j, S j)).toModule; Module.Finite R (∀ j, S j))
    (hproj : letI := (algebraMap R (∀ j, S j)).toModule; Module.Projective R (∀ j, S j))
    (hfin' : ∀ j, letI := (algebraMap R (S j)).toModule; Module.Finite R (S j))
    (hproj' : ∀ j, letI := (algebraMap R (S j)).toModule; Module.Projective R (S j))
    (x : SplitK0.{u} (finiteProjectiveModules (∀ j, S j)).FullSubcategory) :
    (algebraMap R (∀ j, S j)).finiteProjectiveModulesK0Restrict hfin hproj x =
      ∑ j, (algebraMap R (S j)).finiteProjectiveModulesK0Restrict (hfin' j) (hproj' j)
        (SplitK0.map.{u, u} (Pi.evalRingHom S j).finiteProjectiveModulesExtendScalars x) :=
  -- the component `R → S j` of the structure map of the product is that of `S j` by definition
  (algebraMap R (∀ j, S j)).finiteProjectiveModulesK0Restrict_pi hfin hproj hfin' hproj' x

end RingHom
