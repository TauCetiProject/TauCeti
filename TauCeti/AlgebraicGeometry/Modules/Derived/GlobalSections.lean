/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.GlobalSections

/-!
# Derived global sections over a base ring

Let `X` be a scheme over a commutative ring `R`. Global sections, with `R` acting through
`X → Spec R`, form an additive functor `Γ_R(X, -) : 𝒪_X-Mod ⥤ R-Mod`
(`AlgebraicGeometry.Scheme.Modules.globalSectionsBaseFunctor`). Its unbounded right
derived functor is derived global sections over the base,

`RΓ(X, -) : D(𝒪_X) ⥤ D(R)`

(`AlgebraicGeometry.Scheme.Modules.derivedGlobalSections`), computed on K-injective
replacements. For a sheaf of modules `F`, the object `RΓ(X, F[0])` of `D(R)` is the cohomology
complex of `F` over the base.

The main result identifies its cohomology with the base-linear sheaf cohomology of
`TauCeti.AlgebraicGeometry.Scheme.Modules.integerCoherentCohomologyFunctor`, in every integer
degree and naturally in the coefficient sheaf:

`Hⁱ(RΓ(X, F[0])) ≅ Hⁱ(X, F)` as `R`-modules, and `Hⁱ(RΓ(X, F[0])) = 0` for `i < 0`

(`AlgebraicGeometry.Scheme.Modules.derivedGlobalSectionsHomologyIso`). It is built from
the classical statement that the right derived functors of `Γ_R(X, -)` are the cohomology
modules, `RⁿΓ_R(X, F) ≅ Hⁿ(X, F)` linearly over `R`
(`AlgebraicGeometry.Scheme.Modules.rightDerivedGlobalSectionsBaseFunctorIso`). In degree
zero the identification sends a global section to its class in `H⁰(X, F)`
(`derivedGlobalSectionsHomologyIso_hom_app_rightDerivedFunctorSingleUnit`).

No hypothesis on `X` or on the coefficients is needed.

The functor `Γ_R(X, -)` is left exact
(`AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_globalSectionsBaseFunctor`), and a sheaf of
modules without cohomology in positive degrees, for instance a flasque one, is right acyclic for it
(`AlgebraicGeometry.Scheme.Modules.isRightAcyclic_globalSectionsBaseFunctor`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section III.2.
* [Stacks Project, Section 20.28 (Tag 079V)](https://stacks.math.columbia.edu/tag/079V),
  Cohomology of unbounded complexes.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Opposite
open AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Global sections as modules over the base ring preserve finite limits. -/
instance preservesFiniteLimits_globalSectionsBaseFunctor :
    PreservesFiniteLimits (globalSectionsBaseFunctor R X) := by
  have : PreservesFiniteLimits
      (globalSectionsBaseFunctor R X ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    -- Both functors send `M` to the abelian group `Γ(X, M)`, by definition.
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
      forget₂ (ModuleCat Γ(X, ⊤)) AddCommGrpCat.{u}))
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- **Derived global sections over the base ring**, `RΓ(X, -) : D(𝒪_X) ⥤ D(R)`, for a scheme
`X` over `R`: the right derived functor of `Γ_R(X, -)` on unbounded complexes, computed on
K-injective replacements. -/
abbrev derivedGlobalSections : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (globalSectionsBaseFunctor R X).rightDerivedFunctor

/-- Derived global sections of a sheaf placed in degree zero have no cohomology in negative
degrees. -/
instance (M : X.Modules) :
    ((derivedGlobalSections R X).obj ((singleFunctor X.Modules 0).obj M)).IsGE 0 :=
  (globalSectionsBaseFunctor R X).isGE_rightDerivedFunctor_obj_singleFunctor_obj M

/-- **The cohomology of derived global sections is sheaf cohomology**: for a sheaf of modules `M`
on a scheme `X` over `R`, `Hⁱ(RΓ(X, M[0])) ≅ Hⁱ(X, M)` as `R`-modules in every integer degree
`i`, naturally in `M`, where `Hⁱ(X, M)` is zero for `i < 0`. -/
def derivedGlobalSectionsHomologyIso (i : ℤ) :
    singleFunctor X.Modules 0 ⋙ derivedGlobalSections R X ⋙
        homologyFunctor (ModuleCat.{u} R) i ≅ integerCoherentCohomologyFunctor R X i :=
  match i with
  | .ofNat n =>
    (globalSectionsBaseFunctor R X).rightDerivedFunctorHomologyIso n ≪≫
      rightDerivedGlobalSectionsBaseFunctorIso R X n
  | .negSucc n =>
    IsZero.iso
      (Functor.isZero _ fun _ ↦ isZero_of_isGE _ 0 _ (Int.negSucc_lt_zero n))
      (Functor.isZero _ fun M ↦ Functor.zero_obj M)

/-- In natural degrees, `derivedGlobalSectionsHomologyIso` is the identification
`Hⁿ(RΓ(X, M[0])) ≅ RⁿΓ_R(X, M)` followed by `rightDerivedGlobalSectionsBaseFunctorIso`. -/
theorem derivedGlobalSectionsHomologyIso_natCast (n : ℕ) :
    derivedGlobalSectionsHomologyIso R X n =
      (globalSectionsBaseFunctor R X).rightDerivedFunctorHomologyIso n ≪≫
        rightDerivedGlobalSectionsBaseFunctorIso R X n :=
  (rfl)

/-- **In degree zero the comparison is the identification of `H⁰` with global sections**: the map
`Γ_R(X, M) ≅ H⁰(Γ_R(X, M)[0]) ⟶ H⁰(RΓ(X, M[0]))` induced by the comparison
`Γ_R(X, M)[0] ⟶ RΓ(X, M[0])`, followed by `derivedGlobalSectionsHomologyIso`, sends a global
section to its class in `H⁰(X, M)`. -/
@[simp↓]
theorem derivedGlobalSectionsHomologyIso_hom_app_rightDerivedFunctorSingleUnit (M : X.Modules)
    (s : (globalSectionsBaseFunctor R X).obj M) :
    ((derivedGlobalSectionsHomologyIso R X 0).hom.app M).hom
        (((homologyFunctor (ModuleCat.{u} R) 0).map
          (((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleUnit 0).app M)).hom
          (((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).inv.app
            ((globalSectionsBaseFunctor R X).obj M)).hom s)) =
      (cohomologyZeroEquiv M).symm s := by
  rw [← rightDerivedGlobalSectionsBaseFunctorIso_hom_app_toRightDerivedZero_app,
    Functor.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit]
  -- `((0 : ℕ) : ℤ)` and `(0 : ℤ)` are the same integer by definition.
  have h : derivedGlobalSectionsHomologyIso R X 0 =
      (globalSectionsBaseFunctor R X).rightDerivedFunctorHomologyIso 0 ≪≫
        rightDerivedGlobalSectionsBaseFunctorIso R X 0 :=
    derivedGlobalSectionsHomologyIso_natCast R X 0
  rw [h]
  -- Both sides apply the same three morphisms to `s`.
  rfl

variable {X} in
/-- A sheaf of modules without cohomology in positive degrees is right acyclic for global sections,
as modules over the base ring. -/
theorem isRightAcyclic_globalSectionsBaseFunctor (M : X.Modules)
    [h : ∀ n, Subsingleton (Cohomology M (n + 1))] :
    (globalSectionsBaseFunctor R X).IsRightAcyclic M :=
  (Functor.isRightAcyclic_iff _ _).2 fun n ↦
    (@ModuleCat.isZero_of_subsingleton R _ (.of R (Cohomology M (n + 1))) (h n)).of_iso
      ((rightDerivedGlobalSectionsBaseFunctorIso R X (n + 1)).app M)

end AlgebraicGeometry.Scheme.Modules
