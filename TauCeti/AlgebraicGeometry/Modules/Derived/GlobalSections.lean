/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Scalars
public import TauCeti.AlgebraicGeometry.Cohomology.Integer
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Zero

/-!
# Derived global sections over a base ring

Let `X` be a scheme over a commutative ring `R`. Global sections, with `R` acting through
`X → Spec R`, form an additive functor `Γ_R(X, -) : 𝒪_X-Mod ⥤ R-Mod`
(`TauCeti.AlgebraicGeometry.Scheme.Modules.globalSectionsBaseFunctor`). Its unbounded right
derived functor is derived global sections over the base,

`RΓ(X, -) : D(𝒪_X) ⥤ D(R)`

(`TauCeti.AlgebraicGeometry.Scheme.Modules.derivedGlobalSections`), computed on K-injective
replacements. For a sheaf of modules `F`, the object `RΓ(X, F[0])` of `D(R)` is the cohomology
complex of `F` over the base: over a discrete valuation ring `O`, it is the integral complex in
`D(O)` whose finite-coefficient reductions are compared with cohomology over `O ⧸ (ϖⁿ)`.

The main result identifies its cohomology with the base-linear sheaf cohomology of
`TauCeti.AlgebraicGeometry.Scheme.Modules.integerCoherentCohomologyFunctor`, in every integer
degree and naturally in the coefficient sheaf:

`Hⁱ(RΓ(X, F[0])) ≅ Hⁱ(X, F)` as `R`-modules, and `Hⁱ(RΓ(X, F[0])) = 0` for `i < 0`

(`TauCeti.AlgebraicGeometry.Scheme.Modules.derivedGlobalSectionsHomologyIso`). Underlying it is
the classical statement that the right derived functors of `Γ_R(X, -)` are the cohomology
modules, `RⁿΓ_R(X, F) ≅ Hⁿ(X, F)` linearly over `R`
(`TauCeti.AlgebraicGeometry.Scheme.Modules.rightDerivedGlobalSectionsBaseFunctorIso`). In degree
zero both identifications send a global section to its class in `H⁰(X, F)`
(`rightDerivedGlobalSectionsBaseFunctorIso_hom_app_toRightDerivedZero_app` and
`derivedGlobalSectionsHomologyIso_hom_app_rightDerivedFunctorSingleUnit`).

No hypothesis on `X` or on the coefficients is needed.

## Implementation notes

`Γ_R(X, -)` is pushforward along `f : X ⟶ Spec R` followed by sections over `Spec R` as an
`R`-module, which is exact. Its right derived functors are therefore the sections over `Spec R`
of the presheaf of modules `U ↦ Hⁿ(f⁻¹ U, F)`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheaf`), on which the action of `R` is already
identified with its action on cohomology.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section III.2 and
  Proposition III.8.1.
* [Stacks Project, Section 20.28 (Tag 079V)](https://stacks.math.columbia.edu/tag/079V),
  Cohomology of unbounded complexes.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Opposite
open AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Global sections of sheaves of modules on a scheme `X` over `R`, as `R`-modules: the
component over the whole space of the presheaf of `R`-modules of sections, where `R` acts
through `Scheme.baseRingToStructurePresheaf`. -/
abbrev globalSectionsBaseFunctor : X.Modules ⥤ ModuleCat.{u} R :=
  sectionsBasePresheafFunctor R ⋙ (evaluation _ _).obj (op ⊤)

instance : (globalSectionsBaseFunctor R X).Additive where
  map_add := rfl

/-- Sections over the whole space of presheaves of modules on `Spec R`, as `R`-modules. -/
private def topSectionsBaseFunctor : (Spec (.of R)).PresheafOfModules ⥤ ModuleCat.{u} R :=
  PresheafOfModules.evaluation _ (op ⊤) ⋙
    ModuleCat.restrictScalars.{u} (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom

private instance : (topSectionsBaseFunctor R).Additive := by
  unfold topSectionsBaseFunctor
  infer_instance

private instance : PreservesFiniteLimits (topSectionsBaseFunctor R) :=
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u}
      (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom) :=
    inferInstance
  comp_preservesFiniteLimits _ _

private instance : PreservesFiniteColimits (topSectionsBaseFunctor R) :=
  have : PreservesFiniteColimits (ModuleCat.restrictScalars.{u}
      (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom) :=
    inferInstance
  comp_preservesFiniteColimits _ _

/-- An element `r` of the base ring acts on the sections over `Spec R` through its image in
`Γ(Spec R, ⊤)`. -/
private lemma topSectionsBaseFunctor_obj_smul (P : (Spec (.of R)).PresheafOfModules) (r : R)
    (x : (topSectionsBaseFunctor R).obj P) :
    r • x = HSMul.hSMul (β := P.obj (op ⊤))
      (show (Spec (.of R)).ringCatSheaf.obj.obj (op ⊤) from
        (Spec (.of R)).presheaf.map (⊤ : (Spec (.of R)).Opens).leTop.op
          (baseRingToGlobalSections R (Spec (.of R)) r)) x := by
  -- Restriction of scalars acts through `Scheme.baseRingToStructurePresheaf` by definition.
  change HSMul.hSMul (β := P.obj (op ⊤))
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤) r) x = _
  rw [Scheme.baseRingToStructurePresheaf_app]
  rfl

/-- Global sections over `R` are pushforward to `Spec R` followed by sections over `Spec R`:
the identity on sections, linear over `R` because pushforward restricts scalars along the
structure morphism. -/
private def pushforwardTopSectionsBaseIso :
    (pushforward (X ↘ Spec (.of R)) ⋙ toPresheafOfModules (Spec (.of R))) ⋙
        topSectionsBaseFunctor R ≅
      𝟭 X.Modules ⋙ globalSectionsBaseFunctor R X :=
  NatIso.ofComponents
    (fun M ↦
      let e : ((pushforward (X ↘ Spec (.of R)) ⋙ toPresheafOfModules (Spec (.of R))) ⋙
            topSectionsBaseFunctor R).obj M ≃ₗ[R]
          (𝟭 X.Modules ⋙ globalSectionsBaseFunctor R X).obj M :=
        { toFun := id
          invFun := id
          left_inv _ := rfl
          right_inv _ := rfl
          map_add' _ _ := rfl
          map_smul' r x :=
            pushforward_baseRingToStructurePresheaf_smul R (X ↘ Spec (.of R)) M ⊤ r x }
      e.toModuleIso)
    fun _ ↦ rfl

/-- The sections over `Spec R` of the presheaf of modules `U ↦ Hⁿ(f⁻¹ U, M)`, for the
structure morphism `f : X ⟶ Spec R`, are `Hⁿ(X, M)` as `R`-modules. -/
private def topSectionsHigherDirectImagePresheafLinearEquiv (M : X.Modules) (n : ℕ) :
    (topSectionsBaseFunctor R).obj
        (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M) ≃ₗ[R] Cohomology M n :=
  let e : (topSectionsBaseFunctor R).obj
      (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M) ≃+ cohomologyOn M n ⊤ :=
    (((X ↘ Spec (.of R)).higherDirectImagePresheafToPresheafIso M n).app
      (op ⊤)).addCommGroupIsoToAddEquiv
  (e.toLinearEquiv fun r x ↦ by
    have h := (X ↘ Spec (.of R)).higherDirectImagePresheafToPresheafIso_hom_app_smul M n
      (baseRingToGlobalSections R (Spec (.of R)) r) ⊤ x
    rw [Scheme.Hom.appTop_baseRingToGlobalSections] at h
    rw [base_smul_cohomologyOn, topSectionsBaseFunctor_obj_smul]
    exact h).trans (cohomologyOnTopBaseLinearEquiv M R n)

private lemma topSectionsHigherDirectImagePresheafLinearEquiv_apply (M : X.Modules) (n : ℕ)
    (x : (topSectionsBaseFunctor R).obj
      (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M)) :
    topSectionsHigherDirectImagePresheafLinearEquiv R X M n x =
      (cohomologyOnTopIso M n).hom
        (((X ↘ Spec (.of R)).higherDirectImagePresheafToPresheafIso M n).hom.app (op ⊤) x) :=
  cohomologyOnTopBaseLinearEquiv_apply M R n _

private lemma topSectionsHigherDirectImagePresheafLinearEquiv_map {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) (x : (topSectionsBaseFunctor R).obj
      (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M)) :
    topSectionsHigherDirectImagePresheafLinearEquiv R X N n
        ((((X ↘ Spec (.of R)).higherDirectImagePresheaf n).map φ).app (op ⊤) x) =
      cohomologyMapBaseLinear R X φ n
        (topSectionsHigherDirectImagePresheafLinearEquiv R X M n x) := by
  refine (topSectionsHigherDirectImagePresheafLinearEquiv_apply R X N n _).trans ?_
  rw [topSectionsHigherDirectImagePresheafLinearEquiv_apply, cohomologyMapBaseLinear_apply]
  exact (congrArg (cohomologyOnTopIso N n).hom
      ((X ↘ Spec (.of R)).higherDirectImagePresheafToPresheafIso_hom_app_map φ n ⊤ x)).trans
    (cohomologyOnTopIso_hom_cohomologyOnMap M φ n _)

/-- **The right derived functors of global sections are sheaf cohomology**, linearly over the
base ring: `RⁿΓ_R(X, M) ≅ Hⁿ(X, M)` as `R`-modules, naturally in `M`. -/
def rightDerivedGlobalSectionsBaseFunctorIso (n : ℕ) :
    (globalSectionsBaseFunctor R X).rightDerived n ≅
      integerCoherentCohomologyFunctor R X n :=
  letI := Functor.additive_of_preserves_binary_products
    (pushforward (X ↘ Spec (.of R)) ⋙ toPresheafOfModules (Spec (.of R)))
  (Functor.leftUnitor _).symm ≪≫
    (Functor.rightDerivedCompIso _ _ (𝟭 X.Modules) _
      (pushforwardTopSectionsBaseIso R X) n).symm ≪≫
    NatIso.ofComponents
      (fun M ↦ (topSectionsHigherDirectImagePresheafLinearEquiv R X M n).toModuleIso)
      fun φ ↦ by
        ext x
        exact topSectionsHigherDirectImagePresheafLinearEquiv_map R X φ n x

/-- **In degree zero the comparison is the identification of `H⁰` with global sections**: the
canonical map `Γ_R(X, M) ⟶ R⁰Γ_R(X, M)` followed by `rightDerivedGlobalSectionsBaseFunctorIso`
sends a global section to its class in `H⁰(X, M)`. -/
theorem rightDerivedGlobalSectionsBaseFunctorIso_hom_app_toRightDerivedZero_app (M : X.Modules)
    (s : (globalSectionsBaseFunctor R X).obj M) :
    ((rightDerivedGlobalSectionsBaseFunctorIso R X 0).hom.app M).hom
        (((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom s) =
      (cohomologyZeroEquiv M).symm s := by
  let F := pushforward (X ↘ Spec (.of R)) ⋙ toPresheafOfModules (Spec (.of R))
  let := Functor.additive_of_preserves_binary_products F
  let c := F.rightDerivedCompIso (topSectionsBaseFunctor R) (𝟭 X.Modules)
    (globalSectionsBaseFunctor R X) (pushforwardTopSectionsBaseIso R X) 0
  have h := ConcreteCategory.congr_hom
    (F.map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app (topSectionsBaseFunctor R)
      (𝟭 X.Modules) (globalSectionsBaseFunctor R X) (pushforwardTopSectionsBaseIso R X) M) s
  have h' : (c.inv.app M).hom (((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom s) =
      (F.toRightDerivedZero.app M).app (op ⊤) s :=
    (congrArg (c.inv.app M).hom h.symm).trans (Iso.hom_inv_id_apply (c.app M) _)
  have hlin : ((rightDerivedGlobalSectionsBaseFunctorIso R X 0).hom.app M).hom
        (((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom s) =
      topSectionsHigherDirectImagePresheafLinearEquiv R X M 0
        ((c.inv.app M).hom (((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom s)) :=
    -- The comparison is, by its definition, the inverse of `c` followed by the linear equivalence.
    rfl
  rw [hlin, h', ← Scheme.Hom.higherDirectImagePresheafZeroIso_inv_app]
  refine (topSectionsHigherDirectImagePresheafLinearEquiv_apply R X M 0 _).trans ?_
  refine (congrArg (cohomologyOnTopIso M 0).hom ((X ↘ Spec (.of R)
    ).higherDirectImagePresheafToPresheafIso_hom_app_higherDirectImagePresheafZeroIso_inv_app
      M ⊤ s)).trans ?_
  -- `H⁰(⊤, M) ≅ H⁰(X, M)` is compatible with the identifications of both with `Γ(M, ⊤)`.
  apply (cohomologyZeroEquiv M).injective
  refine ((cohomologyZeroEquiv_apply _).trans ?_).trans (AddEquiv.apply_symm_apply _ s).symm
  exact (CategoryTheory.Sheaf.H.equiv₀_cohomologyPresheafObjIsoH_hom_apply _ isTerminalTop
    _).trans ((cohomologyOnZeroEquiv_apply M ⊤ _).symm.trans (AddEquiv.apply_symm_apply _ s))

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

end TauCeti.AlgebraicGeometry.Scheme.Modules
