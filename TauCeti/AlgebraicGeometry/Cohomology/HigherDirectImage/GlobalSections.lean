/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Scalars
public import TauCeti.AlgebraicGeometry.Cohomology.Integer
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Zero

/-!
# Right derived functors of global sections over a base ring

Let `X` be a scheme over a commutative ring `R`, and let `Γ_R(X, -) : 𝒪_X-Mod ⥤ R-Mod` be global
sections with `R` acting through `X → Spec R`
(`AlgebraicGeometry.Scheme.Modules.globalSectionsBaseFunctor`). Its right derived
functors are sheaf cohomology, linearly over the base ring and naturally in the coefficient sheaf:

`RⁿΓ_R(X, F) ≅ Hⁿ(X, F)` as `R`-modules

(`AlgebraicGeometry.Scheme.Modules.rightDerivedGlobalSectionsBaseFunctorIso`). In degree
zero it sends a global section to its class in `H⁰(X, F)`
(`rightDerivedGlobalSectionsBaseFunctorIso_hom_app_toRightDerivedZero_app`).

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
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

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
structure morphism (`Scheme.Modules.pushforwardSectionsBaseLinearEquiv`). -/
private def pushforwardTopSectionsBaseIso :
    (pushforward (X ↘ Spec (.of R)) ⋙ toPresheafOfModules (Spec (.of R))) ⋙
        topSectionsBaseFunctor R ≅
      𝟭 X.Modules ⋙ globalSectionsBaseFunctor R X :=
  NatIso.ofComponents
    (fun M ↦ (pushforwardSectionsBaseLinearEquiv R (X ↘ Spec (.of R)) M ⊤).toModuleIso)
    fun {M N} φ ↦ by
      ext x
      -- `pushforwardSectionsBaseLinearEquiv` is the identity on sections.
      exact (pushforwardSectionsBaseLinearEquiv_apply R (X ↘ Spec (.of R)) N ⊤ _).trans
        (congrArg (φ.app ⊤) (pushforwardSectionsBaseLinearEquiv_apply R (X ↘ Spec (.of R)) M ⊤
          x).symm)

/-- The comparison `pushforwardTopSectionsBaseIso` is the identity on sections. -/
private lemma pushforwardTopSectionsBaseIso_hom_app_apply (M : X.Modules)
    (s : (globalSectionsBaseFunctor R X).obj M) :
    ((pushforwardTopSectionsBaseIso R X).hom.app M).hom s = s :=
  pushforwardSectionsBaseLinearEquiv_apply R (X ↘ Spec (.of R)) M ⊤ s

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
@[simp↓]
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
  have he := congrArg ((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom
    (pushforwardTopSectionsBaseIso_hom_app_apply R X M s)
  have h' : (c.inv.app M).hom (((globalSectionsBaseFunctor R X).toRightDerivedZero.app M).hom s) =
      (F.toRightDerivedZero.app M).app (op ⊤) s :=
    (congrArg (c.inv.app M).hom (he.symm.trans h.symm)).trans (Iso.hom_inv_id_apply (c.app M) _)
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


end AlgebraicGeometry.Scheme.Modules
