/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Support.Adjunction
public import TauCeti.AlgebraicGeometry.Cohomology.Support.RightDerived
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections

/-!
# Derived sections with supports

Let `X` be a scheme over a commutative ring `R` and `Z` a closed subset of `X`. The functor
`Γ_Z(X, -) : 𝒪_X-Mod ⥤ R-Mod` of global sections supported in `Z`
(`Scheme.Modules.sectionsWithSupportBaseFunctor`) has an unbounded right derived functor

`RΓ_Z(X, -) : D(𝒪_X) ⥤ D(R)`

(`Scheme.Modules.derivedSectionsWithSupport`; Stacks, Section 20.34). Its cohomology on a
sheaf placed in degree zero is cohomology with supports,
`Hⁿ(RΓ_Z(X, M[0])) ≃ H^n_Z(X, M)` (`Scheme.Modules.derivedSectionsWithSupportHomologyAddEquiv`).

Since `Γ_Z(X, -)` is global sections composed with the functor `H_Z` of sections supported in
`Z`, and `H_Z` is right adjoint to the exact functor `M ↦ M_Z`
(`Scheme.Modules.restrictToClosedAdjunction`), the derived functor of the composite is the
composite of the derived functors,

`RΓ_Z(X, K) ≅ RΓ(X, RH_Z(K))`

(`Scheme.Modules.derivedSectionsWithSupportIso`). Composing with the natural map `RH_Z(K) ⟶ K`
(`Scheme.Modules.supportedDerivedι`) gives the natural map `RΓ_Z(X, K) ⟶ RΓ(X, K)`
(`Scheme.Modules.derivedSectionsWithSupportι`), the first map of the localization triangle of
`TauCeti.AlgebraicGeometry.Cohomology.Support.Triangle`.

## References

* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace DerivedCategory

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (Z : Closeds X)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- **Derived sections with supports**, `RΓ_Z(X, -) : D(𝒪_X) ⥤ D(R)`, for a closed subset `Z` of
a scheme `X` over `R`: the right derived functor of the functor `Γ_Z(X, -)` of global sections
supported in `Z`, on unbounded complexes. -/
abbrev derivedSectionsWithSupport :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (sectionsWithSupportBaseFunctor R Z).rightDerivedFunctor

/-- **The cohomology of derived sections with supports is cohomology with supports**: for an
`𝒪_X`-module `M` and `n : ℕ`, `Hⁿ(RΓ_Z(X, M[0])) ≃ H^n_Z(X, M)`. It is the identification of
`Hⁿ(RΓ_Z(X, M[0]))` with the classical right derived functor `RⁿΓ_Z(X, -)(M)`, followed by the
inverse of `cohomologyWithSupportRightDerivedAddEquiv`. -/
def derivedSectionsWithSupportHomologyAddEquiv (M : X.Modules) (n : ℕ) :
    (homologyFunctor (ModuleCat.{u} R) n).obj
        ((derivedSectionsWithSupport R Z).obj ((singleFunctor X.Modules 0).obj M)) ≃+
      M.cohomologyWithSupport Z ⊤ n :=
  (((sectionsWithSupportBaseFunctor R Z).rightDerivedFunctorHomologyIso n).app
      M).toLinearEquiv.toAddEquiv.trans
    (M.cohomologyWithSupportRightDerivedAddEquiv R Z n).symm

/-- `derivedSectionsWithSupportHomologyAddEquiv` sends a class of `Hⁿ(RΓ_Z(X, M[0]))` to the
preimage under `cohomologyWithSupportRightDerivedAddEquiv` of its image in `RⁿΓ_Z(X, -)(M)`. -/
lemma derivedSectionsWithSupportHomologyAddEquiv_apply (M : X.Modules) (n : ℕ)
    (x : (homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedSectionsWithSupport R Z).obj ((singleFunctor X.Modules 0).obj M))) :
    derivedSectionsWithSupportHomologyAddEquiv R Z M n x =
      (M.cohomologyWithSupportRightDerivedAddEquiv R Z n).symm
        ((((sectionsWithSupportBaseFunctor R Z).rightDerivedFunctorHomologyIso n).hom.app M).hom
          x) :=
  (rfl)

/-- **Naturality of `derivedSectionsWithSupportHomologyAddEquiv`**: for `φ : M ⟶ N`, the
identification carries the map `Hⁿ(RΓ_Z(X, M[0])) ⟶ Hⁿ(RΓ_Z(X, N[0]))` induced by `φ` to the map
`H^n_Z(X, M) → H^n_Z(X, N)` induced by `φ`. -/
theorem derivedSectionsWithSupportHomologyAddEquiv_naturality {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) (x : (homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedSectionsWithSupport R Z).obj ((singleFunctor X.Modules 0).obj M))) :
    derivedSectionsWithSupportHomologyAddEquiv R Z N n
        (((homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedSectionsWithSupport R Z).map ((singleFunctor X.Modules 0).map φ))).hom x) =
      cohomologyWithSupportMap Z ⊤ φ n (derivedSectionsWithSupportHomologyAddEquiv R Z M n x) := by
  rw [derivedSectionsWithSupportHomologyAddEquiv_apply,
    derivedSectionsWithSupportHomologyAddEquiv_apply, AddEquiv.symm_apply_eq,
    cohomologyWithSupportRightDerivedAddEquiv_cohomologyWithSupportMap, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (((sectionsWithSupportBaseFunctor R Z).rightDerivedFunctorHomologyIso n).hom.naturality φ) x

/-- **`RΓ_Z(X, -)` is derived global sections of `RH_Z`**: `RΓ_Z(X, K) ≅ RΓ(X, RH_Z(K))`
naturally in `K ∈ D(𝒪_X)`. It is the comparison for the composite `Γ_Z(X, -) = Γ(X, -) ∘ H_Z`,
an isomorphism because `H_Z` is right adjoint to the exact functor `M ↦ M_Z`. -/
def derivedSectionsWithSupportIso :
    derivedSectionsWithSupport R Z ≅
      (supportedSubsheafFunctor Z).rightDerivedFunctor ⋙ derivedGlobalSections R X :=
  (supportedSubsheafFunctor Z).rightDerivedFunctorCompIsoOfAdjunction
    (globalSectionsBaseFunctor R X) (restrictToClosedAdjunction Z)

/-- `derivedSectionsWithSupportIso` is the comparison `R(Γ(X, -) ∘ H_Z) ≅ RΓ(X, -) ∘ RH_Z` of the
derived functor of a composite with a right adjoint. -/
lemma derivedSectionsWithSupportIso_eq :
    derivedSectionsWithSupportIso R Z =
      (supportedSubsheafFunctor Z).rightDerivedFunctorCompIsoOfAdjunction
        (globalSectionsBaseFunctor R X) (restrictToClosedAdjunction Z) :=
  (rfl)

/-- **The natural map `RΓ_Z(X, K) ⟶ RΓ(X, K)`**: the identification
`RΓ_Z(X, K) ≅ RΓ(X, RH_Z(K))` followed by `RΓ(X, -)` applied to the natural map `RH_Z(K) ⟶ K`. -/
def derivedSectionsWithSupportι : derivedSectionsWithSupport R Z ⟶ derivedGlobalSections R X :=
  (derivedSectionsWithSupportIso R Z).hom ≫
    Functor.whiskerRight (supportedDerivedι Z) (derivedGlobalSections R X) ≫
      (derivedGlobalSections R X).leftUnitor.hom

/-- The component of `derivedSectionsWithSupportι` at `K`: the identification
`RΓ_Z(X, K) ≅ RΓ(X, RH_Z(K))` followed by `RΓ(X, -)` applied to `RH_Z(K) ⟶ K`. -/
lemma derivedSectionsWithSupportι_app (K : DerivedCategory X.Modules) :
    (derivedSectionsWithSupportι R Z).app K =
      (derivedSectionsWithSupportIso R Z).hom.app K ≫
        (derivedGlobalSections R X).map ((supportedDerivedι Z).app K) := by
  simp [derivedSectionsWithSupportι]

/-- On the class of a complex `K`, the natural map `RΓ_Z(X, K) ⟶ RΓ(X, K)` is induced by the
inclusion `Γ_Z(X, -) ⟶ Γ(X, -)`, applied termwise: precomposed with the comparison
`Γ_Z(X, K) ⟶ RΓ_Z(X, K)`, it is that inclusion followed by the comparison `Γ(X, K) ⟶ RΓ(X, K)`. -/
@[reassoc]
lemma derivedSectionsWithSupportι_app_fac (K : CochainComplex X.Modules ℤ) :
    (sectionsWithSupportBaseFunctor R Z).rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient _ _).obj K) ≫
      (derivedSectionsWithSupportι R Z).app (Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex
            (Functor.whiskerRight (supportedSubsheafι Z) (globalSectionsBaseFunctor R X)) _).app
              K)) ≫
        (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj K) := by
  have h₁ := (supportedSubsheafFunctor Z).comp_rightDerivedFunctorCompIso_hom_app
    (globalSectionsBaseFunctor R X)
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction (restrictToClosedAdjunction Z) I)
    ((HomotopyCategory.quotient _ _).obj K)
  rw [← Functor.rightDerivedFunctorCompIsoOfAdjunction_eq _ _ (restrictToClosedAdjunction Z)]
    at h₁
  have h₂ : (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.app
        (((supportedSubsheafFunctor Z).mapHomotopyCategory (.up ℤ)).obj
          ((HomotopyCategory.quotient _ _).obj K)) ≫
      (derivedGlobalSections R X).map (Qh.map ((HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex (supportedSubsheafι Z) _).app K ≫
          (Functor.mapHomologicalComplexIdIso _ _).hom.app K))) =
      Qh.map (((globalSectionsBaseFunctor R X).mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient _ _).map
          ((NatTrans.mapHomologicalComplex (supportedSubsheafι Z) _).app K ≫
            (Functor.mapHomologicalComplexIdIso _ _).hom.app K))) ≫
        (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.app
          ((HomotopyCategory.quotient _ _).obj K) :=
    ((globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.naturality _).symm
  rw [derivedSectionsWithSupportι_app, derivedSectionsWithSupportIso_eq, reassoc_of% h₁,
    ← Functor.map_comp, supportedDerivedι_app_fac, h₂, ← Functor.map_comp_assoc,
    Functor.mapHomotopyCategoryCompIso_inv_app_quotient_obj, Functor.mapHomotopyCategory_map,
    ← Functor.map_comp]
  refine congrArg (fun f ↦ Qh.map ((HomotopyCategory.quotient _ _).map f) ≫ _)
    (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  simp only [Functor.mapHomologicalComplexCompIso_inv_app_f, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplexIdIso_hom_app_f, Iso.refl_inv, NatTrans.id_app,
    Functor.whiskerRight_app, Functor.id_obj]
  exact (Category.id_comp _).trans (congrArg _ (Category.comp_id _))

end AlgebraicGeometry.Scheme.Modules
