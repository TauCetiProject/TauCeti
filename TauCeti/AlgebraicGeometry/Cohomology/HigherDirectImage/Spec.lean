/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Higher direct images over `Spec R`

For a scheme `X` quasi-compact and quasi-separated over `Spec R` and a quasi-coherent `𝒪_X`-module
`M`, combining `AlgebraicGeometry.Scheme.Hom.cohomologyHigherDirectImageGlobalSectionsLinearEquiv`
with the tilde equivalence on `Spec R` identifies:
1. `Hⁿ(X, M)` `R`-linearly with `(moduleSpecΓFunctor (R := .of R)).obj (Rⁿ (X ↘ Spec R)_* M)`
   (`AlgebraicGeometry.Scheme.Modules.cohomologyHigherDirectImageSpecΓLinearEquiv`, Stacks Tag
   01XK), naturally in `M` (`cohomologyHigherDirectImageSpecΓLinearEquiv_naturality`). Over a
   one-point spectrum, `cohomologyHigherDirectImageSpecΓLinearEquivOfUnique` requires no
   compactness, separatedness or quasi-coherence hypotheses and agrees with the affine
   comparison when both apply (`cohomologyHigherDirectImageSpecΓLinearEquivOfUnique_eq`).
2. `(Hⁿ(X, M))~` with `Rⁿ (X ↘ Spec R)_* M` in `(Spec R).Modules`
   (`AlgebraicGeometry.Scheme.Modules.tildeCohomologyIsoHigherDirectImage`), naturally in `M`
   (`tildeCohomologyIsoHigherDirectImage_naturality`).
3. Finite type and finite presentation of `Rⁿ (X ↘ Spec R)_* M` with `Module.Finite R` and
   `Module.FinitePresentation R` on `Cohomology M n`
   (`AlgebraicGeometry.Scheme.Modules.isFiniteType_higherDirectImage_Spec_iff` and
   `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_higherDirectImage_Spec_iff`), and finite
   local freeness with finite generation and projectivity
   (`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_higherDirectImage_Spec_iff`).

Over an affine open `U ≅ Spec R` of the base of a quasi-compact quasi-separated morphism
`f : X ⟶ S`, the restriction of `Rⁿ f_* M` to `U` is therefore the sheaf associated with
`Hⁿ(f⁻¹ U, M)`. If this module is finite and projective over `R` on every member of an affine
cover, then `Rⁿ f_* M` is finite locally free
(`isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology`, in the namespace
`AlgebraicGeometry.Scheme.Hom`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.8.5.
* [The Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK).
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Over a one-point spectrum, sheafification preserves sections over the top open,
so the sections of the higher direct image identify with cohomology for any coefficients. -/
def cohomologyHigherDirectImageSpecΓLinearEquivOfUnique {X : Scheme.{u}} (M : X.Modules)
    (R : Type u) [CommRing R] [Unique (Spec (.of R))] [X.Over (Spec (.of R))] (n : ℕ) :
    Cohomology M n ≃ₗ[R]
      (moduleSpecΓFunctor (R := .of R)).obj (((X ↘ Spec (.of R)).higherDirectImage n).obj M) :=
  let p := X ↘ Spec (.of R)
  haveI : p.IsOver (Spec (.of R)) := ⟨by simp [p, specOverSpec_over]⟩
  (p.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective M n R
    (PresheafOfModulesOfCommRing.bijective_sheafification_unit_app_top_of_unique
      ((p.higherDirectImagePresheaf n).obj M))).trans
    (((p.higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv)

/-- Evaluation of the one-point spectrum comparison via the bijective-unit section comparison. -/
@[simp]
theorem cohomologyHigherDirectImageSpecΓLinearEquivOfUnique_apply {X : Scheme.{u}} (M : X.Modules)
    (R : Type u) [CommRing R] [Unique (Spec (.of R))] [X.Over (Spec (.of R))]
    (n : ℕ) (x : Cohomology M n) :
    M.cohomologyHigherDirectImageSpecΓLinearEquivOfUnique R n x =
      (((X ↘ Spec (.of R)).higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv
        ((X ↘ Spec (.of R)).higherDirectImageSectionsAddEquivOfBijective M n
          (PresheafOfModulesOfCommRing.bijective_sheafification_unit_app_top_of_unique
            (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M))
          ((cohomologyOnTopBaseLinearEquiv M R n).symm x)) := by
  have : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) := ⟨by simp [specOverSpec_over]⟩
  exact congrArg
    (((X ↘ Spec (.of R)).higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv
    ((X ↘ Spec (.of R)).cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_apply
      M n R _ x)

/-- Evaluation of the inverse one-point spectrum comparison via the inverse bijective-unit
section comparison. -/
@[simp]
theorem cohomologyHigherDirectImageSpecΓLinearEquivOfUnique_symm_apply {X : Scheme.{u}}
    (M : X.Modules) (R : Type u) [CommRing R] [Unique (Spec (.of R))] [X.Over (Spec (.of R))]
    (n : ℕ)
    (y : (moduleSpecΓFunctor (R := .of R)).obj (((X ↘ Spec (.of R)).higherDirectImage n).obj M)) :
    (M.cohomologyHigherDirectImageSpecΓLinearEquivOfUnique R n).symm y =
      cohomologyOnTopBaseLinearEquiv M R n
        (((X ↘ Spec (.of R)).higherDirectImageSectionsAddEquivOfBijective M n
          (PresheafOfModulesOfCommRing.bijective_sheafification_unit_app_top_of_unique
            (((X ↘ Spec (.of R)).higherDirectImagePresheaf n).obj M))).symm
          ((((X ↘ Spec (.of R)).higherDirectImage n).obj
            M).globalSectionsModuleSpecΓLinearEquiv.symm y)) := by
  have : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) := ⟨by simp [specOverSpec_over]⟩
  exact Scheme.Hom.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_symm_apply
    (X ↘ Spec (.of R)) M n R _ _

section SpecBase

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
  (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))] (n : ℕ)

/-- **Global sections of higher direct images over `Spec R`** (Stacks Tag 01XK): for `X`
quasi-compact and quasi-separated over `Spec R` and quasi-coherent `M`, `Hⁿ(X, M)` is canonically
`R`-linearly equivalent to `(moduleSpecΓFunctor (R := .of R)).obj (Rⁿ (X ↘ Spec R)_* M)`. -/
def cohomologyHigherDirectImageSpecΓLinearEquiv :
    Cohomology M n ≃ₗ[R]
      (moduleSpecΓFunctor (R := .of R)).obj (((X ↘ Spec (.of R)).higherDirectImage n).obj M) :=
  ((X ↘ Spec (.of R)).cohomologyHigherDirectImageGlobalSectionsLinearEquiv M n R).trans
    (((X ↘ Spec (.of R)).higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv

/-- Evaluation of `cohomologyHigherDirectImageSpecΓLinearEquiv` via
`higherDirectImageSectionsAddEquiv` on `⊤` and `globalSectionsModuleSpecΓLinearEquiv`. -/
@[simp]
theorem cohomologyHigherDirectImageSpecΓLinearEquiv_apply (x : Cohomology M n) :
    M.cohomologyHigherDirectImageSpecΓLinearEquiv R n x =
      (((X ↘ Spec (.of R)).higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv
        ((X ↘ Spec (.of R)).higherDirectImageSectionsAddEquiv M n
          (isAffineOpen_top (Spec (.of R))) ((cohomologyOnTopBaseLinearEquiv M R n).symm x)) :=
  congrArg (((X ↘ Spec (.of R)).higherDirectImage n).obj M).globalSectionsModuleSpecΓLinearEquiv
    ((X ↘ Spec (.of R)).cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply M n R x)

/-- Over a one-point spectrum, the comparison without finiteness hypotheses agrees with the
comparison obtained from affine sheafification for quasi-coherent coefficients. -/
theorem cohomologyHigherDirectImageSpecΓLinearEquivOfUnique_eq
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (R : Type u) [CommRing R]
    [Unique (Spec (.of R))] [X.Over (Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    [QuasiSeparated (X ↘ Spec (.of R))] (n : ℕ) :
    M.cohomologyHigherDirectImageSpecΓLinearEquivOfUnique R n =
      M.cohomologyHigherDirectImageSpecΓLinearEquiv R n := by
  ext x
  rw [cohomologyHigherDirectImageSpecΓLinearEquivOfUnique_apply,
    cohomologyHigherDirectImageSpecΓLinearEquiv_apply,
    Scheme.Hom.higherDirectImageSectionsAddEquivOfBijective_eq _ M n (isAffineOpen_top _)]

/-- Evaluation of `(cohomologyHigherDirectImageSpecΓLinearEquiv).symm`. -/
@[simp]
theorem cohomologyHigherDirectImageSpecΓLinearEquiv_symm_apply
    (y : (moduleSpecΓFunctor (R := .of R)).obj (((X ↘ Spec (.of R)).higherDirectImage n).obj M)) :
    (M.cohomologyHigherDirectImageSpecΓLinearEquiv R n).symm y =
      cohomologyOnTopBaseLinearEquiv M R n
        (((X ↘ Spec (.of R)).higherDirectImageSectionsAddEquiv M n
          (isAffineOpen_top (Spec (.of R)))).symm
          ((((X ↘ Spec (.of R)).higherDirectImage n).obj
            M).globalSectionsModuleSpecΓLinearEquiv.symm y)) :=
  (X ↘ Spec (.of R)).cohomologyHigherDirectImageGlobalSectionsLinearEquiv_symm_apply M n R _

/-- For `X` quasi-compact and quasi-separated over `Spec R` and quasi-coherent `M`, the higher
direct image `Rⁿ (X ↘ Spec R)_* M` is canonically isomorphic to `(Hⁿ(X, M))~`. -/
def tildeCohomologyIsoHigherDirectImage :
    tilde (ModuleCat.of (CommRingCat.of R) (Cohomology M n)) ≅
      ((X ↘ Spec (.of R)).higherDirectImage n).obj M :=
  (tilde.functor (.of R)).mapIso
      (M.cohomologyHigherDirectImageSpecΓLinearEquiv R n :
        Cohomology M n ≃ₗ[CommRingCat.of R] _).toModuleIso ≪≫
    @asIso _ _ _ _ (((X ↘ Spec (.of R)).higherDirectImage n).obj M).fromTildeΓ
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _)

/-- Forward morphism of `tildeCohomologyIsoHigherDirectImage`. -/
@[simp]
theorem tildeCohomologyIsoHigherDirectImage_hom :
    (M.tildeCohomologyIsoHigherDirectImage R n).hom =
      (tilde.functor (.of R)).map
        (M.cohomologyHigherDirectImageSpecΓLinearEquiv R n :
          Cohomology M n ≃ₗ[CommRingCat.of R] _).toModuleIso.hom ≫
        (((X ↘ Spec (.of R)).higherDirectImage n).obj M).fromTildeΓ :=
  (rfl)

/-- Inverse morphism of `tildeCohomologyIsoHigherDirectImage`. -/
@[simp]
theorem tildeCohomologyIsoHigherDirectImage_inv :
    (M.tildeCohomologyIsoHigherDirectImage R n).inv =
      haveI : IsIso (((X ↘ Spec (.of R)).higherDirectImage n).obj M).fromTildeΓ :=
        Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _
      CategoryTheory.inv (((X ↘ Spec (.of R)).higherDirectImage n).obj M).fromTildeΓ ≫
        (tilde.functor (.of R)).map
          (M.cohomologyHigherDirectImageSpecΓLinearEquiv R n :
            Cohomology M n ≃ₗ[CommRingCat.of R] _).toModuleIso.inv :=
  (rfl)

/-- For `X` quasi-compact and quasi-separated over `Spec R`, `Rⁿ (X ↘ Spec R)_* M` is of finite type
if and only if `Hⁿ(X, M)` is a finitely generated `R`-module. -/
@[simp]
theorem isFiniteType_higherDirectImage_Spec_iff :
    (((X ↘ Spec (.of R)).higherDirectImage n).obj M).IsFiniteType ↔
      Module.Finite R (Cohomology M n) := by
  let e := M.tildeCohomologyIsoHigherDirectImage R n
  let C := ModuleCat.of (CommRingCat.of R) (Cohomology M n)
  exact ⟨fun _ ↦ (ModuleCat.isFiniteType_tilde_iff C).mp (isFiniteType_of_epi e.inv), fun h ↦
    have := (ModuleCat.isFiniteType_tilde_iff C).mpr h
    isFiniteType_of_epi e.hom⟩

/-- For `X` quasi-compact and quasi-separated over `Spec R`, `Rⁿ (X ↘ Spec R)_* M` is finitely
presented if and only if `Hⁿ(X, M)` is a finitely presented `R`-module. -/
@[simp]
theorem isFinitePresentation_higherDirectImage_Spec_iff :
    (((X ↘ Spec (.of R)).higherDirectImage n).obj M).IsFinitePresentation ↔
      Module.FinitePresentation R (Cohomology M n) :=
  ((SheafOfModules.isFinitePresentation (Spec (.of R)).ringCatSheaf).prop_iff_of_iso
    (M.tildeCohomologyIsoHigherDirectImage R n).symm).trans
    (ModuleCat.isFinitePresentation_tilde_iff (ModuleCat.of (CommRingCat.of R) (Cohomology M n)))

/-- For `X` quasi-compact and quasi-separated over `Spec R` and `M` quasi-coherent,
`Rⁿ (X ↘ Spec R)_* M` is finite locally free if and only if `Hⁿ(X, M)` is a finitely generated
projective `R`-module. -/
@[simp]
theorem isFiniteLocallyFree_higherDirectImage_Spec_iff :
    isFiniteLocallyFree (Spec (.of R)) (((X ↘ Spec (.of R)).higherDirectImage n).obj M) ↔
      Module.Finite R (Cohomology M n) ∧ Module.Projective R (Cohomology M n) :=
  ((isFiniteLocallyFree _).prop_iff_of_iso (M.tildeCohomologyIsoHigherDirectImage R n).symm).trans
    (isFiniteLocallyFree_tilde_iff (ModuleCat.of (CommRingCat.of R) (Cohomology M n)))

end SpecBase

section Naturality

variable {X : Scheme.{u}} {M₁ M₂ : X.Modules} [M₁.IsQuasicoherent] [M₂.IsQuasicoherent]
  (φ : M₁ ⟶ M₂) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))] (n : ℕ)

/-- Naturality of `cohomologyHigherDirectImageSpecΓLinearEquiv` in `φ : M₁ ⟶ M₂`. -/
theorem cohomologyHigherDirectImageSpecΓLinearEquiv_naturality (x : Cohomology M₁ n) :
    M₂.cohomologyHigherDirectImageSpecΓLinearEquiv R n (cohomologyMapBaseLinear R X φ n x) =
      (moduleSpecΓFunctor (R := .of R)).map (((X ↘ Spec (.of R)).higherDirectImage n).map φ)
        (M₁.cohomologyHigherDirectImageSpecΓLinearEquiv R n x) :=
  let f := X ↘ Spec (.of R)
  (congrArg ((f.higherDirectImage n).obj M₂).globalSectionsModuleSpecΓLinearEquiv
    (f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv_naturality φ n R x)).trans
    (((f.higherDirectImage n).map φ).globalSectionsModuleSpecΓLinearEquiv_naturality _)

/-- Naturality of `tildeCohomologyIsoHigherDirectImage` in `φ : M₁ ⟶ M₂`. -/
@[reassoc]
theorem tildeCohomologyIsoHigherDirectImage_naturality :
    (tilde.functor (.of R)).map
        (ModuleCat.ofHom (cohomologyMapBaseLinear R X φ n :
          Cohomology M₁ n →ₗ[CommRingCat.of R] Cohomology M₂ n)) ≫
      (M₂.tildeCohomologyIsoHigherDirectImage R n).hom =
    (M₁.tildeCohomologyIsoHigherDirectImage R n).hom ≫
      ((X ↘ Spec (.of R)).higherDirectImage n).map φ := by
  have hmod :
      ModuleCat.ofHom (cohomologyMapBaseLinear R X φ n :
          Cohomology M₁ n →ₗ[CommRingCat.of R] Cohomology M₂ n) ≫
        (M₂.cohomologyHigherDirectImageSpecΓLinearEquiv R n :
          Cohomology M₂ n ≃ₗ[CommRingCat.of R] _).toModuleIso.hom =
      (M₁.cohomologyHigherDirectImageSpecΓLinearEquiv R n :
          Cohomology M₁ n ≃ₗ[CommRingCat.of R] _).toModuleIso.hom ≫
        (moduleSpecΓFunctor (R := .of R)).map (((X ↘ Spec (.of R)).higherDirectImage n).map φ) :=
    ModuleCat.hom_ext (LinearMap.ext (cohomologyHigherDirectImageSpecΓLinearEquiv_naturality φ R n))
  exact (((CommSq.mk hmod).map (tilde.functor (.of R))).vert_comp
    ⟨(Scheme.Modules.fromTildeΓNatTrans (R := .of R)).naturality _⟩).w

end Naturality

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

/-- A higher direct image of a quasi-coherent sheaf along a quasi-compact quasi-separated
morphism is finite locally free if its cohomology on every member of an affine chart cover
is a finite projective module over the chart ring. -/
theorem isFiniteLocallyFree_higherDirectImage_of_finite_projective_cohomology
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) {ι : Type*} (U : ι → S.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, letI := f.preimageOverAffineOpen (hU i)
      Module.Finite Γ(S, U i) (Cohomology ((pullback (f ⁻¹ᵁ U i).ι).obj M) n) ∧
      Module.Projective Γ(S, U i) (Cohomology ((pullback (f ⁻¹ᵁ U i).ι).obj M) n)) :
    isFiniteLocallyFree S ((f.higherDirectImage n).obj M) := by
  apply ((f.higherDirectImage n).obj M).isFiniteLocallyFree_of_finite_projective_sections U hU hcov
  intro i
  let := f.preimageOverAffineOpen (hU i)
  obtain ⟨hfin, hproj⟩ := h i
  let e := (f.higherDirectImageSectionsLinearEquiv M n (hU i)).trans
    (cohomologyOnTopBaseLinearEquiv ((pullback (f ⁻¹ᵁ U i).ι).obj M) Γ(S, U i) n)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end AlgebraicGeometry.Scheme.Hom

end
