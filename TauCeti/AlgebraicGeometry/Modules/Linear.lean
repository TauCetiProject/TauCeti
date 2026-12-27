/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.CategoryTheory.Monoidal.Closed.Curry

/-!
# The linear category of sheaves of modules on a scheme over a ring

For a scheme `X` over a commutative ring `R`, the category of `𝒪_X`-modules is `R`-linear: a scalar
`r` acts on a morphism `f : M ⟶ N` by multiplication by the global function on `X` that `r` defines
(`AlgebraicGeometry.Scheme.Modules.globalSectionsSmul`). Full subcategories of `X.Modules`, such as
the category of coherent sheaves, inherit the structure.

An endomorphism `f` of a sheaf of modules `M` has the subsheaf of fixed sections, the kernel of
`f - 𝟙 M`.

Morphisms `M ⟶ N` are the global sections of the sheaf `𝓗om(M, N)` of local homomorphisms. This
identification is natural in `M` and `N`, and `R`-linear if `X` is a scheme over `R`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.globalSectionsToCatCenter`: the ring homomorphism from the
  global functions on `X` to the center of `X.Modules`.
* `AlgebraicGeometry.Scheme.Modules.instLinear`: `X.Modules` is an `R`-linear category.
* `AlgebraicGeometry.Scheme.Modules.Hom.sub_id_app_apply_eq_zero_iff`: the sections killed by
  `f - 𝟙 M` are the sections fixed by `f`.
* `AlgebraicGeometry.Scheme.Modules.homAddEquivCohomologyZeroIhom`: the additive equivalence
  `Hom(M, N) ≃ H⁰(X, 𝓗om(M, N))`, for any scheme `X`.
* `AlgebraicGeometry.Scheme.Modules.homLinearEquivCohomologyZeroIhom`: the same equivalence is
  `R`-linear for a scheme over `R`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The sections killed by an endomorphism `f` minus the identity are the sections fixed by `f`. -/
lemma Hom.sub_id_app_apply_eq_zero_iff {M : X.Modules} (f : M ⟶ M) (U : X.Opens) (s : Γ(M, U)) :
    (f - 𝟙 M).app U s = 0 ↔ f.app U s = s := by
  have h : (f - 𝟙 M).app U s = f.app U s - s := by
    rw [Hom.sub_app, Hom.id_app]
    exact congr($(AddCommGrpCat.hom_sub (f.app U) (𝟙 _)) s)
  rw [h, sub_eq_zero]

/-- Global functions on `X` act on every sheaf of modules, naturally in the sheaf: this is the ring
homomorphism from `Γ(X, ⊤)` to the center of the category `X.Modules`. -/
def globalSectionsToCatCenter (X : Scheme.{u}) : Γ(X, ⊤) →+* CatCenter X.Modules where
  toFun r := .of
    { app M := globalSectionsSmul M r
      naturality _ _ f := (globalSectionsSmul_naturality f r).symm }
  map_one' := CatCenter.ext _ _ globalSectionsSmul_one
  map_mul' r s := CatCenter.ext _ _ fun M ↦ by
    rw [CatCenter.mul_app']
    exact globalSectionsSmul_mul M r s
  map_zero' := CatCenter.ext _ _ globalSectionsSmul_zero
  map_add' r s := CatCenter.ext _ _ fun M ↦ globalSectionsSmul_add M r s

/-- The central endomorphism defined by a global function `r` is multiplication by `r`. -/
@[simp]
lemma globalSectionsToCatCenter_app (r : Γ(X, ⊤)) (M : X.Modules) :
    (globalSectionsToCatCenter X r).app M = globalSectionsSmul M r :=
  (rfl)

/-- The category of sheaves of modules on a scheme over `R` is `R`-linear, a scalar acting through
the global function it defines. The priority is below the default, as for
`AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule`, so that the `ℤ`-linear structure of a
preadditive category is still the one found over `ℤ`. -/
instance (priority := 900) instLinear : Linear R X.Modules :=
  Linear.ofRingMorphism ((globalSectionsToCatCenter X).comp (baseRingToGlobalSections R X))

variable {R} {M N : X.Modules}

/-- A scalar acts on a morphism of sheaves of modules by composition with multiplication by the
global function it defines on the target. -/
lemma smul_eq_comp_globalSectionsSmul (r : R) (f : M ⟶ N) :
    r • f = f ≫ globalSectionsSmul N (baseRingToGlobalSections R X r) := by
  refine (Linear.smulOfRingMorphism_smul_eq' _ r f).trans ?_
  rw [RingHom.comp_apply, globalSectionsToCatCenter_app]

/-- A scalar acts on a morphism of sheaves of modules by composition with multiplication by the
global function it defines on the source. -/
lemma smul_eq_globalSectionsSmul_comp (r : R) (f : M ⟶ N) :
    r • f = globalSectionsSmul M (baseRingToGlobalSections R X r) ≫ f := by
  rw [smul_eq_comp_globalSectionsSmul, globalSectionsSmul_naturality]

/-- **Morphisms are the global sections of the internal Hom.** For sheaves of modules `M` and `N` on
a scheme `X`, the additive equivalence `Hom(M, N) ≃ H⁰(X, 𝓗om(M, N))`. -/
def homAddEquivCohomologyZeroIhom (M N : X.Modules) :
    (M ⟶ N) ≃+ Cohomology ((ihom M).obj N) 0 :=
  AddEquiv.trans
    { toEquiv := curryHomEquiv'.trans ((ihom M).obj N).unitHomEquivTop
      map_add' f g := by
        have : (ihom M).Additive := Functor.additive_of_preserves_binary_products _
        have h : (curry' (f + g) : 𝟙_ X.Modules ⟶ _) = curry' f + curry' g := by
          have hc (h : M ⟶ N) : curry' h = curry' (𝟙 M) ≫ (ihom M).map h := by
            rw [curry'_ihom_map, Category.id_comp]
          rw [hc, hc f, hc g, Functor.map_add, Preadditive.comp_add]
        -- `𝟙_ X.Modules` is by definition the source of `unitHomEquivTop`.
        refine (congrArg (unitHomEquivTop _) h).trans ((unitHomEquivTop_apply _ _).trans ?_)
        -- Addition of morphisms of sheaves of modules is computed on sections.
        exact (congrArg₂ _ (unitHomEquivTop_apply _ _) (unitHomEquivTop_apply _ _)).symm }
    (cohomologyZeroEquiv _).symm

/-- Under `Hom(M, N) ≃ H⁰(X, 𝓗om(M, N)) ≃ Γ(X, 𝓗om(M, N))`, a morphism `f` goes to the global
section corresponding to its transpose `𝒪_X ⟶ 𝓗om(M, N)`. -/
@[simp]
lemma cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom (f : M ⟶ N) :
    cohomologyZeroEquiv ((ihom M).obj N) (homAddEquivCohomologyZeroIhom M N f) =
      ((ihom M).obj N).unitHomEquivTop (curry' (C := X.Modules) f) := by
  rw [homAddEquivCohomologyZeroIhom, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  -- What is left is the definition of the first equivalence. Rewriting does not see through it, as
  -- `𝟙_ X.Modules` is the source of `unitHomEquivTop` only after unfolding.
  rfl

/-- Composing the transpose `𝒪_X ⟶ 𝓗om(M, N)` of `f` with `p` applies `p` to the corresponding
global section. -/
private lemma unitHomEquivTop_curry'_comp (f : M ⟶ N) {Q : X.Modules} (p : (ihom M).obj N ⟶ Q) :
    Q.unitHomEquivTop (curry' (C := X.Modules) f ≫ p) =
      p.app ⊤ (((ihom M).obj N).unitHomEquivTop (curry' (C := X.Modules) f)) :=
  -- `unitHomEquivTop_comp` is stated for morphisms out of `SheafOfModules.unit _`, which is
  -- `𝟙_ X.Modules` by definition
  unitHomEquivTop_comp _ _ _

/-- The identification of morphisms with global sections of the internal Hom is natural in the
target: the map induced by `𝓗om(M, g)` corresponds to composition with `g : N ⟶ P`. -/
@[simp]
lemma cohomologyMap_ihom_map_homAddEquivCohomologyZeroIhom {P : X.Modules} (f : M ⟶ N)
    (g : N ⟶ P) :
    cohomologyMap ((ihom M).map g) 0 (homAddEquivCohomologyZeroIhom M N f) =
      homAddEquivCohomologyZeroIhom M P (f ≫ g) := by
  apply (cohomologyZeroEquiv _).injective
  rw [cohomologyZeroEquiv_cohomologyMap, cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom,
    cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom, ← curry'_ihom_map]
  exact (unitHomEquivTop_curry'_comp _ _).symm

/-- The identification of morphisms with global sections of the internal Hom is natural in the
source: the map induced by `𝓗om(g, N)` corresponds to precomposition with `g : P ⟶ M`. -/
@[simp]
lemma cohomologyMap_pre_app_homAddEquivCohomologyZeroIhom {P : X.Modules} (g : P ⟶ M)
    (f : M ⟶ N) :
    cohomologyMap ((pre g).app N) 0 (homAddEquivCohomologyZeroIhom M N f) =
      homAddEquivCohomologyZeroIhom P N (g ≫ f) := by
  apply (cohomologyZeroEquiv _).injective
  rw [cohomologyZeroEquiv_cohomologyMap, cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom,
    cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom, ← curry'_pre_app]
  exact (unitHomEquivTop_curry'_comp _ _).symm

variable (R) in
/-- For a scheme over `R`, the identification `Hom(M, N) ≃ H⁰(X, 𝓗om(M, N))` is `R`-linear. -/
def homLinearEquivCohomologyZeroIhom (M N : X.Modules) :
    (M ⟶ N) ≃ₗ[R] Cohomology ((ihom M).obj N) 0 where
  __ := homAddEquivCohomologyZeroIhom M N
  map_smul' r f := by
    have h : (curry' (r • f) : 𝟙_ X.Modules ⟶ _) =
        curry' f ≫ globalSectionsSmul _ (baseRingToGlobalSections R X r) := by
      rw [smul_eq_comp_globalSectionsSmul, ← curry'_ihom_map, ihom_map_globalSectionsSmul]
    apply (cohomologyZeroBaseLinearEquiv R X _).injective
    rw [RingHom.id_apply, _root_.map_smul, cohomologyZeroBaseLinearEquiv_apply,
      cohomologyZeroBaseLinearEquiv_apply, base_smul_globalSections]
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
      cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom]
    exact (congrArg _ h).trans
      ((unitHomEquivTop_curry'_comp _ _).trans (globalSectionsSmul_app_top_apply _ _ _))

variable (R) in
/-- The linear equivalence `Hom(M, N) ≃ H⁰(X, 𝓗om(M, N))` is the additive one. -/
@[simp]
lemma homLinearEquivCohomologyZeroIhom_apply (f : M ⟶ N) :
    homLinearEquivCohomologyZeroIhom R M N f = homAddEquivCohomologyZeroIhom M N f :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
