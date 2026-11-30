/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# 1-cocycles of functors and their twisted extensions

A 1-cocycle `D : CategoryTheory.FunctorCocycle F G` between functors `F, G : C ⥤ 𝒜` into a
preadditive category attaches to each morphism `f : c ⟶ d` a morphism `D.component f : F.obj c ⟶
G.obj d` satisfying `D(f ≫ g) = D(f) ≫ G(g) + F(f) ≫ D(g)`.

When `𝒜` has binary biproducts, `D` twists the pointwise direct sum `c ↦ G.obj c ⊞ F.obj c` into
a functor `D.extensionFunctor : C ⥤ 𝒜` fitting into a short complex `D.extension : ShortComplex
(C ⥤ 𝒜)` with inclusion `D.extensionInl : G ⟶ D.extensionFunctor`, projection
`D.extensionSnd : D.extensionFunctor ⟶ F`, objectwise sections
`D.extensionInr c : F.obj c ⟶ D.extensionFunctor.obj c`, and universal morphism constructor
`D.extensionDesc`. When `𝒜` also has a zero object, `D.extension` is short exact
(`shortExact_extension`).

## Main definitions and results

* `CategoryTheory.FunctorCocycle`, `CategoryTheory.FunctorCocycle.component_id`,
  `CategoryTheory.FunctorCocycle.whiskerLeft`,
  `CategoryTheory.FunctorCocycle.whiskerLeft_component`: 1-cocycles between functors, vanishing
  on identities, and restriction along `φ : C' ⥤ C`.
* `CategoryTheory.FunctorCocycle.extensionFunctor`, `CategoryTheory.FunctorCocycle.extensionInl`,
  `CategoryTheory.FunctorCocycle.extensionSnd`, `CategoryTheory.FunctorCocycle.extensionInr`,
  `CategoryTheory.FunctorCocycle.extensionInl_comp_extensionSnd`,
  `CategoryTheory.FunctorCocycle.extensionInr_comp_extensionSnd`,
  `CategoryTheory.FunctorCocycle.extensionInr_comp_map`,
  `CategoryTheory.FunctorCocycle.extensionDesc`,
  `CategoryTheory.FunctorCocycle.extensionInl_comp_extensionDesc`,
  `CategoryTheory.FunctorCocycle.extensionInr_comp_extensionDesc`,
  `CategoryTheory.FunctorCocycle.extensionFunctor_hom_ext`: the twisted middle functor and its
  characteristic API.
* `CategoryTheory.FunctorCocycle.extension`, `CategoryTheory.FunctorCocycle.shortExact_extension`:
  the short complex `0 ⟶ G ⟶ D.extensionFunctor ⟶ F ⟶ 0` and its short exactness when `𝒜` has a
  zero object.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.Cocycle`, `extension`, `shortExact_extension`).
-/

public section

open CategoryTheory Limits

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

/-- A 1-cocycle from `F` to `G`: morphisms `component f : F.obj c ⟶ G.obj d` for `f : c ⟶ d`
satisfying `component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g`. -/
@[ext]
structure FunctorCocycle {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
    [Preadditive 𝒜] (F G : C ⥤ 𝒜) where
  /-- The morphism `F.obj c ⟶ G.obj d` attached to `f : c ⟶ d`. -/
  component {c d : C} : (c ⟶ d) → (F.obj c ⟶ G.obj d)
  /-- The cocycle rule `D(f ≫ g) = D(f) ≫ G(g) + F(f) ≫ D(g)`. -/
  cocycle_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g

namespace FunctorCocycle

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  {F G : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- Every 1-cocycle vanishes on identity morphisms. -/
@[simp]
theorem component_id (c : C) : D.component (𝟙 c) = 0 := by
  have h := D.cocycle_comp (𝟙 c) (𝟙 c)
  rw [Category.id_comp, G.map_id, F.map_id, Category.comp_id, Category.id_comp] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- Restricting a 1-cocycle along a functor `φ : C' ⥤ C`. -/
def whiskerLeft {C' : Type u₃} [Category.{v₃} C'] (φ : C' ⥤ C) :
    FunctorCocycle (φ ⋙ F) (φ ⋙ G) where
  component f := D.component (φ.map f)
  cocycle_comp f g := by simp [D.cocycle_comp]

/-- The component of a restricted 1-cocycle `D.whiskerLeft φ` at `f` is `D.component (φ.map f)`. -/
@[simp]
theorem whiskerLeft_component {C' : Type u₃} [Category.{v₃} C'] (φ : C' ⥤ C)
    {c d : C'} (f : c ⟶ d) : (D.whiskerLeft φ).component f = D.component (φ.map f) := by
  simp [whiskerLeft]

end Preadditive

section Extension

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  [HasBinaryBiproducts 𝒜] {F G : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- The middle functor `E : C ⥤ 𝒜` of the twisted extension attached to `D`, sending `c` to
`G.obj c ⊞ F.obj c` and `f : c ⟶ d` to `(y, x) ↦ (G.map f y + D.component f x, F.map f x)`. -/
noncomputable def extensionFunctor : C ⥤ 𝒜 where
  obj c := G.obj c ⊞ F.obj c
  map f := biprod.desc (G.map f ≫ biprod.inl) (D.component f ≫ biprod.inl + F.map f ≫ biprod.inr)
  map_id c := by ext <;> simp
  map_comp f g := by ext <;> simp [D.cocycle_comp, Preadditive.add_comp, Preadditive.comp_add]

/-- The canonical inclusion `G ⟶ D.extensionFunctor`. -/
noncomputable def extensionInl : G ⟶ D.extensionFunctor where
  app _ := biprod.inl
  naturality _ _ _ := by simp [extensionFunctor]

/-- The canonical projection `D.extensionFunctor ⟶ F`. -/
noncomputable def extensionSnd : D.extensionFunctor ⟶ F where
  app _ := biprod.snd
  naturality _ _ _ := by apply biprod.hom_ext' <;> simp [extensionFunctor, Preadditive.add_comp]

/-- The objectwise section `F.obj c ⟶ D.extensionFunctor.obj c` of `D.extensionSnd`. -/
noncomputable def extensionInr (c : C) : F.obj c ⟶ D.extensionFunctor.obj c := biprod.inr

/-- The inclusion `D.extensionInl` followed by the projection `D.extensionSnd` is zero. -/
@[reassoc (attr := simp)]
theorem extensionInl_comp_extensionSnd : D.extensionInl ≫ D.extensionSnd = 0 := by
  ext c
  simp [extensionInl, extensionSnd, extensionFunctor]

/-- `D.extensionInr c` is a section of `D.extensionSnd.app c`. -/
@[reassoc (attr := simp)]
theorem extensionInr_comp_extensionSnd (c : C) :
    D.extensionInr c ≫ D.extensionSnd.app c = 𝟙 (F.obj c) := by
  simp [extensionInr, extensionSnd, extensionFunctor]

/-- Failure of `D.extensionInr` to be natural along `f : c ⟶ d` is given by `D.component f`. -/
@[reassoc]
theorem extensionInr_comp_map {c d : C} (f : c ⟶ d) :
    D.extensionInr c ≫ D.extensionFunctor.map f =
      D.component f ≫ D.extensionInl.app d + F.map f ≫ D.extensionInr d := by
  simp [extensionInr, extensionInl, extensionFunctor]; rfl

/-- Construct a natural transformation `D.extensionFunctor ⟶ H` from `u : G ⟶ H` and objectwise
morphisms `σ c : F.obj c ⟶ H.obj c` whose failure of naturality matches `D`. -/
noncomputable def extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d) :
    D.extensionFunctor ⟶ H where
  app c := biprod.desc (u.app c) (σ c)
  naturality c d f := by
    apply biprod.hom_ext'
    · simp [extensionFunctor, u.naturality]
    · simp [extensionFunctor, hσ, Preadditive.add_comp]

/-- Precomposing `D.extensionDesc u σ hσ` with `D.extensionInl` recovers `u`. -/
@[reassoc (attr := simp)]
theorem extensionInl_comp_extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d) :
    D.extensionInl ≫ D.extensionDesc u σ hσ = u := by
  ext c
  simp [extensionInl, extensionDesc, extensionFunctor]

/-- Precomposing `(D.extensionDesc u σ hσ).app c` with `D.extensionInr c` recovers `σ c`. -/
@[reassoc (attr := simp)]
theorem extensionInr_comp_extensionDesc {H : C ⥤ 𝒜} (u : G ⟶ H) (σ : ∀ c : C, F.obj c ⟶ H.obj c)
    (hσ : ∀ {c d : C} (f : c ⟶ d), σ c ≫ H.map f = D.component f ≫ u.app d + F.map f ≫ σ d)
    (c : C) : D.extensionInr c ≫ (D.extensionDesc u σ hσ).app c = σ c := by
  simp [extensionInr, extensionDesc, extensionFunctor]

/-- Two natural transformations out of `D.extensionFunctor` agree if they agree after precomposing
with `D.extensionInl` and every `D.extensionInr c`. -/
theorem extensionFunctor_hom_ext {H : C ⥤ 𝒜} {φ ψ : D.extensionFunctor ⟶ H}
    (h₁ : D.extensionInl ≫ φ = D.extensionInl ≫ ψ)
    (h₂ : ∀ c : C, D.extensionInr c ≫ φ.app c = D.extensionInr c ≫ ψ.app c) : φ = ψ := by
  ext c
  apply biprod.hom_ext'
  · exact congrArg (fun η ↦ η.app c) h₁
  · exact h₂ c

/-- The extension `0 ⟶ G ⟶ D.extensionFunctor ⟶ F ⟶ 0` attached to a 1-cocycle `D`. -/
noncomputable abbrev extension : ShortComplex (C ⥤ 𝒜) :=
  ShortComplex.mk D.extensionInl D.extensionSnd D.extensionInl_comp_extensionSnd

/-- The extension attached to a 1-cocycle is short exact in any preadditive category with a zero
object and binary biproducts. -/
theorem shortExact_extension [HasZeroObject 𝒜] : D.extension.ShortExact := by
  let split (c : C) : (D.extension.map ((evaluation C 𝒜).obj c)).Splitting :=
    ShortComplex.Splitting.mk (r := biprod.fst) (s := biprod.inr)
      (by simp [extensionInl, extensionFunctor])
      (by simp [extensionSnd, extensionFunctor]) biprod.total
  have hi : IsLimit (KernelFork.ofι D.extension.f D.extension.zero) :=
    evaluationJointlyReflectsLimits _ fun c ↦
      (isLimitMapConeForkEquiv _ _).symm (split c).fIsKernel
  have hp : IsColimit (CokernelCofork.ofπ D.extension.g D.extension.zero) :=
    evaluationJointlyReflectsColimits _ fun c ↦
      (isColimitMapCoconeCoforkEquiv _ _).symm (split c).gIsCokernel
  have h : TauCeti.IsKernelCokernelPair D.extension := ⟨⟨hi⟩, ⟨hp⟩⟩
  have := h.hasHomology
  exact h.shortExact

end Extension

end FunctorCocycle

end CategoryTheory
