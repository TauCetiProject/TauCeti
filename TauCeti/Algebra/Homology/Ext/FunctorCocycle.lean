/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Homology.Ext.Total

/-!
# 1-cocycles of functors and their `Ext¹` extension classes

A 1-cocycle `D : CategoryTheory.FunctorCocycle F G` between functors `F, G : C ⥤ 𝒜` into a
preadditive category attaches to each morphism `f : c ⟶ d` a morphism `D.component f : F.obj c ⟶
G.obj d` satisfying `D(f ≫ g) = D(f) ≫ G(g) + F(f) ≫ D(g)`.

When `𝒜` has binary biproducts, `D` twists `c ↦ G.obj c ⊞ F.obj c` into an extension
`D.extension : ShortComplex (C ⥤ 𝒜)` of `F` by `G`. When `𝒜` also has a zero object, `D.extension`
is short exact (`shortExact_extension`). When `𝒜` is abelian and `C ⥤ 𝒜` has `Ext`, this defines
`D.extClass ∈ Ext¹(F, G)` and `D.totalExtClass ∈ TotalExt F G`.

## Main definitions and results

* `CategoryTheory.FunctorCocycle`, `CategoryTheory.FunctorCocycle.component_id`,
  `CategoryTheory.FunctorCocycle.whiskerLeft`: 1-cocycles between functors, vanishing on
  identities, and restriction along `φ : C' ⥤ C`.
* `CategoryTheory.FunctorCocycle.extension`, `CategoryTheory.FunctorCocycle.shortExact_extension`,
  `CategoryTheory.FunctorCocycle.extClass`, `CategoryTheory.FunctorCocycle.totalExtClass`: the
  twisted direct-sum extension `0 ⟶ G ⟶ E ⟶ F ⟶ 0`, its short exactness, and its `Ext¹` /
  `TotalExt` classes.
* `CategoryTheory.FunctorCocycle.extClass_comp_mk₀`,
  `CategoryTheory.FunctorCocycle.extClass_naturality`,
  `CategoryTheory.FunctorCocycle.mapExactFunctor_extClass_whiskeringLeft`: comparison with a short
  exact sequence via an objectwise section, naturality under intertwining transformations, and
  compatibility with restriction along `φ : C' ⥤ C`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.Cocycle`, `extension`, `shortExact_extension`, `cohomClass`,
`cohomClass_comp_eq_extClass`, `cohomClass_naturality`, `map_cohomClass_restrict`).
-/

public section

open CategoryTheory Limits Abelian
open scoped ZeroObject

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

/-- A 1-cocycle from `F` to `G`: morphisms `component f : F.obj c ⟶ G.obj d` for `f : c ⟶ d`
satisfying `component (f ≫ g) = component f ≫ G.map g + F.map f ≫ component g`. -/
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
@[expose, simps]
def whiskerLeft {C' : Type u₃} [Category.{v₃} C'] (φ : C' ⥤ C) :
    FunctorCocycle (φ ⋙ F) (φ ⋙ G) where
  component f := D.component (φ.map f)
  cocycle_comp f g := by simp [D.cocycle_comp]

end Preadditive

section Extension

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Preadditive 𝒜]
  [HasBinaryBiproducts 𝒜] {F G : C ⥤ 𝒜} (D : FunctorCocycle F G)

/-- The extension `0 ⟶ G ⟶ E ⟶ F ⟶ 0` attached to a 1-cocycle `D`, where `E.obj c = G.obj c ⊞
F.obj c` and `f` acts by `(y, x) ↦ (G.map f y + D.component f x, F.map f x)`. -/
@[expose]
noncomputable def extension : ShortComplex (C ⥤ 𝒜) where
  X₁ := G
  X₂ :=
    { obj c := G.obj c ⊞ F.obj c
      map f :=
        biprod.desc (G.map f ≫ biprod.inl) (D.component f ≫ biprod.inl + F.map f ≫ biprod.inr)
      map_id c := by ext <;> simp
      map_comp f g := by ext <;> simp [D.cocycle_comp, Preadditive.add_comp, Preadditive.comp_add] }
  X₃ := F
  f := { app _ := biprod.inl, naturality _ _ _ := by simp }
  g := { app _ := biprod.snd, naturality _ _ _ := by ext <;> simp [Preadditive.add_comp] }
  zero := by ext c; simp

/-- The extension attached to a 1-cocycle is short exact in any preadditive category with a zero
object and binary biproducts. -/
theorem shortExact_extension [HasZeroObject 𝒜] : D.extension.ShortExact := by
  -- At each object `c`, `D.extension` evaluates to the split sequence `G c ⟶ G c ⊞ F c ⟶ F c`.
  let split (c : C) : (D.extension.map ((evaluation C 𝒜).obj c)).Splitting :=
    ShortComplex.Splitting.mk (r := biprod.fst) (s := biprod.inr)
      (by simp [extension]) (by simp [extension]) biprod.total
  have hi : IsLimit (KernelFork.ofι D.extension.f D.extension.zero) :=
    evaluationJointlyReflectsLimits _ fun c ↦
      (isLimitMapConeForkEquiv _ _).symm (split c).fIsKernel
  have hp : IsColimit (CokernelCofork.ofπ D.extension.g D.extension.zero) :=
    evaluationJointlyReflectsColimits _ fun c ↦
      (isColimitMapCoconeCoforkEquiv _ _).symm (split c).gIsCokernel
  have hf' : hi.lift (KernelFork.ofι D.extension.f D.extension.zero) = 𝟙 G :=
    Fork.IsLimit.hom_ext hi (by rw [Fork.IsLimit.lift_ι]; exact (Category.id_comp _).symm)
  have hg' : hp.desc (CokernelCofork.ofπ D.extension.g D.extension.zero) = 𝟙 F :=
    Cofork.IsColimit.hom_ext hp (by rw [Cofork.IsColimit.π_desc]; exact (Category.comp_id _).symm)
  let hL : D.extension.LeftHomologyData :=
    { K := G, H := 0, i := D.extension.f, wi := D.extension.zero, hi := hi, π := 0,
      wπ := comp_zero,
      hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _
        (by rw [hf']; exact IsIso.epi_of_iso (𝟙 G)) (isZero_zero _) }
  let hR : D.extension.RightHomologyData :=
    { Q := F, H := 0, p := D.extension.g, wp := D.extension.zero, hp := hp, ι := 0,
      wι := zero_comp,
      hι := KernelFork.IsLimit.ofMonoOfIsZero _
        (by rw [hg']; exact IsIso.mono_of_iso (𝟙 F)) (isZero_zero _) }
  exact ShortComplex.ShortExact.mk' ⟨⟨hL, hR, Iso.refl 0,
    by simp only [hL, hR, Iso.refl_hom, comp_zero]; exact D.extension.zero.symm⟩, isZero_zero _⟩
    (mono_of_isLimit_fork hi) (epi_of_isColimit_cofork hp)

end Extension

section Abelian

variable {C : Type u₁} [Category.{v₁} C] {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Abelian 𝒜]
  {F G : C ⥤ 𝒜} (D : FunctorCocycle F G) [HasExt.{w} (C ⥤ 𝒜)]

/-- The class in `Ext¹(F, G)` of the extension attached to a 1-cocycle `D`. -/
noncomputable abbrev extClass : Ext.{w} F G 1 := D.shortExact_extension.extClass

/-- The class in `TotalExt F G` (in degree `1`) of the extension attached to a 1-cocycle `D`. -/
noncomputable abbrev totalExtClass : TotalExt.{w} F G := DirectSum.of _ 1 D.extClass

/-- Comparison of `D.extClass` with the extension class of a short exact sequence `S` via an
objectwise section `σ c : F.obj c ⟶ S.X₂.obj c` whose failure of naturality is measured by `D`. -/
theorem extClass_comp_mk₀ {S : ShortComplex (C ⥤ 𝒜)} (hS : S.ShortExact)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g.app c = α.app c)
    (h_cocycle : ∀ {c d : C} (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β.app d ≫ S.f.app d + F.map f ≫ σ d) :
    D.extClass.comp (Ext.mk₀ β) (add_zero 1) = (Ext.mk₀ α).comp hS.extClass (zero_add 1) := by
  let τ : D.extension.X₂ ⟶ S.X₂ :=
    { app c := biprod.desc (β.app c ≫ S.f.app c) (σ c)
      naturality c d f := by
        apply biprod.hom_ext'
        · simp [extension, S.f.naturality]
        · simp [extension, h_cocycle, Preadditive.add_comp] }
  have h_left : β ≫ S.f = D.extension.f ≫ τ := by ext c; simp [extension, τ]
  have h_right : τ ≫ S.g = D.extension.g ≫ α := by
    ext c
    have h0 : S.f.app c ≫ S.g.app c = 0 := congrArg (fun η ↦ η.app c) S.zero
    apply biprod.hom_ext' <;> simp [extension, τ, h0, h_lift]
  exact D.shortExact_extension.extClass_naturality hS ⟨β, τ, α, h_left, h_right⟩

/-- Naturality of `D.extClass` under natural transformations intertwining two 1-cocycles. -/
theorem extClass_naturality {F' G' : C ⥤ 𝒜} (D' : FunctorCocycle F' G')
    (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ {c d : C} (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.extClass.comp (Ext.mk₀ β) (add_zero 1) = (Ext.mk₀ α).comp D'.extClass (zero_add 1) := by
  refine D.extClass_comp_mk₀ D'.shortExact_extension α β (fun c ↦ α.app c ≫ biprod.inr)
    (fun c ↦ by simp [extension]) fun {c d} f ↦ ?_
  simp only [extension, Category.assoc, biprod.inr_desc, Preadditive.comp_add,
    reassoc_of% (h_comm f), ← α.naturality_assoc]
  rfl

/-- Restricting `D.extClass` along a functor `φ : C' ⥤ C` gives `(D.whiskerLeft φ).extClass`. -/
theorem mapExactFunctor_extClass_whiskeringLeft {C' : Type u₃} [Category.{v₃} C']
    [HasExt.{w'} (C' ⥤ 𝒜)] (φ : C' ⥤ C) :
    D.extClass.mapExactFunctor ((Functor.whiskeringLeft C' C 𝒜).obj φ) =
      (D.whiskerLeft φ).extClass :=
  Ext.mapExactFunctor_extClass _ D.shortExact_extension

end Abelian

end FunctorCocycle

end CategoryTheory
