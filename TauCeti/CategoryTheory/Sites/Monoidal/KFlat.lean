/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.Forget.Corepresentable
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Free
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Sites.Monoidal.Exact

/-!
# K-flat resolutions of complexes of sheaves of `Λ`-modules

Let `Λ` be a commutative ring and `J` a Grothendieck topology on a category `C`, which may be
large, such that presheaves of `Λ`-modules can be sheafified and sheafification is compatible with
tensor products. Every sheaf `F` of `Λ`-modules is a quotient, functorially, of the flat sheaf
`Λ[F]`, the sheafification of the presheaf `U ↦ Λ[F(U)]` of free modules on the sets of sections.
The cell attachment construction of `TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution` along
these covers resolves every unbounded complex of sheaves of `Λ`-modules by a K-flat one, so K-flat
complexes form a left derivability structure for quasi-isomorphisms. This is the input for the
derived tensor product `TauCeti.derivedTensor (Sheaf J (ModuleCat Λ))`.

Sheaves of modules over a sheaf of rings on a small site are treated in
`TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat`. The small étale site of a scheme
is large, and its sheaves of `Λ`-modules are valued in `ModuleCat Λ`, so they need the version of
this file.

## Main declarations

* `CategoryTheory.Sheaf.freeCover J Λ`: the functor `F ↦ Λ[F]`, with the epimorphisms
  `CategoryTheory.Sheaf.freeCoverπ J Λ : Λ[F] ⟶ F`.
* `CategoryTheory.Sheaf.preservesFiniteLimits_tensorLeft_freeCover_obj`: the sheaves `Λ[F]` are
  flat.
* `CategoryTheory.Sheaf.isLeftDerivabilityStructure_kFlat_localizerMorphism`: the K-flat left
  derivability structure.

## References

* The Stacks Project, Cohomology on Sites, Section 21.17, Flat resolutions.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w₁ w₂ u

namespace CategoryTheory.Sheaf

attribute [local instance] monoidalCategory

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (Λ : Type u) [CommRing Λ]
  [HasSheafify J (ModuleCat.{u} Λ)]

/-- Sheaves of `Λ`-modules have countable coproducts. This shortcut and
`CategoryTheory.Sheaf.hasColimitsOfShape_discrete_moduleCat` let instance search find the graded
tensor products of sheaves of `Λ`-modules without trying to replace the site by a small one. -/
instance hasCountableCoproducts_moduleCat : HasCountableCoproducts (Sheaf J (ModuleCat.{u} Λ)) :=
  ⟨fun _ ↦ Sheaf.instHasColimitsOfShape⟩

/-- Sheaves of `Λ`-modules have coproducts indexed by countable types. -/
instance hasColimitsOfShape_discrete_moduleCat {β : Type} [Countable β] :
    HasColimitsOfShape (Discrete β) (Sheaf J (ModuleCat.{u} Λ)) :=
  Sheaf.instHasColimitsOfShape

/-- The functor sending a sheaf `F` of `Λ`-modules to the sheafification of the presheaf
`U ↦ Λ[F(U)]` of free modules on its sets of sections. -/
noncomputable abbrev freeCover : Sheaf J (ModuleCat.{u} Λ) ⥤ Sheaf J (ModuleCat.{u} Λ) :=
  sheafCompose J (forget (ModuleCat.{u} Λ)) ⋙ composeAndSheafify J (ModuleCat.free Λ)

/-- The natural map `Λ[F] ⟶ F`, the counit of the free-forgetful adjunction for sheaves. -/
noncomputable abbrev freeCoverπ : freeCover J Λ ⟶ 𝟭 _ :=
  (adjunction J (ModuleCat.adj Λ)).counit

/-- Every sheaf of `Λ`-modules is a quotient of the free sheaf on its sections. -/
instance epi_freeCoverπ_app (F : Sheaf J (ModuleCat.{u} Λ)) : Epi ((freeCoverπ J Λ).app F) :=
  inferInstance

variable [(J.W (A := ModuleCat.{u} Λ)).IsMonoidal]

/-- The free sheaf of `Λ`-modules on a sheaf of sets is flat. -/
instance preservesFiniteLimits_tensorLeft_composeAndSheafify_free_obj (F : Sheaf J (Type u)) :
    PreservesFiniteLimits
      (tensorLeft ((composeAndSheafify J (ModuleCat.free Λ)).obj F)) := by
  have (U : Cᵒᵖ) :
      PreservesFiniteLimits (tensorLeft ((F.obj ⋙ ModuleCat.free Λ).obj U)) :=
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp
      (inferInstanceAs (Module.Flat Λ ((ModuleCat.free Λ).obj (F.obj.obj U))))
  exact preservesFiniteLimits_tensorLeft_presheafToSheaf_obj (F.obj ⋙ ModuleCat.free Λ)

/-- The free covers `Λ[F]` are flat. -/
instance preservesFiniteLimits_tensorLeft_freeCover_obj (F : Sheaf J (ModuleCat.{u} Λ)) :
    PreservesFiniteLimits (tensorLeft ((freeCover J Λ).obj F)) :=
  preservesFiniteLimits_tensorLeft_composeAndSheafify_free_obj J Λ _

/-- **The K-flat left derivability structure for sheaves of `Λ`-modules.** The inclusion of K-flat
cochain complexes of sheaves of `Λ`-modules into all cochain complexes is a left derivability
structure with respect to quasi-isomorphisms. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism :
    (CochainComplex.KFlat.localizerMorphism
      (Sheaf J (ModuleCat.{u} Λ))).IsLeftDerivabilityStructure :=
  CochainComplex.KFlat.isLeftDerivabilityStructure_localizerMorphism _ (freeCoverπ J Λ)

/-- **Exact monoidal functors commute with derived tensor products of sheaves of `Λ`-modules.**
Let `F` be an exact monoidal functor on sheaves of `Λ`-modules which preserves countable coproducts
and sequential colimits. If `F` sends every free cover `Λ[G]` to a flat object, then the canonical
comparison `F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)` is an isomorphism for all `X` and `Y` in the unbounded derived
category. -/
theorem isIso_mapDerivedTensorComparison_of_flat_map_freeCover
    [HasDerivedCategory.{w₁} (Sheaf J (ModuleCat.{u} Λ))]
    [BraidedCategory (Sheaf J (ModuleCat.{u} Λ))]
    {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
    [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [BraidedCategory D] [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
    [HasDerivedCategory.{w₂} D] [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]
    [∀ X : D, PreservesColimitsOfShape ℕ (tensorRight X)]
    [HasColimitsOfShape (Discrete ℤ) D]
    [∀ X : D, PreservesColimitsOfShape (Discrete ℤ) (tensorRight X)]
    [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
    (F : Sheaf J (ModuleCat.{u} Λ) ⥤ D) [F.Additive] [F.Monoidal]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesColimitsOfShape ℕ F]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
    (hF : ∀ G, PreservesFiniteLimits (tensorLeft (F.obj ((freeCover J Λ).obj G)))) :
    IsIso (F.mapDerivedTensorComparison F.mapCochainTensorCurriedIso.hom) :=
  F.isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ fun K ↦
    ⟨_, (CochainComplex.kFlatResolutionNatTrans (freeCover J Λ) (freeCoverπ J Λ)).app K,
      inferInstance, by
        rw [CochainComplex.kFlatResolutionFunctor_obj]
        exact F.isKFlat_map_kFlatResolution _ _ K, fun _ _ ↦ inferInstance⟩

end CategoryTheory.Sheaf
