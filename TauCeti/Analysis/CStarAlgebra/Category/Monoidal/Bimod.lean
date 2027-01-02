/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Functor
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
import TauCeti.Analysis.CStarAlgebra.Category.Hom.Space

/-!
# Norms on bimodule morphisms in C*-categories

Let `P` and `R` be monoid objects of a monoidal category whose Hom spaces are normed. A morphism of
`P`-`R`-bimodules has the norm of its underlying morphism. In a C*-category for which tensoring with
`P` on the left and with `R` on the right are complex linear dagger functors, compatibility with the
actions is a closed linear condition, so the morphisms of bimodules form a closed subspace of the
Hom space of the ambient category.

## Main declarations

* `Bimod.instNorm`: the norm of a morphism of bimodules.
* `Bimod.isClosed_range_hom`: morphisms of bimodules form a closed subspace of the Hom space of the
  ambient category.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}

namespace Bimod

/-- A morphism of bimodules has the norm of its underlying morphism. -/
instance instNorm [∀ X Y : C, Norm (X ⟶ Y)] (M N : Bimod P R) : Norm (M ⟶ N) where
  norm f := ‖f.hom‖

/-- The norm of a morphism of bimodules is the norm of its underlying morphism. -/
theorem norm_def [∀ X Y : C, Norm (X ⟶ Y)] {M N : Bimod P R} (f : M ⟶ N) :
    ‖f‖ = ‖f.hom‖ := (rfl)

/-- The norm of a morphism of bimodules given by a morphism `g` which is compatible with the actions
is the norm of `g`. -/
@[simp]
theorem norm_mk [∀ X Y : C, Norm (X ⟶ Y)] {M N : Bimod P R} (g : M.X ⟶ N.X)
    (hl : M.actLeft ≫ g = P.X ◁ g ≫ N.actLeft) (hr : M.actRight ≫ g = g ▷ R.X ≫ N.actRight) :
    @norm (M ⟶ N) _ ⟨g, hl, hr⟩ = ‖g‖ := (rfl)

open TauCeti TauCeti.CStarCategory

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [(tensorLeft P.X).Additive] [(tensorLeft P.X).Linear ℂ] [(tensorLeft P.X).PreservesDagger]
  [(tensorRight R.X).Additive] [(tensorRight R.X).Linear ℂ] [(tensorRight R.X).PreservesDagger]

attribute [local instance] normedAddCommGroup normedSpace

/-- If tensoring with `P` on the left and with `R` on the right are complex linear dagger functors
of a C*-category, then the morphisms between two `P`-`R`-bimodules form a closed subspace of the
morphisms between their underlying objects. -/
theorem isClosed_range_hom (M N : Bimod P R) :
    IsClosed (Set.range (Hom.hom : (M ⟶ N) → (M.X ⟶ N.X))) := by
  have h : Set.range (Hom.hom : (M ⟶ N) → (M.X ⟶ N.X)) = homSubmodule ℂ M N := by
    rw [← Subtype.range_val (s := (homSubmodule ℂ M N : Set (M.X ⟶ N.X))),
      ← (homSubmoduleEquiv ℂ M N).surjective.range_comp]
    exact congrArg Set.range (funext fun f ↦ (homSubmoduleEquiv_apply ℂ f).symm)
  have h' : (homSubmodule ℂ M N : Set (M.X ⟶ N.X)) =
      {g | leftCompCLM N.X M.actLeft g =
        ((rightCompCLM (P.X ⊗ M.X) N.actLeft).comp ((tensorLeft P.X).mapCLM M.X N.X)) g} ∩
      {g | leftCompCLM N.X M.actRight g =
        ((rightCompCLM (M.X ⊗ R.X) N.actRight).comp ((tensorRight R.X).mapCLM M.X N.X)) g} := by
    ext g
    have hl : (tensorLeft P.X).mapCLM M.X N.X g = P.X ◁ g := (tensorLeft P.X).mapCLM_apply _ _ g
    have hr : (tensorRight R.X).mapCLM M.X N.X g = g ▷ R.X := (tensorRight R.X).mapCLM_apply _ _ g
    simp [hl, hr]
  rw [h, h']
  exact (ContinuousLinearMap.isClosed_eqLocus _ _).inter (ContinuousLinearMap.isClosed_eqLocus _ _)

end Bimod
