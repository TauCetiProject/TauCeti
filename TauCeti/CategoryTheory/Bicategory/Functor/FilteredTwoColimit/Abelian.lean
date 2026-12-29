/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Limits
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear

/-!
# Abelian filtered 2-colimits and exactness of their stage functors

By preservation of finite limits and colimits for the stage functors, exact transitions
between abelian categories give exact stage functors.

If the index category is filtered, the stages are abelian and the transitions are exact,
then the 2-colimit is abelian. To prove this, represent each arrow up to isomorphism at a stage
and transport the coimage-to-image comparison along the exact stage functor.
This comparison argument adapts Mathlib’s `CategoryTheory.abelianOfAdjunction`.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor Limits

noncomputable section

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

/-- The filtered 2-colimit of abelian categories along exact functors is abelian. -/
instance abelian [IsFiltered J] [∀ i : J, Abelian (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor] :
    Abelian (FilteredTwoColimit F) := by
  have : ∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.Additive :=
    fun a ↦ Functor.additive_of_preserves_binary_products (F.map a.toLoc).toFunctor
  have h : ∀ {X Y : FilteredTwoColimit F} (f : X ⟶ Y), HasKernel f ∧ HasCokernel f := by
    intro X Y f
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [homMk_eq_ιCompIso_comp]
    exact ⟨hasKernel_iso_comp _ _, hasCokernel_epi_comp _ _⟩
  have : HasKernels (FilteredTwoColimit F) := ⟨fun f ↦ (h f).1⟩
  have : HasCokernels (FilteredTwoColimit F) := ⟨fun f ↦ (h f).2⟩
  have : ∀ {X Y : FilteredTwoColimit F} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    let e : Arrow.mk ((ι F k).map φ) ≅ Arrow.mk (homMk (X := X) (Y := Y) a b φ) :=
      Arrow.isoMk' _ _ ((ιCompIso (F := F) a).app X.obj) ((ιCompIso (F := F) b).app Y.obj)
        (by simp [homMk_eq_ιCompIso_comp])
    let i : Arrow.mk ((ι F k).map (Abelian.coimageImageComparison φ)) ≅
        Arrow.mk (Abelian.coimageImageComparison (homMk (X := X) (Y := Y) a b φ)) :=
      Abelian.PreservesCoimageImageComparison.iso (ι F k) φ ≪≫
        Abelian.coimageImageComparisonFunctor.mapIso e
    rw [Arrow.isIso_iff_isIso_of_isIso i.inv]
    infer_instance
  exact Abelian.ofCoimageImageComparisonIsIso

end

end TauCeti.CategoryTheory.FilteredTwoColimit
