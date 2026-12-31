/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Étaleness from an étale part of a flat base change

Let `θ : Y ⟶ Z` be locally of finite presentation and `z : Z' ⟶ Z` flat. By flat descent `θ` is
étale if its base change `Y ×_Z Z' ⟶ Z'` is étale and `z` is surjective. This file shows that it is
enough to know this on a part of `Y ×_Z Z'` that covers `Y`: if `g : N ⟶ Y ×_Z Z'` is flat, `N ⟶ Z'`
is étale and `N ⟶ Y` is surjective, then `θ` is étale
(`AlgebraicGeometry.Etale.of_comp_pullback_snd`). No surjectivity of `z` and no quasi-compactness
is needed.

For the smooth groupoid `R ⇉ U` of a smooth atlas of a stack this applies to a slice `W ⟶ U` of the
atlas for which an open part of `R ×_U W` is étale over `U` and surjects onto `W`: such a slice is
étale over the stack.

## References

* [Stacks Project, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3), where slices of a
  smooth atlas are shown to be étale over the stack.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {N Y Z Z' : Scheme.{u}}

/-- Let `θ : Y ⟶ Z` be locally of finite presentation, `z : Z' ⟶ Z` flat and `g : N ⟶ Y ×_Z Z'`
flat. If `N ⟶ Z'` is flat and unramified (for instance étale) and `N ⟶ Y` is surjective, then `θ` is
étale. -/
theorem Etale.of_comp_pullback_snd (θ : Y ⟶ Z) (z : Z' ⟶ Z) [LocallyOfFinitePresentation θ]
    [Flat z] (g : N ⟶ pullback θ z) [Flat g] [Flat (g ≫ pullback.snd θ z)]
    [FormallyUnramified (g ≫ pullback.snd θ z)] [LocallyOfFiniteType (g ≫ pullback.snd θ z)]
    [Surjective (g ≫ pullback.fst θ z)] : Etale θ := by
  have : Flat ((g ≫ pullback.fst θ z) ≫ θ) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    infer_instance
  have : Flat θ := .of_comp_surjective (g ≫ pullback.fst θ z) θ
  -- It remains to show that the diagonal of `θ` is flat. After composition with `N ⟶ Y` it factors
  -- through the diagonal of `N ⟶ Z'`.
  let m := pullback.map (g ≫ pullback.snd θ z) (g ≫ pullback.snd θ z) (pullback.snd θ z)
    (pullback.snd θ z) g g (𝟙 _) (by simp) (by simp)
  let m' := pullback.map (pullback.snd θ z) (pullback.snd θ z) θ θ (pullback.fst θ z)
    (pullback.fst θ z) z pullback.condition.symm pullback.condition.symm
  have hm : Flat m := MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› (by simp) (by simp)
  have hm' : Flat m' :=
    MorphismProperty.of_isPullback (IsPullback.pullback_map (.flip <| .of_hasPullback θ z)
      (.flip <| .of_hasPullback θ z)) ‹Flat z›
  have h : (g ≫ pullback.fst θ z) ≫ pullback.diagonal θ =
      pullback.diagonal (g ≫ pullback.snd θ z) ≫ m ≫ m' := by
    apply pullback.hom_ext <;> simp [m, m']
  have : Flat ((g ≫ pullback.fst θ z) ≫ pullback.diagonal θ) := by
    rw [h]
    infer_instance
  have : Flat (pullback.diagonal θ) :=
    .of_comp_surjective (g ≫ pullback.fst θ z) (pullback.diagonal θ)
  have : IsOpenImmersion (pullback.diagonal θ) := .of_flat_of_mono _
  exact .of_formallyUnramified_of_flat θ

end AlgebraicGeometry
