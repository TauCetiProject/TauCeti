/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Translations of a group scheme as automorphisms of its underlying scheme

Let `G` be a group scheme over `S`. Left translation by an `S`-point `x` of `G` is an automorphism
of `G` over `S`, and forgetting the structure morphism gives an automorphism `t_x` of the scheme
`G`. This file packages `x ↦ t_x` as a group homomorphism from the `S`-points of `G` to the
automorphisms of the underlying scheme of `G`, and shows that it is injective. In particular `t_x`
is a homeomorphism, so translating a morphism to `G` by `x` keeps its image open.

## Main declarations

* `TauCeti.AlgebraicGeometry.leftTranslationAut G`: the left translations of `G` by its
  `S`-points, as automorphisms of the underlying scheme, with
  `leftTranslationAut_apply_asIso_hom` computing them.
* `TauCeti.AlgebraicGeometry.leftTranslationAut_injective`: distinct `S`-points give distinct
  translations.
* `TauCeti.AlgebraicGeometry.isOpen_range_toUnit_comp_mul_left_iff`: the image of `x * f` is open if
  and only if the image of `f` is, for a morphism `f` to `G` and an `S`-point `x` of `G`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The left translations of the underlying scheme of a group scheme `G` over `S` by its `S`-points,
as a homomorphism to the automorphisms of the scheme `G`. -/
noncomputable def leftTranslationAut : (𝟙_ (Over S) ⟶ G) →* Aut G.left :=
  ((Over.forget S).mapAut G).comp leftTranslationHom

variable {G}

/-- The automorphism `leftTranslationAut G x` of the scheme `G` is the translation by `x`. -/
@[simp]
theorem leftTranslationAut_apply_asIso_hom (x : 𝟙_ (Over S) ⟶ G) :
    (leftTranslationAut G x).asIso.hom = (leftTranslation x).hom.left := by
  unfold leftTranslationAut
  simp only [MonoidHom.coe_comp, Function.comp_apply, Functor.mapAut_apply_asIso,
    Functor.mapIso_hom, leftTranslationHom_apply_asIso, Over.forget_map]

/-- Distinct `S`-points translate the underlying scheme of `G` differently. -/
theorem leftTranslationAut_injective : Function.Injective (leftTranslationAut G) := by
  unfold leftTranslationAut
  exact ((Over.forget S).mapAut_injective G).comp leftTranslationHom_injective

/-- For a morphism `f : X ⟶ G` over `S` and an `S`-point `x` of `G`, the image of the translate
`y ↦ x * f y` is open if and only if the image of `f` is. -/
@[simp]
theorem isOpen_range_toUnit_comp_mul_left_iff {X : Over S} (x : 𝟙_ (Over S) ⟶ G) (f : X ⟶ G) :
    IsOpen (Set.range ((toUnit X ≫ x) * f).left) ↔ IsOpen (Set.range f.left) := by
  have h : Set.range ((toUnit X ≫ x) * f).left =
      (leftTranslation x).hom.left '' Set.range f.left := by
    simp only [← comp_leftTranslation_hom, Over.comp_left, Scheme.Hom.comp_base, TopCat.hom_comp,
      ContinuousMap.coe_comp, Set.range_comp]
  rw [h]
  exact (leftTranslation x).hom.left.isOpenEmbedding.isOpen_iff_image_isOpen.symm

end TauCeti.AlgebraicGeometry
