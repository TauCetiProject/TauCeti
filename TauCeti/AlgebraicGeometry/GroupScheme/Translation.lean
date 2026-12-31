/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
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

More generally, a point `σ` of `G` with values in an `S`-scheme `T` gives the translation
`(g, t) ↦ σ(t) * g` from `G × T` to `G`. It is an open map when `T` is universally open over `S`,
and a closed map when `T` is universally closed over `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.leftTranslationAut G`: the left translations of `G` by its
  `S`-points, as automorphisms of the underlying scheme, with
  `leftTranslationAut_apply_asIso_hom` computing them.
* `TauCeti.AlgebraicGeometry.leftTranslationAut_injective`: distinct `S`-points give distinct
  translations.
* `TauCeti.AlgebraicGeometry.isHomeomorph_mulLeft_left`: left translation by an `S`-point is a
  homeomorphism of the underlying space.
* `TauCeti.AlgebraicGeometry.isOpenMap_mul_fst` and
  `TauCeti.AlgebraicGeometry.isClosedMap_mul_fst`: translation by a `T`-point is open,
  respectively closed, when `T` is universally open, respectively universally closed, over `S`.
* `TauCeti.AlgebraicGeometry.isOpen_range_toUnit_comp_mul_left_iff`: the image of `x * f` is open if
  and only if the image of `f` is, for a morphism `f` to `G` and an `S`-point `x` of `G`.
* `TauCeti.AlgebraicGeometry.leftTranslationOpenCover`: the open cover of `G` by the translates of
  an open immersion, and
  `TauCeti.AlgebraicGeometry.property_hom_of_forall_exists_mem_range_leftTranslation`: a property
  local at the source holds for `G` over `S` if it holds for an open piece whose translates
  cover `G`.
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

/-- Left translation by an `S`-point of a group scheme over `S` is a homeomorphism of the underlying
space. -/
theorem isHomeomorph_mulLeft_left (x : 𝟙_ (Over S) ⟶ G) :
    IsHomeomorph (MonObj.mulLeft x).left := by
  have h : (MonObj.mulLeft x).left = (leftTranslationAut G x).asIso.hom := by
    simp [leftTranslation_hom]
  rw [h]
  exact (Scheme.homeoOfIso (leftTranslationAut G x).asIso).isHomeomorph

/-- If `T` is universally open over `S` (for example, if `S` is the spectrum of a field),
translation `(g, t) ↦ σ(t) * g` by a `T`-point `σ` of `G` is an open map `G × T ⟶ G`: it is the
first projection, which is universally open, after the automorphism
`TauCeti.leftTranslationProd σ`. -/
theorem isOpenMap_mul_fst {T : Over S} [UniversallyOpen T.hom] (σ : T ⟶ G) :
    IsOpenMap ((snd G T ≫ σ) * fst G T).left := by
  have : UniversallyOpen (fst G T).left := by
    rw [Over.fst_left]
    infer_instance
  rw [← leftTranslationProd_hom_fst σ, Over.comp_left]
  exact Scheme.Hom.isOpenMap _

/-- If `T` is universally closed over `S` (for example finite or proper), translation
`(g, t) ↦ σ(t) * g` by a `T`-point `σ` of `G` is a closed map `G × T ⟶ G`: it is the first
projection, which is universally closed, after the automorphism `TauCeti.leftTranslationProd σ`. -/
theorem isClosedMap_mul_fst {T : Over S} [UniversallyClosed T.hom] (σ : T ⟶ G) :
    IsClosedMap ((snd G T ≫ σ) * fst G T).left := by
  have : UniversallyClosed (fst G T).left := by
    rw [Over.fst_left]
    infer_instance
  rw [← leftTranslationProd_hom_fst σ, Over.comp_left]
  exact Scheme.Hom.isClosedMap _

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

section Cover

variable {J : Type*} {U : Scheme.{u}} (f : U ⟶ G.left) [IsOpenImmersion f]
  (x : J → (𝟙_ (Over S) ⟶ G))
  (h : ∀ y : G.left, ∃ i, y ∈ Set.range (f ≫ (leftTranslation (x i)).hom.left))

/-- **The open cover of a group scheme by translates**: a family of `S`-points `x i` whose
translations move an open immersion `f` to a covering family gives an open cover. -/
@[expose, simps! I₀ X f]
noncomputable def leftTranslationOpenCover : G.left.OpenCover :=
  .mkOfCovers J (fun _ => U) (fun i => f ≫ (leftTranslation (x i)).hom.left) h

include h in
/-- **A property that is local at the source passes from an open piece of a group scheme to the
group scheme** if translates of the piece by `S`-points cover it, because translations are
automorphisms over `S`. -/
theorem property_hom_of_forall_exists_mem_range_leftTranslation {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (hf : P (f ≫ G.hom)) : P G.hom := by
  have hP (i : J) : P ((f ≫ (leftTranslation (x i)).hom.left) ≫ G.hom) := by
    rwa [Category.assoc, Over.w]
  -- The members of the cover are the translates by definition.
  exact IsZariskiLocalAtSource.of_openCover (leftTranslationOpenCover f x h) hP

end Cover

end TauCeti.AlgebraicGeometry
