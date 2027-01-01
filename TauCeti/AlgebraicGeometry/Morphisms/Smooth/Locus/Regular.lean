/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Regular.Section
public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Smoothness at regular image points

Let `h : Y ⟶ X` be an `S`-morphism between schemes locally of finite presentation over `S`.
If `Y` is smooth at `y` over `S` and the local ring at `h y` is regular, then `X` is smooth at
`h y` over `S`. In particular, if `Y` is smooth over `S` and all stalks of `X` are regular,
the whole image lies in the smooth locus. For `Y = S` this is the statement that every section
of `X` over `S` lands in the smooth locus.

## Reference

Q. Liu and J. Tong, *Néron models of algebraic curves*, Corollary 3.2, p. 8,
[arXiv:1312.4822v1](https://arxiv.org/abs/1312.4822v1).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- `graphSection_fst` for the structure morphism `g` in place of `(Over.mk g).hom`. -/
private lemma graphSection_mk_fst {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (x : Over.mk g ⟶ Over.mk f) : graphSection x ≫ pullback.fst g f = 𝟙 Y := by
  simpa only [Over.mk_hom, Over.mk_left] using graphSection_fst x

/-- `graphSection_snd` for the structure morphism `g` in place of `(Over.mk g).hom`. -/
private lemma graphSection_mk_snd {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (x : Over.mk g ⟶ Over.mk f) : graphSection x ≫ pullback.snd g f = x.left := by
  simpa only [Over.mk_hom] using graphSection_snd x

/-- Let `Y` be locally of finite presentation over `S`. The graph of an `S`-morphism from `Y`
to `X` passes through a regular point above each smooth point of `Y` over `S` with regular
image in `X`. -/
theorem isRegularLocalRing_stalk_graphSection {X Y S : Scheme.{u}} (f : X ⟶ S)
    {g : Y ⟶ S} [LocallyOfFinitePresentation g] (x : Over.mk g ⟶ Over.mk f) (y : Y)
    (hy : y ∈ g.smoothLocus)
    [IsRegularLocalRing (X.presheaf.stalk (x.left y))] :
    IsRegularLocalRing ((pullback g f).presheaf.stalk (graphSection x y)) := by
  apply Scheme.mem_regularLocus.mp
  apply (pullback.snd g f).mem_regularLocus_of_mem_smoothLocus
  · apply g.preimage_smoothLocus_le_smoothLocus_pullback_snd f
    rw [← mem_preimage (graphSection x), ← comp_preimage, graphSection_mk_fst, id_preimage]
    exact hy
  · rw [← comp_apply, graphSection_mk_snd, Scheme.mem_regularLocus]
    infer_instance

/-- Let `Y` be locally of finite presentation over `S`. A smooth point of `Y` over `S` mapping
over `S` to a regular point has regular local ring. -/
theorem isRegularLocalRing_stalk_of_mem_smoothLocus_of_isRegularLocalRing {X Y S : Scheme.{u}}
    (f : X ⟶ S) {g : Y ⟶ S} [LocallyOfFinitePresentation g] {h : Y ⟶ X} (w : h ≫ f = g)
    (y : Y) (hy : y ∈ g.smoothLocus)
    [IsRegularLocalRing (X.presheaf.stalk (h y))] : IsRegularLocalRing (Y.presheaf.stalk y) := by
  let x : Over.mk g ⟶ Over.mk f := Over.homMk h w
  have : IsRegularLocalRing (X.presheaf.stalk (x.left y)) := by
    simp only [x, Over.homMk_left]
    infer_instance
  have := f.isRegularLocalRing_stalk_graphSection x y hy
  exact (pullback.fst g f).isRegularLocalRing_stalk_of_section (graphSection_mk_fst x) y

/-- The case of a smooth test scheme in
`mem_smoothLocus_of_mem_smoothLocus_of_isRegularLocalRing`. -/
private theorem mem_smoothLocus_of_smooth_of_isRegularLocalRing {X Y S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] {g : Y ⟶ S} [Smooth g] {h : Y ⟶ X}
    (w : h ≫ f = g) (y : Y) [IsRegularLocalRing (X.presheaf.stalk (h y))] :
    h y ∈ f.smoothLocus := by
  let x : Over.mk g ⟶ Over.mk f := Over.homMk h w
  have hs : graphSection x ≫ pullback.snd g f = h := by
    simpa only [x, Over.homMk_left] using graphSection_mk_snd x
  have : IsRegularLocalRing (X.presheaf.stalk (x.left y)) := by
    simp only [x, Over.homMk_left]
    infer_instance
  have := f.isRegularLocalRing_stalk_graphSection x y (by
    rw [smoothLocus_eq_top g]
    exact TopologicalSpace.Opens.mem_top _)
  -- the graph is a section of `pullback.fst g f` through a regular point, so this projection is
  -- smooth there, and its smooth locus is the preimage of that of `f` as `g` is flat
  rw [← hs, comp_apply, ← mem_preimage (pullback.snd g f),
    preimage_smoothLocus_eq_of_isPullback_of_flat (IsPullback.of_hasPullback g f).flip]
  exact (pullback.fst g f).mem_smoothLocus_of_isRegularLocalRing (graphSection_mk_fst x) y

/-- Let `X` and `Y` be locally of finite presentation over `S`. An `S`-morphism `h : Y ⟶ X`
sends a smooth point `y` over `S` into the relative smooth locus if the local ring at `h y`
is regular. -/
theorem mem_smoothLocus_of_mem_smoothLocus_of_isRegularLocalRing {X Y S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] {g : Y ⟶ S} [LocallyOfFinitePresentation g]
    {h : Y ⟶ X} (w : h ≫ f = g) (y : Y) (hy : y ∈ g.smoothLocus)
    [IsRegularLocalRing (X.presheaf.stalk (h y))] : h y ∈ f.smoothLocus := by
  -- restrict `h` to the smooth locus of `Y`
  let z : (g.smoothLocus : Scheme) := ⟨y, hy⟩
  have hz : (g.smoothLocus.ι ≫ h) z = h y := by rw [comp_apply, Scheme.Opens.ι_apply]
  have : IsRegularLocalRing (X.presheaf.stalk ((g.smoothLocus.ι ≫ h) z)) := by
    rw [hz]
    infer_instance
  rw [← hz]
  exact f.mem_smoothLocus_of_smooth_of_isRegularLocalRing (g := g.smoothLocus.ι ≫ g)
    (by rw [Category.assoc, w]) z

/-- If `Y` is smooth and `X` locally of finite presentation over `S`, and all local rings of
`X` are regular, every `S`-morphism from `Y` to `X` lands in the relative smooth locus of `X`. -/
theorem range_subset_smoothLocus_of_smooth_of_isRegularLocalRing {X Y S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {g : Y ⟶ S} [Smooth g]
    {h : Y ⟶ X} (w : h ≫ f = g) : Set.range h ⊆ f.smoothLocus := by
  rintro _ ⟨y, rfl⟩
  rw [SetLike.mem_coe]
  exact f.mem_smoothLocus_of_smooth_of_isRegularLocalRing w y

end AlgebraicGeometry.Scheme.Hom
