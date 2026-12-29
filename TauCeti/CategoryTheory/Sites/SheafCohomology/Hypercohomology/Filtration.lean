/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology

/-!
# The filtration of hypercohomology by brutal truncations

Let `K` be a cochain complex of abelian sheaves on a site. Its hypercohomology `ℍ^n(K)`
(`TauCeti.CategoryTheory.hypercohomology`) is the group of morphisms `ℤ[0] ⟶ K[n]` in the derived
category, through Mathlib's tautological shift sequence on `preadditiveCoyoneda`. So the filtration
by brutal truncations `DerivedCategory.homStupidFiltration` for `Z = ℤ[0]` is a filtration of
`ℍ^n(K)`: `TauCeti.CategoryTheory.mem_homStupidFiltration_iff_hypercohomology` identifies its
`p`-th piece with the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by the inclusion of the
brutal truncation `σ^{≥ p} K`. For the de Rham complex `Ω^•` of a complex manifold, this image is
the Hodge filtration `F^p`, the image of the hypercohomology of `Ω^{≥ p}`.

The general results of `TauCeti.Algebra.Homology.DerivedCategory.StupidFiltration` apply as they
stand: the filtration is decreasing, it is everything for `p ≤ q` when `K` vanishes in degrees
`< q`, and since `ℤ[0]` lies in degree `0` it vanishes for `p > n` with no condition on `K`
(`DerivedCategory.homStupidFiltration_singleFunctor_eq_bot`).

## References

Adapted from `hodgeFiltration` in
[HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean),
which defines the Hodge filtration as this image for the holomorphic de Rham complex on the
complex points of a smooth complex variety.

A map from a sheaf in degree zero to a complex induces a comparison from ordinary sheaf
cohomology to hypercohomology. This comparison is natural and its image lies in every
nonpositive step of the filtration.
-/

public section

open CategoryTheory DerivedCategory

universe v w

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- A class of `ℍ^n(K)` lies in the `p`-th piece of the filtration by brutal truncations of
`Hom(ℤ[0], K[n])` exactly when it is in the image of the map `ℍ^n(σ^{≥ p} K) ⟶ ℍ^n(K)` induced by
the inclusion of the brutal truncation `σ^{≥ p} K`. -/
theorem mem_homStupidFiltration_iff_hypercohomology
    {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ} {p n : ℤ}
    (x : ((hypercohomology (J := J)).shift n).obj (Q.obj K)) :
    x ∈ homStupidFiltration ((singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))) K p n ↔
      ∃ y, ((hypercohomology (J := J)).shift n).map
        (Q.map (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE p))) y = x :=
  -- `hypercohomology` is `preadditiveCoyoneda` with Mathlib's tautological shift sequence: a class
  -- of `ℍ^n(K)` is a morphism `ℤ[0] ⟶ K⟦n⟧`, and the map induced by `g` is `· ≫ g⟦n⟧'`, as in
  -- Mathlib's `preadditiveCoyoneda_homologySequenceδ_apply`
  mem_homStupidFiltration

section Comparison

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The map on cohomology induced by a morphism from a sheaf in degree zero to a complex. -/
noncomputable def sheafCohomologyToHypercohomology
    {F : Sheaf J AddCommGrpCat.{v}} {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ}
    (f : (HomologicalComplex.single _ _ 0).obj F ⟶ K) (n : ℕ) :
    (Sheaf.functorH J n).obj F ⟶
      (((hypercohomology (J := J)).shift (n : ℤ)).obj (Q.obj K)) :=
  (singleFunctorCompHypercohomologyShiftIso n).inv.app F ≫
    ((hypercohomology (J := J)).shift (n : ℤ)).map (Q.map f)

/-- The comparison is natural in a commuting square of degree-zero sheaf maps and complexes. -/
theorem sheafCohomologyToHypercohomology_naturality
    {F G : Sheaf J AddCommGrpCat.{v}} {K L : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ}
    (a : F ⟶ G) (b : K ⟶ L)
    (f : (HomologicalComplex.single _ _ 0).obj F ⟶ K)
    (g : (HomologicalComplex.single _ _ 0).obj G ⟶ L)
    (h : (HomologicalComplex.single _ _ 0).map a ≫ g = f ≫ b) (n : ℕ) :
    (Sheaf.functorH J n).map a ≫ sheafCohomologyToHypercohomology g n =
      sheafCohomologyToHypercohomology f n ≫
        ((hypercohomology (J := J)).shift (n : ℤ)).map (Q.map b) := by
  have ha := (singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.naturality a
  simp only [Functor.comp_map, ← Q_map_single_map] at ha
  unfold sheafCohomologyToHypercohomology
  rw [← Category.assoc, ha, Category.assoc, ← Functor.map_comp, ← Q.map_comp, h]
  simp only [Functor.map_comp, Category.assoc]

/-- Classes induced from a sheaf in degree zero lie in every nonpositive step of the
filtration by brutal truncations. -/
theorem sheafCohomologyToHypercohomology_mem
    {F : Sheaf J AddCommGrpCat.{v}} {K : CochainComplex (Sheaf J AddCommGrpCat.{v}) ℤ}
    (f : (HomologicalComplex.single _ _ 0).obj F ⟶ K) (n : ℕ)
    (p : ℤ) (hp : p ≤ 0) (x : (Sheaf.functorH J n).obj F) :
    (sheafCohomologyToHypercohomology f n).hom x ∈
      homStupidFiltration
        ((singleFunctor _ 0).obj
          ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))
        K p (n : ℤ) := by
  let y := (singleFunctorCompHypercohomologyShiftIso (J := J) n).inv.app F x
  have hy : y ∈ homStupidFiltration
      ((singleFunctor _ 0).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))
      ((HomologicalComplex.single _ _ 0).obj F) p (n : ℤ) := by
    rw [homStupidFiltration_eq_top _ _ _ hp]
    exact AddSubgroup.mem_top _
  exact comp_shift_map_mem_homStupidFiltration f hy

end Comparison

end TauCeti.CategoryTheory
