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

end TauCeti.CategoryTheory
