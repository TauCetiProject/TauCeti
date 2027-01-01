/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.KInjective.Product
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.DerivedSections
public import TauCeti.CategoryTheory.Triangulated.Milnor

/-!
# Derived limit triangles on a ringed site

For every tower `K` in the derived category of module sheaves on a ringed site we construct a
distinguished triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧` whose second arrow is the tower difference. Its
first object is the derived limit of the tower. The products exist by K-injective replacement and
need not be exact in the category of module sheaves.

## Main result

We assume that abelian presheaves on the site have a sheafification, that its local equivalences
are the locally bijective maps, and that the category of module sheaves has a derived category.

* `CategoryTheory.Sheaf.exists_distTriang_towerDifference_milnor`: if module sheaves have
  K-injective resolutions, one triangle as above gives the short exact Milnor sequence of derived
  sections for all objects of the site and all degrees. The components of its right map are
  induced by the projections from `L` to the stages.

## References

* The Stacks Project, *Cohomology on Sites*, Lemma 21.23.2, Tag 0D6K.
* `CategoryTheory.Pretriangulated.distinguished_cocone_triangle₁`.
* `CategoryTheory.Functor.milnorShortExactSequence_shortExact` and
  `CategoryTheory.Functor.milnorπ_towerLimCone_π_app`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (SheafOfModules.{v} R)]

attribute [local instance] Limits.hasProduct_comp

/-- **Derived limits on a ringed site.** Suppose that module sheaves have K-injective resolutions.
Every tower `K` in their derived category has a distinguished triangle
`L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧` with second arrow the tower difference such that, for each site object
`U` and each integer `m`, the sequence
`0 ⟶ lim¹ Hᵐ⁻¹(U, Kₙ) ⟶ Hᵐ(U, L) ⟶ lim Hᵐ(U, Kₙ) ⟶ 0` is exact. At every stage `n`, its right
map induces the map `Hᵐ(U, L) ⟶ Hᵐ(U, Kₙ)` given by the projection `L ⟶ Kₙ`. -/
theorem exists_distTriang_towerDifference_milnor
    [TauCeti.HasKInjectiveResolutions (SheafOfModules.{v} R)]
    (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{v} R)) :
    ∃ (L : DerivedCategory (SheafOfModules.{v} R))
      (i : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj (op n))
      (p : (∏ᶜ fun n : ℕ ↦ K.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
      (hT : Triangle.mk i K.towerDifference p ∈ distTriang _),
      ∀ (U : C) (m : ℤ),
        (K.milnorShortExactSequence (derivedSectionsFunctor R U) i p hT m).ShortExact ∧
        ∀ n : ℕ, K.milnorπ (derivedSectionsFunctor R U) i p hT m ≫
          (K ⋙ (derivedSectionsFunctor R U).shift m).towerLimCone.π.app (op n) =
          ((derivedSectionsFunctor R U).shift m).map (i ≫ Pi.π _ n) := by
  obtain ⟨L, i, p, hT⟩ := distinguished_cocone_triangle₁ K.towerDifference
  exact ⟨L, i, p, hT, fun U m ↦
    ⟨K.milnorShortExactSequence_shortExact (derivedSectionsFunctor R U) i p hT m,
      K.milnorπ_towerLimCone_π_app (derivedSectionsFunctor R U) i p hT m⟩⟩

end CategoryTheory.Sheaf
