/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward.Section
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.UniversalSubgroup.HomExt

import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Affine

/-!
# Closed subgroup schemes of `G` are classified by sections of the Hopf-ideal locus

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, let `k` be
a natural number, let `L` be the closed subscheme of Hopf ideals of the relative Grassmannian
`G(k, π_* 𝒪_G)` (`CategoryTheory.Over.grassmannianHopfIdealLocus`), and let `Z ⊆ G ×_X L` be the
universal family over it (`CategoryTheory.Over.grassmannianHopfIdealLocusFamilyToGrp`). This file
shows that every closed subgroup scheme `V(I)` of `G` which is finite locally free of constant rank
`k` over `X` is the inverse image of `Z` along `G ⟶ G ×_X L` for exactly one section `s : X ⟶ L`
of `L ⟶ X`
(`CategoryTheory.Over.existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq`).
This is the classification of such subgroup schemes by the points of `L` with values in the base
`X` itself; for a general `X`-scheme `T` the injectivity half is
`CategoryTheory.Over.grassmannianHopfIdealLocus_hom_ext`, and the classification follows from the
one here applied to the base change `G ×_X T`
(`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`).

The section is the classifying section of the quotient `π_* 𝒪_G ⟶ (π ∘ ι)_* 𝒪_{V(I)}` given by
restriction of functions along the inclusion `ι : V(I) ⟶ G`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictFunctions`); since `π ∘ ι : V(I) ⟶ X` is finite
locally free of rank `k`, the quotient `(π ∘ ι)_* 𝒪_{V(I)}` is a locally free sheaf of rank `k` on
`X`, so it is classified by a section of `G(k, π_* 𝒪_G)`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection`). It factors through `L` because
over each affine open `U = Spec R` of `X`, the ideal of `V(I) ×_X U` in the affine group scheme
`G ×_X U` over `Spec R` is a Hopf ideal
(`AlgebraicGeometry.Scheme.IdealSheafData.isHopfIdeal_ideal_comap_pullbackFst`), and this ideal is
the image of the kernel of the quotient over `U`
(`AlgebraicGeometry.Scheme.IdealSheafData.restrictScalars_ideal_comap_pullbackFst`). The inverse
image of the universal quotient closed subscheme along the section is `I`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_grassmannianUniversalIdeal_grassmannianSection`), so
the inverse image of `Z` along it is `I`.

## Main results

* `CategoryTheory.Over.existsUnique_grassmannianHopfIdealLocus_section`: the classifying section of
  restriction of functions to a closed subgroup scheme factors uniquely through the Hopf-ideal
  locus.
* `CategoryTheory.Over.existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq`:
  a closed subgroup scheme of `G`, finite locally free of constant rank `k` over `X`, is the inverse
  image of the universal family along exactly one section of the Hopf-ideal locus.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian MonoidalCategory
  Scheme.IdealSheafData TauCeti.AlgebraicGeometry

namespace CategoryTheory.Over

variable {X : Scheme.{u}} {G : Over X} [IsAffineHom G.hom] {k : ℕ} (I : G.left.IdealSheafData)
  [IsFinite (I.subschemeι ≫ G.hom)] [AlgebraicGeometry.Flat (I.subschemeι ≫ G.hom)]
  [LocallyOfFinitePresentation (I.subschemeι ≫ G.hom)]

variable (G) in
/-- The classifying section `X ⟶ G(k, π_* 𝒪_G)` of restriction of functions to a closed subgroup
scheme `V(I)` of `G`, finite locally free of constant rank `k` over `X`, factors uniquely through
the Hopf-ideal locus. -/
theorem existsUnique_grassmannianHopfIdealLocus_section [GrpObj G]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) :
    ∃! s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme,
      s ≫ (G.grassmannianHopfIdealLocus k).subschemeι =
        (I.restrictFunctions G.hom).grassmannianSection (I.rank_subschemeFunctions G.hom hk) := by
  rw [grassmannianHopfIdealLocus_def]
  refine Scheme.Modules.Hom.existsUnique_grassmannianHopfSection _ _ _ _ _ _ fun U ↦ ?_
  have := isHopfIdeal_ideal_comap_pullbackFst I hI U
  exact Module.Grassmannian.hopfIdealLocus_grassmannianCongr_baseChange_eq_bot _ _ _ _
    (I.restrictScalars_ideal_comap_pullbackFst_eq_map_toSubmodule G.hom hk U)

variable (G) in
/-- **Closed subgroup schemes of `G` are classified by sections of the Hopf-ideal locus.** Let `L`
be the closed subscheme of Hopf ideals of `G(k, π_* 𝒪_G)` and `Z ⊆ G ×_X L` the universal family
over it. A closed subgroup scheme `V(I)` of `G` which is finite locally free of constant rank `k`
over `X` is the inverse image of `Z` along `G ⟶ G ×_X L` for exactly one section `s` of
`L ⟶ X`. -/
theorem existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq [GrpObj G]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    (hk : ∀ x, (I.subschemeι ≫ G.hom).finrank x = k) :
    ∃! s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme,
      ∃ hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k = 𝟙 X,
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) = I := by
  -- the inverse image of `Z` along a section is that of the universal quotient closed subscheme
  have hcomp (s : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme)
      (hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k = 𝟙 X) :
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) =
      (G.hom.grassmannianUniversalIdeal k).comap
        (pullback.lift (G.hom ≫ s ≫ (G.grassmannianHopfIdealLocus k).subschemeι) (𝟙 G.left)
          (by simp [hs])) :=
    (comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left _).trans
      (congrArg _ (pullback.hom_ext (by simp) (by simp)))
  obtain ⟨s, hs₀, -⟩ := existsUnique_grassmannianHopfIdealLocus_section G I hI hk
  have hs : s ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase _ k = 𝟙 X := by
    rw [reassoc_of% hs₀, Scheme.Modules.Hom.grassmannianSection_toBase]
  have hsI : (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
      (pullback.lift (𝟙 G.left) (G.hom ≫ s) (by simp [hs])) = I := by
    rw [hcomp s hs]
    convert I.comap_grassmannianUniversalIdeal_grassmannianSection G.hom hk using 3
    rw [hs₀]
  refine ⟨s, ⟨hs, hsI⟩, fun s' ⟨hs', h'⟩ ↦ ?_⟩
  · -- both sections pull the universal family back to `I`, so they agree by injectivity
    have hmap (f : X ⟶ (G.grassmannianHopfIdealLocus k).subscheme)
        (hf : f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = 𝟙 X) :
        pullback.map G.hom (𝟙 X) G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase _ k) (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]) =
          pullback.fst G.hom (𝟙 X) ≫ pullback.lift (𝟙 G.left) (G.hom ≫ f) (by simp [hf]) :=
      pullback.hom_ext (by simp) (by simp [pullback.condition_assoc])
    refine grassmannianHopfIdealLocus_hom_ext (g := 𝟙 X) hs' hs
      ((congrArg (Scheme.IdealSheafData.comap _) (hmap s' hs')).trans
        (Eq.trans ?_ (congrArg (Scheme.IdealSheafData.comap _) (hmap s hs)).symm))
    refine (comap_comp _ _ _).trans (Eq.trans ?_ (comap_comp _ _ _).symm)
    exact congrArg (Scheme.IdealSheafData.comap · _) (h'.trans hsI.symm)

end CategoryTheory.Over
