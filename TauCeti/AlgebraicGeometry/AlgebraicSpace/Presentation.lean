/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space

/-!
# Presentations of algebraic spaces

Let `F` be an fppf sheaf on schemes and `a : h_U ⟶ F` an étale atlas. Its kernel pair is
represented by a scheme `R = U ×_F U`, and the two projections `s, t : R ⟶ U` form an étale
equivalence relation (`TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_etaleAtlas`). This file
proves that `F` is the quotient `U/R` of this relation (Stacks, Spaces, Lemma 65.9.1 (0262),
Definition 65.9.3 (0263)): every algebraic space has a presentation by an étale equivalence relation
on a scheme.

The quotient is `TauCeti.AlgebraicGeometry.Spaces.quotientSpace s t`, a presheaf of `Type u` like
`F`. The proof is `TauCeti.CategoryTheory.quotientSheaf.isoOfIsKernelPair`: the atlas is
fppf locally surjective (`TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isLocallySurjective`), and its
kernel pair is `h_R`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.spacePresentation hF ha`: for an étale atlas `a : h_U ⟶ F`,
  the isomorphism `U/(U ×_F U) ≅ F`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.π_spacePresentation_hom`: the projection `h_U ⟶ U/R`
  followed by `spacePresentation` is the atlas.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.exists_presentation`: every algebraic space
  is the quotient of a scheme by an étale equivalence relation, through its étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.isAlgebraicSpace_iff_exists_quotientSpace`: the algebraic spaces
  are exactly the quotients of schemes by étale equivalence relations.

For a monomorphism `a`, for instance the identity atlas of a scheme, the presentation is the
diagonal relation `(U, Δ)`: see
`CategoryTheory.Functor.relativelyRepresentable.fst'_self_eq_snd_of_mono` and
`CategoryTheory.Functor.relativelyRepresentable.isIso_snd_self_of_mono`.

## References

* [Stacks Project, Lemma 65.9.1](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Definition 65.9.3](https://stacks.math.columbia.edu/tag/0263)
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- **Every space with an étale atlas is a quotient of a scheme by an étale equivalence relation**
(Stacks, Spaces, Lemma 65.9.1 (0262)). For an fppf sheaf `F` with an étale atlas `a : h_U ⟶ F`,
the quotient of `U` by the étale equivalence relation `U ×_F U ⇉ U` is `F`. -/
noncomputable def spacePresentation (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    quotientSpace (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) ≅ F :=
  have := ha.isLocallySurjective
  TauCeti.CategoryTheory.quotientSheaf.isoOfIsKernelPair hF a
    (ha.relativelyRepresentable.isPullback' a)

/-- The projection `h_U ⟶ U/(U ×_F U)` followed by `spacePresentation hF ha` is the atlas. -/
@[reassoc (attr := simp)]
theorem π_spacePresentation_hom (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    quotientSpace.π (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) ≫
      (spacePresentation hF ha).hom = a :=
  have := ha.isLocallySurjective
  TauCeti.CategoryTheory.quotientSheaf.yonedaπ_isoOfIsKernelPair_hom hF a
    (ha.relativelyRepresentable.isPullback' a)

/-- The atlas followed by the inverse of `spacePresentation hF ha` is the projection
`h_U ⟶ U/(U ×_F U)`. -/
@[reassoc (attr := simp)]
theorem comp_spacePresentation_inv (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) :
    a ≫ (spacePresentation hF ha).inv =
      quotientSpace.π (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) :=
  (Iso.comp_inv_eq _).2 (π_spacePresentation_hom hF ha).symm

/-- **Every algebraic space has a presentation** (Stacks, Spaces, Lemma 65.9.1 (0262) and
Definition 65.9.3 (0263)): an algebraic space `F` is the quotient `U/R` of a scheme by an étale
equivalence relation `s, t : R ⟶ U`, through an étale atlas `a : h_U ⟶ F`: the isomorphism `U/R ≅ F`
composed with the projection `h_U ⟶ U/R` is `a`. -/
theorem IsAlgebraicSpace.exists_presentation (hF : IsAlgebraicSpace F) :
    ∃ (U R : Scheme.{u}) (s t : R ⟶ U) (a : yoneda.obj U ⟶ F),
      EtaleAtlas a ∧ EtaleEquivRel s t ∧
        ∃ e : quotientSpace s t ≅ F, quotientSpace.π s t ≫ e.hom = a := by
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  exact ⟨U, _, _, _, a, ha, EtaleEquivRel.of_etaleAtlas ha, spacePresentation hF.isSheaf ha,
    π_spacePresentation_hom hF.isSheaf ha⟩

/-- **Algebraic spaces are the quotients of schemes by étale equivalence relations** (Stacks,
Spaces, Lemma 65.9.1 (0262) and Theorem 65.10.5 (02WW)). -/
theorem isAlgebraicSpace_iff_exists_quotientSpace :
    IsAlgebraicSpace F ↔
      ∃ (U R : Scheme.{u}) (s t : R ⟶ U), EtaleEquivRel s t ∧ Nonempty (quotientSpace s t ≅ F) := by
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, _, _, h, ⟨e⟩⟩ ↦ (quotientSpace.isAlgebraicSpace h).of_iso e⟩
  obtain ⟨U, R, s, t, _, _, h, e, _⟩ := hF.exists_presentation
  exact ⟨U, R, s, t, h, ⟨e⟩⟩

end TauCeti.AlgebraicGeometry.Spaces
