/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.HProjective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient

/-!
# Projective schemes over an arbitrary base cut out by global equations

Let `S` be a scheme, not necessarily affine, and `I` a homogeneous ideal of the polynomial ring
`Γ(S, ⊤)[X]`, `X = (Xⱼ)_{j ∈ σ}`, whose coefficients are global functions on `S`. This file defines
the closed subscheme `HomogeneousIdeal.relativeProj I` of projective space over `S` cut out by the
equations in `I`, as the pullback of `Proj (Γ(S, ⊤)[X] ⧸ I)` along the canonical morphism
`S ⟶ Spec Γ(S, ⊤)`.

Over a point `Spec A ⟶ S` with values in a ring `A`, for instance an affine open of `S`, it is
`Proj (A[X] ⧸ I·A[X])`, the scheme of the equations with their coefficients restricted to `A`
(`HomogeneousIdeal.isPullback_projToRelativeProj`), and its formation commutes with every
morphism `T ⟶ S` (`HomogeneousIdeal.isPullback_relativeProjMap`). In particular a family
`Proj (R[X] ⧸ I)` over an affine base `Spec R` pulls back along any morphism `g : T ⟶ Spec R`, with
`T` arbitrary, to the family over `T` with the pulled back equations
(`HomogeneousIdeal.isPullback_relativeProjToProjOfHom`).

The relative `Proj` of an arbitrary graded quasi-coherent algebra on `S` is
`CategoryTheory.CommMon.relativeProj`. The construction here covers the algebras `𝒪_S[X] ⧸ I` given
by global equations, directly in terms of polynomials.

## Main definitions

* `HomogeneousIdeal.relativeProj I`: the projective scheme over `S` cut out by `I`.
* `HomogeneousIdeal.relativeProjToProj I`: its projection to `Proj (Γ(S, ⊤)[X] ⧸ I)`.
* `HomogeneousIdeal.relativeProjToProjOfHom`, `HomogeneousIdeal.relativeProjMap` and
  `HomogeneousIdeal.projToRelativeProj`: the projections in the three base change squares.

## Main results

* `HomogeneousIdeal.isPullback_relativeProjToProjOfHom`,
  `HomogeneousIdeal.isPullback_relativeProjMap` and
  `HomogeneousIdeal.isPullback_projToRelativeProj`: the base change squares.
* `HomogeneousIdeal.isHProjective_relativeProj`: for finitely many variables, `relativeProj I` is a
  closed subscheme of a projective space over `S`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.7.
* The Stacks Project, Chapter 27 (Constructions of Schemes), for relative `Proj`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MvPolynomial hiding map

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace HomogeneousIdeal

variable {σ : Type v} {S T : Scheme.{max u v}}

section Defs

variable (I : HomogeneousIdeal (homogeneousSubmodule σ Γ(S, ⊤)))

/-- **The projective scheme over `S` cut out by a homogeneous ideal** `I` of polynomials whose
coefficients are global functions on `S`: the pullback of `Proj (Γ(S, ⊤)[X] ⧸ I)` along the
canonical morphism `S ⟶ Spec Γ(S, ⊤)`. -/
noncomputable def relativeProj : Scheme.{max u v} :=
  pullback (Proj I.quotientGrading ↘ Spec (.of Γ(S, ⊤))) S.toSpecΓ

/-- The projective scheme cut out by `I` is a scheme over `S`. -/
@[no_expose]
noncomputable instance : I.relativeProj.Over S where
  hom := pullback.snd _ _

/-- The projection from the projective scheme over `S` cut out by `I` to `Proj (Γ(S, ⊤)[X] ⧸ I)`. -/
noncomputable def relativeProjToProj : I.relativeProj ⟶ Proj I.quotientGrading :=
  pullback.fst _ _

/-- The square defining the projective scheme over `S` cut out by `I`. -/
theorem isPullback_relativeProjToProj :
    IsPullback I.relativeProjToProj (I.relativeProj ↘ S)
      (Proj I.quotientGrading ↘ Spec (.of Γ(S, ⊤))) S.toSpecΓ := by
  rw [relativeProjToProj]
  exact .of_hasPullback _ _

/-- For finitely many variables, the projective scheme over `S` cut out by `I` is H-projective: a
closed subscheme of a projective space over `S`. -/
instance isHProjective_relativeProj [Finite σ] :
    TauCeti.AlgebraicGeometry.IsHProjective (I.relativeProj ↘ S) :=
  MorphismProperty.of_isPullback I.isPullback_relativeProjToProj <|
    (TauCeti.AlgebraicGeometry.isHProjective_iff_isProjectiveOver _ _).mpr inferInstance

end Defs

section OfHom

variable {R : Type (max u v)} [CommRing R] (I : HomogeneousIdeal (homogeneousSubmodule σ R))
  (φ : R →+* Γ(T, ⊤)) (J : HomogeneousIdeal (homogeneousSubmodule σ Γ(T, ⊤)))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map φ))

/-- For a ring homomorphism `φ : R →+* Γ(T, ⊤)`, that is, a morphism `T ⟶ Spec R`, the projection to
`Proj (R[X] ⧸ I)` from the projective scheme over `T` cut out by the equations of `I` with their
coefficients mapped along `φ`. -/
noncomputable def relativeProjToProjOfHom : J.relativeProj ⟶ Proj I.quotientGrading :=
  letI := φ.toAlgebra
  J.relativeProjToProj ≫ I.projCoeffMap J hJ

theorem relativeProjToProjOfHom_def :
    I.relativeProjToProjOfHom φ J hJ =
      letI := φ.toAlgebra
      J.relativeProjToProj ≫ I.projCoeffMap J hJ :=
  (rfl)

/-- **A projective family over an affine base pulls back to the family of the pulled back
equations**, along any morphism `g : T ⟶ Spec R` from an arbitrary scheme `T`. Here
`φ : R →+* Γ(T, ⊤)` is the homomorphism corresponding to `g`. -/
theorem isPullback_relativeProjToProjOfHom {g : T ⟶ Spec (.of R)}
    (hg : T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = g) :
    IsPullback (I.relativeProjToProjOfHom φ J hJ) (J.relativeProj ↘ T)
      (Proj I.quotientGrading ↘ Spec (.of R)) g := by
  subst hg
  let := φ.toAlgebra
  exact J.isPullback_relativeProjToProj.paste_horiz (I.isPullback_projCoeffMap J hJ)

end OfHom

section Map

variable (I : HomogeneousIdeal (homogeneousSubmodule σ Γ(S, ⊤))) (g : T ⟶ S)
  (J : HomogeneousIdeal (homogeneousSubmodule σ Γ(T, ⊤)))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map g.appTop.hom))

include hJ in
private theorem isPullback_relativeProjToProjOfHom_appTop :
    IsPullback (I.relativeProjToProjOfHom g.appTop.hom J hJ) (J.relativeProj ↘ T)
      (Proj I.quotientGrading ↘ Spec (.of Γ(S, ⊤))) (g ≫ S.toSpecΓ) :=
  I.isPullback_relativeProjToProjOfHom _ J hJ (Scheme.toSpecΓ_naturality g).symm

/-- For a morphism `g : T ⟶ S`, the projection to the projective scheme over `S` cut out by `I` from
the one over `T` cut out by the equations of `I` pulled back along `g`. -/
noncomputable def relativeProjMap : J.relativeProj ⟶ I.relativeProj :=
  I.isPullback_relativeProjToProj.lift (I.relativeProjToProjOfHom g.appTop.hom J hJ)
    ((J.relativeProj ↘ T) ≫ g) (by
      rw [(I.isPullback_relativeProjToProjOfHom_appTop g J hJ).w, Category.assoc])

@[reassoc (attr := simp)]
theorem relativeProjMap_relativeProjToProj :
    I.relativeProjMap g J hJ ≫ I.relativeProjToProj =
      I.relativeProjToProjOfHom g.appTop.hom J hJ :=
  I.isPullback_relativeProjToProj.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeProjMap_over :
    I.relativeProjMap g J hJ ≫ (I.relativeProj ↘ S) = (J.relativeProj ↘ T) ≫ g :=
  I.isPullback_relativeProjToProj.lift_snd _ _ _

/-- **The projective scheme over `S` cut out by global equations commutes with every base change**
`g : T ⟶ S`: its pullback is the projective scheme over `T` cut out by the pulled back
equations. -/
theorem isPullback_relativeProjMap :
    IsPullback (I.relativeProjMap g J hJ) (J.relativeProj ↘ T) (I.relativeProj ↘ S) g :=
  .of_right (by simpa using I.isPullback_relativeProjToProjOfHom_appTop g J hJ)
    (I.relativeProjMap_over g J hJ) I.isPullback_relativeProjToProj

end Map

section Points

variable (I : HomogeneousIdeal (homogeneousSubmodule σ Γ(S, ⊤))) {A : Type (max u v)} [CommRing A]
  (φ : Γ(S, ⊤) →+* A) (J : HomogeneousIdeal (homogeneousSubmodule σ A))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map φ)) {g : Spec (.of A) ⟶ S}
  (hg : g ≫ S.toSpecΓ = Spec.map (CommRingCat.ofHom φ))

/-- For a point `g : Spec A ⟶ S` with values in a ring `A`, lying over `φ : Γ(S, ⊤) →+* A`, the
projection to the projective scheme over `S` cut out by `I` from `Proj (A[X] ⧸ J)`, where `J` is
generated by the equations of `I` with their coefficients mapped along `φ`. -/
noncomputable def projToRelativeProj : Proj J.quotientGrading ⟶ I.relativeProj :=
  letI := φ.toAlgebra
  I.isPullback_relativeProjToProj.lift (I.projCoeffMap J hJ)
    ((Proj J.quotientGrading ↘ Spec (.of A)) ≫ g) (by
      rw [Category.assoc, hg]
      exact (I.isPullback_projCoeffMap J hJ).w)

theorem projToRelativeProj_relativeProjToProj :
    I.projToRelativeProj φ J hJ hg ≫ I.relativeProjToProj =
      letI := φ.toAlgebra
      I.projCoeffMap J hJ :=
  I.isPullback_relativeProjToProj.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem projToRelativeProj_over :
    I.projToRelativeProj φ J hJ hg ≫ (I.relativeProj ↘ S) =
      (Proj J.quotientGrading ↘ Spec (.of A)) ≫ g :=
  I.isPullback_relativeProjToProj.lift_snd _ _ _

/-- **The projective scheme over `S` cut out by `I`, over a ring-valued point** `Spec A ⟶ S`, such
as the inclusion of an affine open of `S`, is the projective scheme `Proj (A[X] ⧸ J)` of the
equations of `I` with their coefficients mapped to `A`. -/
theorem isPullback_projToRelativeProj :
    IsPullback (I.projToRelativeProj φ J hJ hg) (Proj J.quotientGrading ↘ Spec (.of A))
      (I.relativeProj ↘ S) g := by
  let := φ.toAlgebra
  refine .of_right ?_ (I.projToRelativeProj_over φ J hJ hg) I.isPullback_relativeProjToProj
  rw [projToRelativeProj, IsPullback.lift_fst, hg]
  exact I.isPullback_projCoeffMap J hJ

end Points

end HomogeneousIdeal
