/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.HProjective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Closed subschemes of projective space over an arbitrary base cut out by global equations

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

* `HomogeneousIdeal.relativeProj I`: the scheme over `S` cut out by `I`.
* `HomogeneousIdeal.relativeProjToProj I`: its projection to `Proj (Γ(S, ⊤)[X] ⧸ I)`.
* `HomogeneousIdeal.relativeProjToProjOfHom`, `HomogeneousIdeal.relativeProjMap` and
  `HomogeneousIdeal.projToRelativeProj`: the projections in the three base change squares.

## Main results

* `HomogeneousIdeal.isPullback_relativeProjToProjOfHom`,
  `HomogeneousIdeal.isPullback_relativeProjMap` and
  `HomogeneousIdeal.isPullback_projToRelativeProj`: the base change squares.
* `HomogeneousIdeal.relativeProjMap_id` and `HomogeneousIdeal.relativeProjMap_comp`: functoriality
  in the base scheme.
* `HomogeneousIdeal.projToRelativeProj_relativeProjToProjOfHom` and
  `HomogeneousIdeal.projToRelativeProj_relativeProjMap`: compatibility of the projections over
  ring-valued points with the other two.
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

/-- **The relative `Proj` over `S` cut out by a homogeneous ideal** `I` of polynomials whose
coefficients are global functions on `S`: the pullback of `Proj (Γ(S, ⊤)[X] ⧸ I)` along the
canonical morphism `S ⟶ Spec Γ(S, ⊤)`. It is projective over `S` for finitely many variables; see
`HomogeneousIdeal.isHProjective_relativeProj`. -/
noncomputable def relativeProj : Scheme.{max u v} :=
  pullback (Proj I.quotientGrading ↘ Spec (.of Γ(S, ⊤))) S.toSpecΓ

/-- The relative `Proj` cut out by `I` is a scheme over `S`. -/
@[no_expose]
noncomputable instance : I.relativeProj.Over S where
  hom := pullback.snd _ _

/-- The projection from the relative `Proj` over `S` cut out by `I` to `Proj (Γ(S, ⊤)[X] ⧸ I)`. -/
noncomputable def relativeProjToProj : I.relativeProj ⟶ Proj I.quotientGrading :=
  pullback.fst _ _

/-- The square defining the relative `Proj` over `S` cut out by `I`. -/
theorem isPullback_relativeProjToProj :
    IsPullback I.relativeProjToProj (I.relativeProj ↘ S)
      (Proj I.quotientGrading ↘ Spec (.of Γ(S, ⊤))) S.toSpecΓ := by
  rw [relativeProjToProj]
  exact .of_hasPullback _ _

/-- For finitely many variables, the scheme over `S` cut out by `I` is H-projective: a closed
subscheme of a projective space over `S`. -/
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
`Proj (R[X] ⧸ I)` from the relative `Proj` over `T` cut out by the equations of `I` with their
coefficients mapped along `φ`. -/
noncomputable def relativeProjToProjOfHom : J.relativeProj ⟶ Proj I.quotientGrading :=
  letI := φ.toAlgebra
  J.relativeProjToProj ≫ I.projCoeffMap J hJ

theorem relativeProjToProjOfHom_def :
    I.relativeProjToProjOfHom φ J hJ =
      letI := φ.toAlgebra
      J.relativeProjToProj ≫ I.projCoeffMap J hJ :=
  (rfl)

/-- For the identity of `Γ(S, ⊤)`, the projection is the one defining the relative `Proj`. -/
@[simp]
theorem relativeProjToProjOfHom_id (I : HomogeneousIdeal (homogeneousSubmodule σ Γ(S, ⊤)))
    (hI : I.toIdeal = I.toIdeal.map (MvPolynomial.map (RingHom.id Γ(S, ⊤)))) :
    I.relativeProjToProjOfHom (RingHom.id _) I hI = I.relativeProjToProj := by
  let := (RingHom.id Γ(S, ⊤)).toAlgebra
  rw [relativeProjToProjOfHom_def, I.projCoeffMap_eq_id (RingHom.algebraMap_toAlgebra _),
    Category.comp_id]

/-- **A family `Proj (R[X] ⧸ I)` over an affine base pulls back to the family of the pulled back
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

/-- For a morphism `g : T ⟶ S`, the projection to the relative `Proj` over `S` cut out by `I` from
the one over `T` cut out by the equations of `I` pulled back along `g`. -/
noncomputable def relativeProjMap : J.relativeProj ⟶ I.relativeProj :=
  letI := g.appTop.hom.toAlgebra
  pullback.map _ _ _ _ (I.projCoeffMap J hJ) g (Spec.map g.appTop)
    (I.isPullback_projCoeffMap J hJ).w.symm (Scheme.toSpecΓ_naturality g).symm

@[reassoc (attr := simp)]
theorem relativeProjMap_relativeProjToProj :
    I.relativeProjMap g J hJ ≫ I.relativeProjToProj =
      I.relativeProjToProjOfHom g.appTop.hom J hJ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeProjMap_over :
    I.relativeProjMap g J hJ ≫ (I.relativeProj ↘ S) = (J.relativeProj ↘ T) ≫ g :=
  pullback.lift_snd _ _ _

/-- **The relative `Proj` over `S` cut out by global equations commutes with every base change**
`g : T ⟶ S`: its pullback is the relative `Proj` over `T` cut out by the pulled back equations. -/
theorem isPullback_relativeProjMap :
    IsPullback (I.relativeProjMap g J hJ) (J.relativeProj ↘ T) (I.relativeProj ↘ S) g :=
  letI := g.appTop.hom.toAlgebra
  (I.isPullback_projCoeffMap J hJ).flip.pullback_map_snd (Scheme.toSpecΓ_naturality g).symm

/-- The projection covering the identity of `S` is the identity. -/
@[simp]
theorem relativeProjMap_id
    (hI : I.toIdeal = I.toIdeal.map (MvPolynomial.map (𝟙 S : S ⟶ S).appTop.hom)) :
    I.relativeProjMap (𝟙 S) I hI = 𝟙 _ := by
  refine I.isPullback_relativeProjToProj.hom_ext ?_ (by simp)
  simp

/-- The projection covering `g : T ⟶ S`, followed by the projection to a family over an affine base
`Spec R`, is the projection covering the composite. -/
@[reassoc (attr := simp)]
theorem relativeProjMap_relativeProjToProjOfHom {R : Type (max u v)} [CommRing R]
    (K : HomogeneousIdeal (homogeneousSubmodule σ R)) (φ : R →+* Γ(S, ⊤))
    (hK : I.toIdeal = K.toIdeal.map (MvPolynomial.map φ)) :
    I.relativeProjMap g J hJ ≫ K.relativeProjToProjOfHom φ I hK =
      K.relativeProjToProjOfHom (g.appTop.hom.comp φ) J
        (Ideal.eq_map_mvPolynomialMap_of_comp_eq hK hJ rfl) := by
  let := φ.toAlgebra
  let := g.appTop.hom.toAlgebra
  let := (g.appTop.hom.comp φ).toAlgebra
  have : IsScalarTower R Γ(S, ⊤) Γ(T, ⊤) := .of_algebraMap_eq' rfl
  rw [relativeProjToProjOfHom_def, relativeProjMap_relativeProjToProj_assoc,
    relativeProjToProjOfHom_def, relativeProjToProjOfHom_def, Category.assoc,
    K.projCoeffMap_comp I hK J hJ]

/-- The projections covering `h : U ⟶ T` and `g : T ⟶ S` compose to the projection covering
`h ≫ g`. -/
@[reassoc]
theorem relativeProjMap_comp {U : Scheme.{max u v}} (h : U ⟶ T)
    (K : HomogeneousIdeal (homogeneousSubmodule σ Γ(U, ⊤)))
    (hJK : K.toIdeal = J.toIdeal.map (MvPolynomial.map h.appTop.hom)) :
    J.relativeProjMap h K hJK ≫ I.relativeProjMap g J hJ = I.relativeProjMap (h ≫ g) K
      (Ideal.eq_map_mvPolynomialMap_of_comp_eq hJ hJK
        (by rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp])) := by
  refine I.isPullback_relativeProjToProj.hom_ext ?_ ?_
  · rw [Category.assoc, relativeProjMap_relativeProjToProj, relativeProjMap_relativeProjToProj]
    exact J.relativeProjMap_relativeProjToProjOfHom h K hJK I g.appTop.hom hJ
  · rw [Category.assoc, relativeProjMap_over, relativeProjMap_over_assoc, relativeProjMap_over]

end Map

section Points

variable (I : HomogeneousIdeal (homogeneousSubmodule σ Γ(S, ⊤))) {A : Type (max u v)} [CommRing A]
  (φ : Γ(S, ⊤) →+* A) (J : HomogeneousIdeal (homogeneousSubmodule σ A))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map φ)) {g : Spec (.of A) ⟶ S}
  (hg : g ≫ S.toSpecΓ = Spec.map (CommRingCat.ofHom φ))

/-- For a point `g : Spec A ⟶ S` with values in a ring `A`, lying over `φ : Γ(S, ⊤) →+* A`, the
projection to the relative `Proj` over `S` cut out by `I` from `Proj (A[X] ⧸ J)`, where `J` is
generated by the equations of `I` with their coefficients mapped along `φ`. -/
noncomputable def projToRelativeProj : Proj J.quotientGrading ⟶ I.relativeProj :=
  letI := φ.toAlgebra
  I.isPullback_relativeProjToProj.lift (I.projCoeffMap J hJ)
    ((Proj J.quotientGrading ↘ Spec (.of A)) ≫ g) (by
      rw [Category.assoc, hg]
      exact (I.isPullback_projCoeffMap J hJ).w)

@[reassoc (attr := simp)]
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

/-- **The relative `Proj` over `S` cut out by `I`, over a ring-valued point** `Spec A ⟶ S`, such as
the inclusion of an affine open of `S`, is the scheme `Proj (A[X] ⧸ J)` of the equations of `I`
with their coefficients mapped to `A`. -/
theorem isPullback_projToRelativeProj :
    IsPullback (I.projToRelativeProj φ J hJ hg) (Proj J.quotientGrading ↘ Spec (.of A))
      (I.relativeProj ↘ S) g := by
  let := φ.toAlgebra
  refine .of_right ?_ (I.projToRelativeProj_over φ J hJ hg) I.isPullback_relativeProjToProj
  rw [projToRelativeProj, IsPullback.lift_fst, hg]
  exact I.isPullback_projCoeffMap J hJ

/-- The projection over a point `Spec A ⟶ S`, followed by the projection to a family over an affine
base `Spec R`, is the projection for the composite homomorphism `R →+* A`. -/
@[reassoc (attr := simp)]
theorem projToRelativeProj_relativeProjToProjOfHom {R : Type (max u v)} [CommRing R]
    (K : HomogeneousIdeal (homogeneousSubmodule σ R)) (ψ : R →+* Γ(S, ⊤))
    (hK : I.toIdeal = K.toIdeal.map (MvPolynomial.map ψ)) :
    I.projToRelativeProj φ J hJ hg ≫ K.relativeProjToProjOfHom ψ I hK =
      letI := (φ.comp ψ).toAlgebra
      K.projCoeffMap J (Ideal.eq_map_mvPolynomialMap_of_comp_eq hK hJ rfl) := by
  let := ψ.toAlgebra
  let := φ.toAlgebra
  let := (φ.comp ψ).toAlgebra
  have : IsScalarTower R Γ(S, ⊤) A := .of_algebraMap_eq' rfl
  rw [relativeProjToProjOfHom_def, projToRelativeProj_relativeProjToProj_assoc,
    K.projCoeffMap_comp I hK J hJ]

/-- The projection over a point `g : Spec A ⟶ S`, followed by the projection covering a morphism
`f : S ⟶ S'`, is the projection over the point `g ≫ f` of `S'`. -/
@[reassoc (attr := simp)]
theorem projToRelativeProj_relativeProjMap {S' : Scheme.{max u v}} (f : S ⟶ S')
    (K : HomogeneousIdeal (homogeneousSubmodule σ Γ(S', ⊤)))
    (hK : I.toIdeal = K.toIdeal.map (MvPolynomial.map f.appTop.hom)) :
    I.projToRelativeProj φ J hJ hg ≫ K.relativeProjMap f I hK =
      K.projToRelativeProj (φ.comp f.appTop.hom) J
        (Ideal.eq_map_mvPolynomialMap_of_comp_eq hK hJ rfl) (g := g ≫ f) (by
          rw [Category.assoc, Scheme.toSpecΓ_naturality, reassoc_of% hg, ← Spec.map_comp,
            CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]) := by
  refine K.isPullback_relativeProjToProj.hom_ext ?_ ?_
  · rw [Category.assoc, relativeProjMap_relativeProjToProj,
      projToRelativeProj_relativeProjToProjOfHom, projToRelativeProj_relativeProjToProj]
  · rw [Category.assoc, relativeProjMap_over, projToRelativeProj_over_assoc,
      projToRelativeProj_over]

end Points

end HomogeneousIdeal
