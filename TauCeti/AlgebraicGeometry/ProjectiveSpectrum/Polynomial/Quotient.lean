/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Smooth.Hypersurface
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# The projective scheme of a homogeneous ideal of a polynomial ring

Let `I` be a homogeneous ideal of `R[X₀, …, Xₙ]`, graded by total degree, and let
`A = R[X₀, …, Xₙ] ⧸ I` with the induced grading (`HomogeneousIdeal.quotientGrading`). This file
makes the closed subscheme `Proj A` of projective `n`-space a scheme over `Spec R`, through the
coefficient morphism `AlgebraicGeometry.Proj.toSpecCoeff`, and shows that it is proper over `R`
and covered by the standard affine charts `D₊(Xⱼ)`. The charts themselves are computed in
`HomogeneousIdeal.awayEquivDehomogenize`.

The graded quotient map gives the closed embedding into projective space. Independently, the
coordinate classes generate the quotient in degree one, exhibiting projectivity over `R`.
For base change, `Algebra.TensorProduct.tensorQuotientEquiv` and
`MvPolynomial.algebraTensorAlgEquiv` identify the specialized coordinate algebra with the
scalar extension of the original one. For a principal ideal, the standard-smooth criterion
applies to the dehomogenized equation on each chart.

## Main results

* `HomogeneousIdeal.projQuotientι`: the closed embedding given by the quotient map.
* `HomogeneousIdeal.isPullback_projQuotientBaseChange`: extending coefficients commutes with
  the projective spectrum of the quotient.
* `HomogeneousIdeal.smoothOfRelativeDimension_proj_of_span_dehomogenize`: a Jacobian criterion
  for smooth projective hypersurfaces over a ring.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.9 and
  Proposition II.2.5.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace HomogeneousIdeal

section Coefficients

variable {R : Type u} [CommRing R] {n : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R))

/-- The `Proj` of the quotient of `R[X₀, …, Xₙ]` by a homogeneous ideal is a scheme over `Spec R`
through the coefficient morphism `Proj.toSpecCoeff`. -/
noncomputable instance : (Proj I.quotientGrading).Over (Spec (.of R)) where
  hom := Proj.toSpecCoeff _

/-- The structure morphism of `Proj (R[X₀, …, Xₙ] ⧸ I)` as a scheme over `Spec R` is the
coefficient morphism `Proj.toSpecCoeff`. -/
theorem over_proj_quotientGrading :
    Proj I.quotientGrading ↘ Spec (.of R) = Proj.toSpecCoeff _ :=
  (rfl)

/-- **`Proj` of a quotient of a polynomial ring by a homogeneous ideal is proper.** -/
instance : IsProper (Proj I.quotientGrading ↘ Spec (.of R)) :=
  inferInstanceAs (IsProper (Proj.toSpecCoeff _))

/-- **The standard charts `D₊(Xⱼ)` cover `Proj (R[X₀, …, Xₙ] ⧸ I)`.** -/
theorem iSup_basicOpen_eq_top :
    ⨆ j, Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ I.irrelevant_le_span_range_mk_X

end Coefficients

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R))
  (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) S))
  (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap R S)))

/-- The map of homogeneous coordinate rings induced by extending coefficients. -/
noncomputable def quotientBaseChangeAlgHom :
    (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) →ₐ[R]
      (MvPolynomial (Fin (n + 1)) S ⧸ J.toIdeal) :=
  Ideal.quotientMapₐ J.toIdeal (MvPolynomial.mapAlgHom (Algebra.ofId R S))
    (Ideal.map_le_iff_le_comap.mp (by rw [hJ]; exact le_rfl))

@[simp]
theorem quotientBaseChangeAlgHom_mk (p : MvPolynomial (Fin (n + 1)) R) :
    I.quotientBaseChangeAlgHom J hJ (Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk J.toIdeal (MvPolynomial.map (algebraMap R S) p) := (rfl)

/-- Extending the coefficient ring of a polynomial quotient is scalar extension of the
quotient algebra, with no flatness requirement. -/
theorem isBaseChange_quotientBaseChangeAlgHom :
    IsBaseChange S (I.quotientBaseChangeAlgHom J hJ).toLinearMap := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R S
  have hmap : J.toIdeal = (I.toIdeal.map
      (Algebra.TensorProduct.includeRight (A := S) (R := R)).toRingHom).map (e : _ →+* _) := by
    rw [hJ, Ideal.map_map]
    congr 1
    exact RingHom.ext fun p ↦ by simp [e]
  refine IsBaseChange.of_equiv
    ((Algebra.TensorProduct.tensorQuotientEquiv S (MvPolynomial (Fin (n + 1)) R) S
      I.toIdeal).trans (Ideal.quotientEquivAlg _ J.toIdeal e hmap)).toLinearEquiv ?_
  intro x
  obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I.toIdeal)) x
  simp only [AlgEquiv.toLinearEquiv_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul, AlgHom.toLinearMap_apply,
    quotientBaseChangeAlgHom_mk]
  exact (Ideal.quotientEquivAlg_mk J.toIdeal e hmap _).trans <|
    congrArg (Ideal.Quotient.mk J.toIdeal) (by simp [e])

/-- The graded map of homogeneous coordinate rings induced by extending coefficients. -/
noncomputable def quotientBaseChangeGradedHom : I.quotientGrading →+*ᵍ J.quotientGrading :=
  { __ := (I.quotientBaseChangeAlgHom J hJ).toRingHom
    map_mem {d x} hx := by
      obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        (((mem_homogeneousSubmodule d p).mp hp).map _) }

@[simp]
theorem quotientBaseChangeGradedHom_apply (x : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal) :
    I.quotientBaseChangeGradedHom J hJ x = I.quotientBaseChangeAlgHom J hJ x := (rfl)

/-- The morphism from the projective spectrum of the specialized quotient to the original
projective spectrum, covering the coefficient-ring map. -/
noncomputable def projQuotientBaseChange :
    Proj J.quotientGrading ⟶ Proj I.quotientGrading :=
  Proj.map (I.quotientBaseChangeGradedHom J hJ) <|
    HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
      (I.quotientBaseChangeAlgHom J hJ).commutes (I.isBaseChange_quotientBaseChangeAlgHom J hJ)

/-- Basic opens defined by polynomial classes specialize to the corresponding basic opens. -/
@[simp]
theorem projQuotientBaseChange_preimage_basicOpen (p : MvPolynomial (Fin (n + 1)) R) :
    (I.projQuotientBaseChange J hJ) ⁻¹ᵁ Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk _ p) =
      Proj.basicOpen J.quotientGrading
        (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p)) := by
  rw [projQuotientBaseChange, Proj.map_preimage_basicOpen, quotientBaseChangeGradedHom_apply,
    quotientBaseChangeAlgHom_mk]

/-- Taking the projective spectrum of a homogeneous polynomial quotient commutes with changing
the coefficient ring. -/
theorem isPullback_projQuotientBaseChange :
    IsPullback (I.projQuotientBaseChange J hJ) (Proj J.quotientGrading ↘ Spec (.of S))
      (Proj I.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [I.over_proj_quotientGrading, J.over_proj_quotientGrading]
  exact Proj.isPullback_map_of_isBaseChange I.quotientGrading (I.quotientBaseChangeGradedHom J hJ)
    (I.quotientBaseChangeAlgHom J hJ).commutes (I.isBaseChange_quotientBaseChangeAlgHom J hJ)

end BaseChange

section Embedding

variable {R : Type (max u v)} {σ : Type v} [CommRing R]
  (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The closed embedding of a homogeneous polynomial quotient in polynomial projective space. -/
noncomputable def projQuotientι :
    Proj I.quotientGrading ⟶ Proj (homogeneousSubmodule σ R) :=
  let q : homogeneousSubmodule σ R →+*ᵍ I.quotientGrading :=
    { __ := Ideal.Quotient.mk I.toIdeal
      map_mem := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ }
  Proj.map q (HomogeneousIdeal.irrelevant_le_map_of_surjective q Ideal.Quotient.mk_surjective)

/-- The morphism induced by the polynomial quotient is a closed immersion. -/
instance isClosedImmersion_projQuotientι : IsClosedImmersion I.projQuotientι := by
  unfold projQuotientι
  exact Proj.isClosedImmersion_map _ _ Ideal.Quotient.mk_surjective

/-- The preimage of a basic open is defined by the class of its polynomial. -/
@[simp]
theorem projQuotientι_preimage_basicOpen (x : MvPolynomial σ R) :
    I.projQuotientι ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ R) x =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal x) :=
  Proj.map_preimage_basicOpen _ _ _

/-- The quotient embedding preserves the coefficient projection. -/
@[reassoc]
theorem projQuotientι_toSpecCoeff :
    I.projQuotientι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R) =
      Proj.toSpecCoeff I.quotientGrading := by
  unfold projQuotientι
  exact Proj.map_toSpecCoeff _ _ _ fun r ↦
    Subtype.ext ((Ideal.Quotient.mkₐ R I.toIdeal).commutes r)

end Embedding

section LocalProperties

variable {R : Type u} [CommRing R] {n : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R))

/-- The projective scheme of a homogeneous ideal is projective over the coefficient ring. -/
instance isProjectiveOver_proj_quotientGrading : (Proj I.quotientGrading).IsProjectiveOver R := by
  refine Scheme.isProjectiveOver_proj_of_subset_adjoin R I.quotientGrading
    I.over_proj_quotientGrading (Set.finite_range fun i ↦ Ideal.Quotient.mk I.toIdeal (X i))
    (Set.range_subset_iff.mpr I.mk_X_mem_quotientGrading) fun _ _ ↦ ?_
  rw [Ideal.adjoin_range_quotient_mk_X_eq_top]
  exact Set.subset_univ _

/-- If a principal homogeneous ideal dehomogenizes to an equation whose partial derivatives
generate the unit ideal on its zero locus, the corresponding chart is locally standard smooth. -/
theorem locally_isStandardSmoothOfRelativeDimension_away
    {G : MvPolynomial (Fin (n + 1)) R} (hI : I.toIdeal = Ideal.span {G})
    (i : Fin (n + 1))
    (h : Ideal.span (insert (TauCeti.dehomogenize i G)
      (Set.range fun j ↦ pderiv j (TauCeti.dehomogenize i G))) = ⊤) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n - 1))
      (algebraMap R (HomogeneousLocalization.Away I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (X i)))) := by
  have hmap : I.toIdeal.map (TauCeti.dehomogenize i) = Ideal.span {TauCeti.dehomogenize i G} := by
    rw [hI, Ideal.map_span, Set.image_singleton]
  let e := (I.awayEquivDehomogenize i).trans (Ideal.quotientEquivAlgOfEq R hmap)
  have he : e.symm.toRingEquiv.toRingHom.comp (algebraMap R _) = algebraMap R _ :=
    e.symm.toAlgHom.comp_algebraMap
  rw [← he]
  exact (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left
    _ e.symm.toRingEquiv (by
      simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient _ h)

/-- A homogeneous hypersurface whose affine Jacobian opens cover every standard chart is
smooth of relative dimension `n - 1` in projective `n`-space. -/
theorem smoothOfRelativeDimension_proj_of_span_dehomogenize
    {G : MvPolynomial (Fin (n + 1)) R} (hI : I.toIdeal = Ideal.span {G})
    (h : ∀ i, Ideal.span (insert (TauCeti.dehomogenize i G)
      (Set.range fun j ↦ pderiv j (TauCeti.dehomogenize i G))) = ⊤) :
    SmoothOfRelativeDimension (n - 1) (Proj I.quotientGrading ↘ Spec (.of R)) := by
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan I.quotientGrading
    (fun i ↦ Ideal.Quotient.mk I.toIdeal (X i)) I.mk_X_mem_quotientGrading
    (fun _ ↦ one_pos) I.irrelevant_le_span_range_mk_X).openCover
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension (n - 1)) 𝒰
    fun i ↦ (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension (n - 1))).mp ?_
  -- The open cover's maps are the inclusions of the localizations at the coordinate classes.
  change SmoothOfRelativeDimension (n - 1)
    (Proj.awayι _ _ (I.mk_X_mem_quotientGrading i) one_pos ≫
      (Proj I.quotientGrading ↘ Spec (.of R)))
  rw [I.over_proj_quotientGrading, Proj.awayι_toSpecCoeff,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (n - 1))]
  exact I.locally_isStandardSmoothOfRelativeDimension_away hI i (h i)

end LocalProperties

end HomogeneousIdeal
