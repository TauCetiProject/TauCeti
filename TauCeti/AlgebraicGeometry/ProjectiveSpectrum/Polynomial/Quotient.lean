/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The projective scheme of a homogeneous ideal of a polynomial ring

Let `I` be a homogeneous ideal of a polynomial ring `R[X]`, `X = (Xⱼ)_{j ∈ σ}`, graded by total
degree, and let `A = R[X] ⧸ I` with the induced grading (`HomogeneousIdeal.quotientGrading`). This
file makes the closed subscheme `Proj A` of projective space a scheme over `Spec R`, through the
coefficient morphism `AlgebraicGeometry.Proj.toSpecCoeff`, and shows that it is covered by the
standard affine charts `D₊(Xⱼ)` and, for finitely many coordinates, projective, hence proper, over
`R`. For the coordinates `X₀, …, Xₙ` the charts themselves are computed in
`HomogeneousIdeal.awayEquivDehomogenize`.

## Main results

* the instance `IsProper (Proj I.quotientGrading ↘ Spec (.of R))`: `Proj A` is proper over `R`.
* the instance `(Proj I.quotientGrading).IsProjectiveOver R`: `Proj A` is projective over `R`.
* `HomogeneousIdeal.iSup_basicOpen_eq_top`: the standard charts `D₊(Xⱼ)` cover `Proj A`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.9 and
  Proposition II.2.5.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace HomogeneousIdeal

variable {σ : Type v} {R : Type (max u v)} [CommRing R]
  (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The `Proj` of the quotient of a polynomial ring `R[X]` by a homogeneous ideal is a scheme over
`Spec R` through the coefficient morphism `Proj.toSpecCoeff`. -/
noncomputable instance : (Proj I.quotientGrading).Over (Spec (.of R)) where
  hom := Proj.toSpecCoeff _

/-- The structure morphism of `Proj (R[X] ⧸ I)` as a scheme over `Spec R` is the
coefficient morphism `Proj.toSpecCoeff`. -/
theorem over_proj_quotientGrading :
    Proj I.quotientGrading ↘ Spec (.of R) = Proj.toSpecCoeff _ :=
  (rfl)

/-- **`Proj` of a quotient of a polynomial ring in finitely many variables by a homogeneous ideal is
proper.** -/
instance [Finite σ] : IsProper (Proj I.quotientGrading ↘ Spec (.of R)) :=
  inferInstanceAs (IsProper (Proj.toSpecCoeff _))

/-- **`Proj` of a quotient of a polynomial ring in finitely many variables by a homogeneous ideal is
projective.** -/
instance isProjectiveOver_proj_quotientGrading [Finite σ] :
    (Proj I.quotientGrading).IsProjectiveOver R :=
  Scheme.isProjectiveOver_proj_of_subset_adjoin R I.quotientGrading I.over_proj_quotientGrading
    (Set.finite_range fun j ↦ Ideal.Quotient.mk I.toIdeal (X j))
    (Set.range_subset_iff.mpr I.mk_X_mem_quotientGrading) fun _ _ ↦ by
      rw [I.toIdeal.adjoin_range_quotient_mk_X_eq_top]
      exact Set.subset_univ _

/-- **The standard charts `D₊(Xⱼ)` cover `Proj (R[X] ⧸ I)`.** -/
theorem iSup_basicOpen_eq_top :
    ⨆ j, Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ I.irrelevant_le_span_range_mk_X

end HomogeneousIdeal
