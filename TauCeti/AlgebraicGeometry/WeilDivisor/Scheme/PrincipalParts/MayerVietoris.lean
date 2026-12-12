/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.FirstCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Boundary

/-!
# Principal parts and two-open cohomology classes

A global family of principal parts represented by local rational functions on two
covering opens determines a Mayer–Vietoris class through their difference, a section
of the Weil-divisor sheaf on the overlap.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry

namespace SchemeWeilDivisor

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsIntegral X] [IsNoetherian X]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- The principal-parts boundary is represented on a two-open cover by the
difference of local rational lifts. -/
lemma principalPartsBoundary_eq_mayerVietorisBoundaryLinear
    (hclosed : ∀ x : CodimensionOnePoint X, IsClosed ({(x : X)} : Set X))
    (D : SchemeWeilDivisor X) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (p : Γ(principalParts D, ⊤)) (s : Γ(sheaf D, U ⊓ V))
    (qU : Γ(Scheme.rationalFunctions X, U)) (qV : Γ(Scheme.rationalFunctions X, V))
    (hU : (toPrincipalParts D).app U qU = (principalParts D).presheaf.map U.leTop.op p)
    (hV : (toPrincipalParts D).app V qV = (principalParts D).presheaf.map V.leTop.op p)
    (hs : (sheafι D).app (U ⊓ V) s =
      mayerVietorisSectionsDifference (Scheme.rationalFunctions X) U V (qU, qV)) :
    principalPartsBoundary R hclosed D p =
      mayerVietorisBoundaryLinear (sheaf D) U V hUV s := by
  rw [principalPartsBoundary_apply]
  have hp : (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X (principalParts D)).symm p =
      (Scheme.Modules.cohomologyZeroEquiv (principalParts D)).symm p := by
    apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv R X (principalParts D)).injective
    rw [LinearEquiv.apply_symm_apply, Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply,
      AddEquiv.apply_symm_apply]
  rw [hp]
  exact (mayerVietorisBoundaryLinear_eq_cohomologyδ
    (principalPartsShortComplex_shortExact hclosed D) U V hUV s p qU qV hU hV hs).symm

end SchemeWeilDivisor

end TauCeti.AlgebraicGeometry
