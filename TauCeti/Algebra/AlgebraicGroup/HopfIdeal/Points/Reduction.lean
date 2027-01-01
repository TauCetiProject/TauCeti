/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction

/-!
# Points of the reduction of an affine group

A closed immersion cut out by nilpotents induces an isomorphism on points with values in
any reduced algebra. In particular this applies to `TauCeti.HopfIdeal.reduction` whenever
the reduction is a subgroup scheme. The resulting equivalence is natural in the value algebra.
-/

public section

open scoped TensorProduct
open TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{v} R)

/-- A Hopf ideal consisting of nilpotents imposes no conditions on reduced-algebra points. This is
`CommHopfAlgCat.quotientPointsHom_bijective_of_le_nilradical` for unbundled algebras. -/
theorem _root_.TauCeti.HopfIdeal.mapDomain_mkBialgHom_bijective_of_le_nilradical {H : Type v}
    [CommRing H] [HopfAlgebra R H] {I : HopfIdeal R H} (hI : I.toIdeal ≤ nilradical H) (A : Type w)
    [CommRing A] [Algebra R A] [IsReduced A] :
    Function.Bijective
      (BialgHom.mapDomain (A := A) (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) := by
  rw [← hom_mkQuotient (.of R H) I, ← coe_quotientPointsHom (.of R H) I (.of R A)]
  exact quotientPointsHom_bijective_of_le_nilradical (.of R H) I hI (.of R A)

variable [IsReduced R] [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]
variable (A : Type w) [CommRing A] [Algebra R A] [IsReduced A]

/-- The inclusion of the reduction induces a group isomorphism over a reduced algebra. -/
noncomputable def reductionPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := quotient H (HopfIdeal.reduction R H)) (CommAlgCat.of R A) ≃*
      HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A) :=
  MulEquiv.ofBijective (quotientPointsHom H (HopfIdeal.reduction R H) (CommAlgCat.of R A)).hom
    (quotientPointsHom_bijective_of_le_nilradical H _ (HopfIdeal.reduction_toIdeal R H).le _)

/-- The equivalence is the quotient-point map. -/
@[simp]
theorem reductionPointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := quotient H (HopfIdeal.reduction R H))
      (CommAlgCat.of R A)) :
    reductionPointsMulEquiv H A p =
      quotientPointsHom H (HopfIdeal.reduction R H) (CommAlgCat.of R A) p := (rfl)

/-- Including the unique lift of a point over a reduced algebra recovers that point. -/
@[simp↓]
theorem quotientPointsHom_reductionPointsMulEquiv_symm_apply
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    quotientPointsHom H (HopfIdeal.reduction R H) (CommAlgCat.of R A)
      ((reductionPointsMulEquiv H A).symm p) = p := by
  rw [← reductionPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- Lifting the image of a point of the reduction recovers the original point. -/
@[simp↓]
theorem reductionPointsMulEquiv_symm_quotientPointsHom
    (p : HopfAlgebra.points (R := R) (H := quotient H (HopfIdeal.reduction R H))
      (CommAlgCat.of R A)) :
    (reductionPointsMulEquiv H A).symm
      (quotientPointsHom H (HopfIdeal.reduction R H) (CommAlgCat.of R A) p) = p := by
  rw [← reductionPointsMulEquiv_apply, MulEquiv.symm_apply_apply]

/-- The unique lift to the reduction is natural in the reduced value algebra. -/
theorem reductionPointsMulEquiv_symm_mapValue {B : Type*} [CommRing B] [Algebra R B]
    [IsReduced B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    (reductionPointsMulEquiv H B).symm (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ ((reductionPointsMulEquiv H A).symm p) := by
  have natural (x) : AlgHom.mapValue φ (reductionPointsMulEquiv H A x) =
      reductionPointsMulEquiv H B (AlgHom.mapValue φ x) := by
    rw [reductionPointsMulEquiv_apply, reductionPointsMulEquiv_apply, mapValue_quotientPointsHom]
  apply (reductionPointsMulEquiv H B).injective
  simpa only [MulEquiv.apply_symm_apply] using natural ((reductionPointsMulEquiv H A).symm p)

end CommHopfAlgCat
