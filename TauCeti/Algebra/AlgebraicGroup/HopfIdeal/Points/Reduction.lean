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

/-- A Hopf ideal consisting of nilpotents imposes no conditions on reduced-algebra points. -/
theorem quotientPointsHom_bijective_of_le_nilradical (I : HopfIdeal R H)
    (hI : I.toIdeal ≤ nilradical H) (A : CommAlgCat.{w} R) [IsReduced A] :
    Function.Bijective (quotientPointsHom H I A) := by
  refine ⟨quotientPointsHom_injective H I A, fun g ↦ ?_⟩
  exact (mem_range_quotientPointsHom_iff H I A g).mpr fun x hx ↦
    ((mem_nilradical.mp (hI (HopfIdeal.mem_toIdeal.mpr hx))).map g.ofConv).eq_zero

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

/-- The unique lift to the reduction is natural in the reduced value algebra. -/
theorem reductionPointsMulEquiv_symm_mapValue {B : Type*} [CommRing B] [Algebra R B]
    [IsReduced B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R A)) :
    (reductionPointsMulEquiv H B).symm (AlgHom.mapValue φ p) =
      AlgHom.mapValue φ ((reductionPointsMulEquiv H A).symm p) := by
  apply (reductionPointsMulEquiv H B).injective
  rw [MulEquiv.apply_symm_apply, reductionPointsMulEquiv_apply, ← mapValue_quotientPointsHom,
    ← reductionPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

end CommHopfAlgCat
