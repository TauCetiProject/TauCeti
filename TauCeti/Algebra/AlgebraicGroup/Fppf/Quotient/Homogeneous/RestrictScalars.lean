/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Fppf.RestrictScalars
import TauCeti.CategoryTheory.Sites.CosetSheaf.Restriction

/-!
# Restriction of scalars for homogeneous quotient sheaves

The fppf quotient of an affine group by a closed subgroup commutes with extension of scalars,
by the base-change equivalence on points and restriction of coset sheaves.
-/

public section

open CategoryTheory

namespace CommHopfAlgCat

open TauCeti TauCeti.CategoryTheory TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
  (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The fppf homogeneous quotient of the base-changed group by the base-changed closed subgroup is
the original quotient sheaf restricted to algebras over the new base ring. -/
noncomputable def fppfHomogeneousQuotientRestrictScalarsIso :
    (((CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.sheafPushforwardContinuous
      (Type (u + 1)) (TauCeti.CommAlgCat.fppfTopology K) (TauCeti.CommAlgCat.fppfTopology R)).obj
        (fppfHomogeneousQuotient H I)) ≅
      fppfHomogeneousQuotient (baseChange (K := K) H) (baseChangeHopfIdeal (K := K) I) := by
  refine cosetSheaf.restrictIso.{u + 1, u} (CommAlgCat.restrictScalars.{u} (algebraMap R K)).op
    _ _ (i := quotientPointsGroupPresheafHom H I)
    (i' := quotientPointsGroupPresheafHom (baseChange (K := K) H) (baseChangeHopfIdeal I))
    (H.pointsGroupPresheafBaseChangeIso K) fun A g ↦ ?_
  refine (mem_range_quotientPointsGroupPresheafHom_app _ _ A _).trans
    (Iff.trans ?_ (mem_range_quotientPointsGroupPresheafHom_app H I _ g).symm)
  refine (iff_of_eq (congrArg
    (· ∈ quotientPointsSubgroup (baseChange (K := K) H) (baseChangeHopfIdeal I) A.unop.unop)
    (H.pointsGroupPresheafBaseChangeIso_hom_app_apply K A g))).trans ?_
  exact (mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff A.unop.unop I _).trans
    (by
      have hg := (baseChangePointsMulEquiv (K := K) A.unop.unop H).apply_symm_apply g
      exact iff_of_eq (congrArg
        (· ∈ quotientPointsSubgroup H I
          (CommAlgCat.restrictScalarsObj (algebraMap R K) A.unop.unop))
        hg))

/-- Restricting a quotient class from the extended base sends it to the class of the restricted
point. -/
@[simp]
theorem fppfHomogeneousQuotientRestrictScalarsIso_inv_app_projection
    (A : (CommAlgCat.{u} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientRestrictScalarsIso K H I).inv.hom.app A
        ((fppfHomogeneousQuotientProjection (baseChange (K := K) H)
          (baseChangeHopfIdeal I)).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H I).app
        ((CommAlgCat.restrictScalars (algebraMap R K)).op.op.obj A)
        (ULift.up (baseChangePointsMulEquiv (K := K) A.unop.unop H g)) := by
  refine (cosetSheaf.restrictIso_inv_app_π_app.{u + 1, u}
    (CommAlgCat.restrictScalars.{u} (algebraMap R K)).op
    (TauCeti.CommAlgCat.fppfTopology K) (TauCeti.CommAlgCat.fppfTopology R)
    (i := quotientPointsGroupPresheafHom H I)
    (i' := quotientPointsGroupPresheafHom (baseChange (K := K) H) (baseChangeHopfIdeal I))
    (H.pointsGroupPresheafBaseChangeIso K) _ A g).trans ?_
  exact congrArg (fun x ↦ (fppfHomogeneousQuotientProjection H I).app
    ((CommAlgCat.restrictScalars (algebraMap R K)).op.op.obj A) (ULift.up x))
    (H.pointsGroupPresheafBaseChangeIso_inv_app_apply K A g)

end CommHopfAlgCat
