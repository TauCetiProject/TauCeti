/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Fppf.RestrictScalars
import TauCeti.CategoryTheory.Sites.CosetSheaf.Restriction

/-!
# Base change of homogeneous quotients

The fppf quotient of an affine group by a closed subgroup commutes with extension of scalars,
by the base-change equivalence on points and restriction of coset sheaves. In particular, when a
scheme represents the quotient, its base change represents the quotient of the base-changed groups.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace CommHopfAlgCat

open TauCeti TauCeti.CategoryTheory TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
  (H : CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The point presheaf of the base-changed group is naturally the original point presheaf
restricted to algebras over the new base. -/
private noncomputable def pointsGroupPresheafBaseChangeIso :
    (CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.op ⋙ HopfAlgebra.pointsGroupPresheaf H ≅
      HopfAlgebra.pointsGroupPresheaf (baseChange (K := K) H) :=
  (NatIso.ofComponents
    (fun A ↦ (baseChangePointsMulEquiv (K := K) A.unop.unop H).toGrpIso)
    (fun {A B} f ↦ by
      ext g
      exact baseChangePointsMulEquiv_mapValue H f.unop.unop g)).symm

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
    (pointsGroupPresheafBaseChangeIso K H) fun A g ↦ ?_
  refine (mem_range_quotientPointsGroupPresheafHom_app _ _ A _).trans
    (Iff.trans ?_ (mem_range_quotientPointsGroupPresheafHom_app H I _ g).symm)
  -- The component of the point-presheaf comparison is the inverse scalar-extension equivalence.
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
        (ULift.up (baseChangePointsMulEquiv (K := K) A.unop.unop H g)) :=
  cosetSheaf.restrictIso_inv_app_π_app.{u + 1, u}
    (CommAlgCat.restrictScalars.{u} (algebraMap R K)).op _ _
    (i := quotientPointsGroupPresheafHom H I)
    (i' := quotientPointsGroupPresheafHom (baseChange (K := K) H) (baseChangeHopfIdeal I))
    (pointsGroupPresheafBaseChangeIso K H) _ A g

/-- If `X` represents `G/P` on the affine fppf site, then its base change represents `G_K/P_K`. -/
noncomputable def fppfHomogeneousQuotientIsoPointsSheafBaseChange
    {X : Over (Spec (CommRingCat.of R))}
    (e : fppfHomogeneousQuotient H I ≅ TauCeti.CommAlgCat.pointsSheaf X) :
    fppfHomogeneousQuotient (baseChange (K := K) H) (baseChangeHopfIdeal (K := K) I) ≅
      TauCeti.CommAlgCat.pointsSheaf
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X) :=
  (fppfHomogeneousQuotientRestrictScalarsIso K H I).symm ≪≫
    ((CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.sheafPushforwardContinuous
      _ _ _).mapIso e ≪≫ TauCeti.CommAlgCat.pointsSheafBaseChangeIso R K X

end CommHopfAlgCat
