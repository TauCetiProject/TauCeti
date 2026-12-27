/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.BaseChange

/-!
# Restriction of scalars on the affine fppf site

Composition with `Spec K ⟶ Spec R` sends affine schemes over `Spec K` to affine schemes over
`Spec R`. This functor is continuous and cocontinuous for the affine fppf topologies. The sheaf of
points of the base change of a scheme is the restriction of its sheaf of points.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.CommAlgCat

universe u

variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]

/-- Fppf covers of a `K`-algebra regarded as an `R`-algebra lift to fppf covers over `K`. -/
instance isCocontinuous_restrictScalars_op_fppf :
    (_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.IsCocontinuous
      (fppfTopology K) (fppfTopology R) where
  cover_lift {A S} hS := by
    let F := (_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op
    let E := algSpec (CommRingCat.of R)
    let := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
    let := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
    let := isCocontinuous_comp (algSpec (CommRingCat.of K))
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (fppfTopology K) (Scheme.fppfTopology.over (Spec (CommRingCat.of K)))
      (L := Scheme.fppfTopology.over (Spec (CommRingCat.of R)))
    let : (F ⋙ E).IsCocontinuous (fppfTopology K) (Scheme.fppfTopology.over _) :=
      Functor.IsCocontinuous.of_iso (algSpecCompOverMapIso R K)
    have h := (F ⋙ E).cover_lift (fppfTopology K) (Scheme.fppfTopology.over _)
      ((E.functorPushforward_mem_iff (J := fppfTopology R)
        (K := Scheme.fppfTopology.over (Spec (CommRingCat.of R)))).mpr hS)
    rwa [Sieve.functorPullback_comp, Sieve.functorPullback_functorPushforward_eq E] at h

/-- Restriction of scalars preserves fppf sheaves on the affine site. -/
instance isContinuous_restrictScalars_op_fppf :
    (_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.IsContinuous
      (fppfTopology K) (fppfTopology R) where
  op_comp_isSheaf_of_types G := by
    let F := (_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op
    let E := algSpec (CommRingCat.of R)
    let := Functor.isContinuous_comp' (algSpecCompOverMapIso R K)
      (fppfTopology K) (Scheme.fppfTopology.over (Spec (CommRingCat.of K)))
      (Scheme.fppfTopology.over (Spec (CommRingCat.of R)))
    let e := fppfSheafEquiv R (Type (u + 1))
    refine Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft F.op
      ((sheafToPresheaf _ _).mapIso (e.unitIso.app G).symm)) ?_
    -- The forgetful functor takes the underlying presheaf of the inverse image sheaf.
    change Presieve.IsSheaf _ (F.op ⋙ (e.inverse.obj (e.functor.obj G)).obj)
    rw [fppfSheafEquiv_inverse_obj_obj]
    exact Presieve.isSheaf_iso _ (Functor.associator F.op E.op (e.functor.obj G).obj)
      ((F ⋙ E).op_comp_isSheaf_of_types _ _ (e.functor.obj G))

/-- The sheaf of points of a base-changed scheme is the original sheaf of points restricted to
`K`-algebras. -/
noncomputable def pointsSheafBaseChangeIso (X : Over (Spec (CommRingCat.of R))) :
    (((_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.sheafPushforwardContinuous
      (Type (u + 1)) (fppfTopology K) (fppfTopology R)).obj (pointsSheaf X)) ≅
      pointsSheaf ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X) := by
  apply (fullyFaithfulSheafToPresheaf _ _).preimageIso
  let F := (_root_.CommAlgCat.restrictScalars.{u} (algebraMap R K)).op.op
  exact Functor.isoWhiskerLeft F (pointsFunctorUliftIso X).symm ≪≫
    (Functor.associator F ((pointsFunctor R).obj X) _).symm ≪≫
    Functor.isoWhiskerRight ((algPointsFunctorIso R K).app X) _ ≪≫ pointsFunctorUliftIso _

end TauCeti.CommAlgCat
