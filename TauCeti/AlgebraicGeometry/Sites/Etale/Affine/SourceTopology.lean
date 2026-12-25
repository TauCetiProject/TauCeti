/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.Pseudofunctor
import Mathlib.CategoryTheory.Sites.Equivalence
import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.FiniteHypercovers
import TauCeti.CategoryTheory.Sites.Hypercover.Zero
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# The small étale topology on affine sources

The full subcategory of étale objects with affine source carries the induced
small étale topology. The equivalence with the concrete affine étale site
preserves sheaves. Affine base change is continuous, and each covering sieve contains a finite
covering family.

See the affine étale sites in [Stacks Project, Lemma 59.51.2]
(https://stacks.math.columbia.edu/tag/0EYL).
-/

public section

open CategoryTheory Limits Bicategory Opposite

namespace AlgebraicGeometry.Scheme

universe u

/-- The topology induced from the small étale site on affine-source objects. -/
def affineEtaleSourceTopology (X : Scheme.{u}) : GrothendieckTopology X.AffineEtaleSource :=
  X.affineEtaleSource.ι.inducedTopology X.smallEtaleTopology

instance (X : Scheme.{u}) : X.affineEtaleSource.ι.IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    refine X.smallEtaleTopology.superset_covering ?_ ((AffineEtale.Spec X).is_cover_of_isCoverDense
      X.smallEtaleTopology U)
    intro W f hf
    obtain ⟨⟨V, g, h, e⟩⟩ := hf
    let T := X.affineEtaleSourceSpec.obj V
    have hT : X.affineEtaleSource.ι.obj T = (AffineEtale.Spec X).obj V :=
      congrArg (fun F ↦ F.obj V) (affineEtaleSourceSpec_comp_ι X)
    refine ⟨⟨T, g ≫ eqToHom hT.symm, eqToHom hT ≫ h, ?_⟩⟩
    simpa using e

instance (X : Scheme.{u}) :
    X.affineEtaleSource.ι.IsDenseSubsite X.affineEtaleSourceTopology X.smallEtaleTopology := by
  unfold affineEtaleSourceTopology
  infer_instance

/-- The equivalence with the concrete affine étale site identifies its topology with
the topology induced on affine sources. -/
instance (X : Scheme.{u}) :
    X.affineEtaleSourceSpec.IsDenseSubsite (AffineEtale.topology X)
      X.affineEtaleSourceTopology where
  functorPushforward_mem_iff {U R} := by
    rw [← X.affineEtaleSource.ι.functorPushforward_mem_iff X.affineEtaleSourceTopology
      X.smallEtaleTopology, ← Sieve.functorPushforward_comp]
    let Covers (G : X.AffineEtale ⥤ X.Etale) :=
      R.functorPushforward G ∈ X.smallEtaleTopology (G.obj U)
    -- Both the pushed sieve and its ambient object depend on the functor.
    -- Rewriting the functor inside Covers changes these two arguments together.
    change Covers (X.affineEtaleSourceSpec ⋙ X.affineEtaleSource.ι) ↔ _
    rw [affineEtaleSourceSpec_comp_ι]
    exact (AffineEtale.Spec X).functorPushforward_mem_iff _ _

/-- A presheaf on affine sources is a sheaf exactly when its transport to the
concrete affine étale category is a sheaf. -/
theorem isSheaf_affineEtaleSourceTopology_iff {A : Type*} [Category* A] (X : Scheme.{u})
    (P : X.AffineEtaleSourceᵒᵖ ⥤ A) :
    Presheaf.IsSheaf X.affineEtaleSourceTopology P ↔
      Presheaf.IsSheaf (AffineEtale.topology X) (X.affineEtaleSourceSpec.op ⋙ P) := by
  constructor
  · exact X.affineEtaleSourceSpec.op_comp_isSheaf_of_isSheaf _ _ _
  · intro hP
    let e := X.affineEtaleSourceSpec.asEquivalence.symm
    have : e.inverse.IsDenseSubsite (AffineEtale.topology X) X.affineEtaleSourceTopology :=
      inferInstanceAs (X.affineEtaleSourceSpec.IsDenseSubsite _ _)
    have h := e.functor.op_comp_isSheaf_of_isSheaf X.affineEtaleSourceTopology
      (AffineEtale.topology X) _ hP
    let eP : e.functor.op ⋙ X.affineEtaleSourceSpec.op ⋙ P ≅ P :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (NatIso.op e.unitIso) P ≪≫ Functor.leftUnitor P
    exact (Presheaf.isSheaf_of_iso_iff eP).mp h

/-- Affine base change is continuous for the induced topologies on affine sources. -/
instance Hom.isContinuous_affineEtaleSourceBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    f.affineEtaleSourceBaseChange.IsContinuous Y.affineEtaleSourceTopology
      X.affineEtaleSourceTopology where
  op_comp_isSheaf_of_types G := by
    let e := X.affineEtaleSource.ι.sheafInducedTopologyEquivOfIsCoverDense
      X.smallEtaleTopology (Type (u + 1))
    let F := e.functor.obj G
    have := Functor.isContinuous_comp Y.affineEtaleSource.ι f.smallEtaleBaseChange
      Y.affineEtaleSourceTopology Y.smallEtaleTopology X.smallEtaleTopology
    have h := (Y.affineEtaleSource.ι ⋙ f.smallEtaleBaseChange).op_comp_isSheaf
      Y.affineEtaleSourceTopology X.smallEtaleTopology F
    have h' := (Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerRight (NatIso.op f.affineEtaleSourceBaseChangeCompιIso) F.obj)).mp h
    let φ := (sheafToPresheaf X.affineEtaleSourceTopology _).mapIso (e.unitIso.app G)
    exact (isSheaf_iff_isSheaf_of_type _ _).mp <|
      (Presheaf.isSheaf_of_iso_iff
        (Functor.isoWhiskerLeft f.affineEtaleSourceBaseChange.op φ)).mpr h'

/-- A covering sieve on an affine-source étale object contains a finite covering family. -/
theorem exists_finite_preZeroHypercover_le_of_mem_affineEtaleSourceTopology (X : Scheme.{u})
    {U : X.AffineEtaleSource} (R : Sieve U) (hR : R ∈ X.affineEtaleSourceTopology U) :
    ∃ (E : PreZeroHypercover.{u} U), Finite E.I₀ ∧
      E.sieve₀ ∈ X.affineEtaleSourceTopology U ∧ E.sieve₀ ≤ R := by
  let L := X.affineEtaleSourceSpec
  let e := L.asEquivalence
  let V := e.inverse.obj U
  let p : L.obj V ≅ U := e.counitIso.app U
  let R' := (R.pullback p.hom).functorPullback L
  -- The inverse of the reversed equivalence is the original affine-source functor.
  have : e.symm.inverse.IsDenseSubsite (AffineEtale.topology X) X.affineEtaleSourceTopology :=
    inferInstanceAs (X.affineEtaleSourceSpec.IsDenseSubsite _ _)
  -- The functor of the reversed equivalence is the inverse used to transport the sieve.
  have : e.inverse.IsDenseSubsite X.affineEtaleSourceTopology (AffineEtale.topology X) :=
    inferInstanceAs (e.symm.functor.IsDenseSubsite _ _)
  have hR' : R' ∈ AffineEtale.topology X V := by
    have h := (Functor.IsDenseSubsite.coverPreserving X.affineEtaleSourceTopology
      (AffineEtale.topology X) e.inverse).cover_preserve hR
    rwa [Sieve.functorPushforward_inverse R e] at h
  obtain ⟨H, hH, hle⟩ := GrothendieckTopology.OneHypercoverFamily.IsGenerating.le
    (H := (AffineEtale.topology X).finiteOneHypercoverFamily) R' hR'
  let H₀ := H.toPreOneHypercover.toPreZeroHypercover
  let E : PreZeroHypercover.{u} U := (H₀.map L).pushforward p.hom
  have hE : E.sieve₀ = (H₀.sieve₀.functorPushforward L).pullback p.inv := by
    rw [PreZeroHypercover.sieve₀_pushforward_hom, PreZeroHypercover.sieve₀_map]
  refine ⟨E, (((AffineEtale.topology X).finiteOneHypercoverFamily_iff H).mp hH).1, ?_, ?_⟩ <;>
    rw [hE]
  · exact X.affineEtaleSourceTopology.pullback_stable p.inv
      ((L.functorPushforward_mem_iff (AffineEtale.topology X)
        X.affineEtaleSourceTopology).mpr H.mem₀)
  · calc _ ≤ (R.pullback p.hom).pullback p.inv := Sieve.pullback_monotone p.inv
          ((Sieve.functorPushforward_le_iff_le_functorPullback L _ _).mpr hle)
      _ = R := by rw [← Sieve.pullback_comp, Iso.inv_hom_id, Sieve.pullback_id]

end AlgebraicGeometry.Scheme
