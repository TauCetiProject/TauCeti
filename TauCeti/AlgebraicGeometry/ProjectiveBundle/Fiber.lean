/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.RelativeProj.Affine
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Fibers of projective bundles at local-ring-valued points

We choose a basis of the pullback of a bundle of rank `r` at the chosen point. This choice
parametrizes the fiber by the projective space associated to `k^r`. The construction uses the
affine comparison `relativeProjIsoProj` for the spectrum and changes scalars from global sections
to the local ring. The pullback square comes from `projectiveBundle.isPullback`, and the
twisting-sheaf comparison uses `pullbackHomTwistingSheafIso`.

## Main results

* `isPullback_fiberToTotalSpace` identifies the parametrized fiber with the base change.
* `isClosedImmersion_fiberToTotalSpace` applies when the point map is a closed immersion.
* `pullback_fiberToTotalSpace_twistingSheaf` identifies all restricted twists.

## References

* [The Stacks Project, Example 27.21.2](https://stacks.math.columbia.edu/tag/0FCY).
* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable (k : Type u) [CommRing k] [IsLocalRing k] {X : Scheme.{u}} {r : ℕ}
  (E : FiniteLocallyFreeSheaf X)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin r → k)

private abbrev fiberQC : QuasicoherentSheaf X :=
  ⟨E.obj, inferInstance⟩

private abbrev specRingEquiv : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

private lemma pullbackSectionsEquiv_pair (p : Spec (.of k) ⟶ X)
    (hr : E.rank (p (IsLocalRing.closedPoint k)) = r) :
    Nonempty (((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) ≃ₗ[Γ(Spec (.of k), ⊤)]
      (Fin r → Γ(Spec (.of k), ⊤))) := by
  let F := FiniteLocallyFreeSheaf.pullbackFixedRank p E (r := r) fun x ↦ by
    exact (((IsLocalRing.specializes_closedPoint (R := k) x).map p.continuous).map
      E.rank.continuous).eq.trans hr
  obtain ⟨b⟩ := F.nonempty_basis_sections_top_of_specializes
    (x := IsLocalRing.closedPoint k) (IsLocalRing.specializes_closedPoint (R := k))
  have hF : F.obj.obj = ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj := by
    dsimp only [F]
    rw [FiniteLocallyFreeSheaf.pullbackFixedRank_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
      QuasicoherentSheaf.pullback_obj_obj]
  rw [← hF]
  exact ⟨b.equivFun⟩

private local instance :
    RingHomInvPair (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)
      ((specRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤)) :=
  RingHomInvPair.of_ringEquiv (specRingEquiv k)

private local instance :
    RingHomInvPair ((specRingEquiv k).symm : k →+* Γ(Spec (.of k), ⊤))
      (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k) :=
  RingHomInvPair.of_ringEquiv_symm (specRingEquiv k)

private def pullbackSectionsEquiv (p : Spec (.of k) ⟶ X)
    (hr : E.rank (p (IsLocalRing.closedPoint k)) = r) :
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) ≃ₛₗ[
        (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)] (Fin r → k) :=
  (pullbackSectionsEquiv_pair k E p hr).some.trans
    (LinearEquiv.piCongrRightₛₗ fun _ : Fin r ↦ (specRingEquiv k).toSemilinearEquiv)

variable (p : Spec (.of k) ⟶ X) (hr : E.rank (p (IsLocalRing.closedPoint k)) = r)

private abbrev fiberGrading :=
  SymmetricAlgebra.homogeneousSubmodule Γ(Spec (.of k), ⊤)
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj)

/-- Change from the local ring to the global sections of its spectrum in projective coordinates. -/
private def fiberChartIso : Proj 𝒜 ≅ Proj (fiberGrading k E p) :=
  Proj.mapIso (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p hr).toLinearMap)
    (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p hr).symm.toLinearMap)
    (SymmetricAlgebra.gradedMapₛₗ_symm_rightInverse (pullbackSectionsEquiv k E p hr))
    (SymmetricAlgebra.gradedMapₛₗ_symm_leftInverse (pullbackSectionsEquiv k E p hr))

private abbrev fiberAlg :=
  ((gradedSymmetricAlgebra (Spec (.of k))).obj
    ((QuasicoherentSheaf.pullback p).obj (fiberQC E))).obj

private def sectionsIso :
    Proj (fiberGrading k E p) ≅ Proj ((fiberAlg k E p).gradedSectionsGrading ⊤) :=
  let F := (QuasicoherentSheaf.pullback p).obj (fiberQC E)
  let a := isAffineOpen_top (Spec (.of k))
  (Proj.mapIso (gradedSymmetricAlgebraSectionsGradedHom F a)
    (gradedSymmetricAlgebraSectionsGradedHomInv F a)
    (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse F a)
    (gradedSymmetricAlgebraSectionsGradedHomInv_leftInverse F a)).symm

omit [IsLocalRing k] in
private lemma sectionsIso_hom_toSpecCoeff :
    (sectionsIso k E p).hom ≫ Proj.toSpecCoeff ((fiberAlg k E p).gradedSectionsGrading ⊤) =
      Proj.toSpecCoeff (fiberGrading k E p) := by
  rw [← Iso.eq_inv_comp, sectionsIso, Iso.symm_inv, Proj.mapIso_hom]
  rw [Proj.map_toSpecCoeff _ _ _ (gradedSymmetricAlgebraSectionsGradedHom_algebraMap
    ((QuasicoherentSheaf.pullback p).obj (fiberQC E)) (isAffineOpen_top _))]

/-- The chosen coordinates on the fiber of a projective bundle at a local-ring-valued point. -/
def fiberIso : Proj 𝒜 ≅ projectiveBundle (Spec (.of k))
    ((QuasicoherentSheaf.pullback p).obj ⟨E.obj, inferInstance⟩).obj :=
  fiberChartIso k E p hr ≪≫ sectionsIso k E p ≪≫ (fiberAlg k E p).relativeProjIsoProj.symm

/-- The map from the projective space of `k^r` to the total space over `p`. It composes the
coordinates from an arbitrary choice of basis with the canonical base-change map. -/
def fiberToTotalSpace : Proj 𝒜 ⟶ projectiveBundle X E.obj :=
  (fiberIso k E p hr).hom ≫ pullbackHom p ⟨E.obj, inferInstance⟩

/-- The fibre map is the chosen parametrization followed by the base-change map. -/
theorem fiberToTotalSpace_def :
    fiberToTotalSpace k E p hr = (fiberIso k E p hr).hom ≫ pullbackHom p ⟨E.obj, inferInstance⟩ :=
  (rfl)

private theorem fiberChartIso_hom_projToSpec :
    (fiberChartIso k E p hr).hom ≫ Proj.toSpecCoeff (fiberGrading k E p) =
      Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom (specRingEquiv k).toRingHom) := by
  let e := pullbackSectionsEquiv k E p hr
  have hcomp := SymmetricAlgebra.gradedMapₛₗ_gradedZeroRingHom_comp_algebraMap e.toLinearMap
  rw [fiberChartIso, Proj.mapIso_hom, Proj.toSpecCoeff_def]
  calc
    _ = Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (SymmetricAlgebra.gradedMapₛₗ e.toLinearMap).gradedZeroRingHom)
          ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec (.of k), ⊤) (fiberGrading k E p 0))) :=
      Proj.map_toSpecZero_assoc _ _ _
    _ = _ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, CommRingCat.ofHom_comp,
        Spec.map_comp, Proj.toSpecCoeff_def, Category.assoc, RingEquiv.toRingHom_eq_coe]

-- Rewriting the inner Iso.trans_hom directly cannot match the bundled projective bundle
-- against its relative Proj presentation. Record the definitional equality at this type.
private lemma fiberIso_hom_eq :
    (fiberIso k E p hr).hom =
      (fiberChartIso k E p hr).hom ≫ (sectionsIso k E p).hom ≫
        (fiberAlg k E p).relativeProjIsoProj.inv := (rfl)

/-- The chosen parametrization of the fiber respects the projection to the local ring. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_projection :
    (fiberIso k E p hr).hom ≫ projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ⟨E.obj, inferInstance⟩).obj =
      Proj 𝒜 ↘ Spec (.of k) := by
  -- Rewriting projection_def fails to match the bundled pullback sheaf at implicit transparency.
  change ((fiberChartIso k E p hr).hom ≫ (sectionsIso k E p).hom ≫
    (fiberAlg k E p).relativeProjIsoProj.inv) ≫ (fiberAlg k E p).relativeProjToBase = _
  rw [
    Category.assoc, Category.assoc, CommMon.relativeProjIsoProj_inv_relativeProjToBase,
    ← Category.assoc (sectionsIso k E p).hom, sectionsIso_hom_toSpecCoeff,
    ← Category.assoc, fiberChartIso_hom_projToSpec]
  have hs : CommRingCat.ofHom (specRingEquiv k).toRingHom = (Scheme.ΓSpecIso (.of k)).hom := by
    exact (congrArg CommRingCat.ofHom
      (Iso.commRingCatIsoToRingEquiv_toRingHom (Scheme.ΓSpecIso (.of k)))).trans
        (CommRingCat.ofHom_hom _)
  rw [hs, ← Scheme.isoSpec_Spec_hom (.of k)]
  rw [SymmetricAlgebra.over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The parameterized fiber and the projective bundle projection form a cartesian square. -/
theorem isPullback_fiberToTotalSpace :
    IsPullback (fiberToTotalSpace k E p hr) (Proj 𝒜 ↘ Spec (.of k)) (projection X E.obj) p := by
  have hp : IsPullback (fiberIso k E p hr).hom (Proj 𝒜 ↘ Spec (.of k))
      (projection (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) (𝟙 (Spec (.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [fiberIso_hom_projection, Category.comp_id]⟩
  rw [fiberToTotalSpace_def]
  simpa only [Category.id_comp] using
    hp.paste_horiz (projectiveBundle.isPullback p (fiberQC E)).flip

/-- The map from the fiber to the total space lies above the given point. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection :
    fiberToTotalSpace k E p hr ≫ projection X E.obj = (Proj 𝒜 ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace k E p hr).w

/-- If `p` is a closed immersion, so is the parameterized map from the fiber to the total space. -/
instance isClosedImmersion_fiberToTotalSpace [IsClosedImmersion p] :
    IsClosedImmersion (fiberToTotalSpace k E p hr) :=
  MorphismProperty.of_isPullback (isPullback_fiberToTotalSpace k E p hr).flip ‹_›

private def fiberCoordMap : (fiberAlg k E p).gradedSectionsGrading ⊤ →+*ᵍ 𝒜 :=
  (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p hr).toLinearMap).comp
    (gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)) (isAffineOpen_top _))

omit [IsLocalRing k] in
private lemma irrelevant_le_map_sectionsInv :
    HomogeneousIdeal.irrelevant (fiberGrading k E p) ≤
      (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map
        (gradedSymmetricAlgebraSectionsGradedHomInv
          ((QuasicoherentSheaf.pullback p).obj (fiberQC E)) (isAffineOpen_top _)) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_surjective _ _)

private lemma irrelevant_le_map_fiberChart :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant (fiberGrading k E p)).map
        (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p hr).toLinearMap) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (SymmetricAlgebra.gradedMapₛₗ_symm_rightInverse (pullbackSectionsEquiv k E p hr)).surjective

private lemma irrelevant_le_map_fiberCoordMap :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map
        (fiberCoordMap k E p hr) :=
  HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map_sectionsInv k E p)
    (irrelevant_le_map_fiberChart k E p hr)

private lemma fiberIso_hom :
    (fiberIso k E p hr).hom =
      Proj.map (fiberCoordMap k E p hr) (irrelevant_le_map_fiberCoordMap k E p hr) ≫
        (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ := by
  rw [fiberIso_hom_eq,
    fiberChartIso, sectionsIso, Iso.symm_hom, Proj.mapIso_inv, Proj.mapIso_hom,
    CommMon.relativeProjIsoProj_inv]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top _⟩)
      (Proj.map_comp _ _ (irrelevant_le_map_sectionsInv k E p)
        (irrelevant_le_map_fiberChart k E p hr)).symm)

/-- Every relative twist restricts to the corresponding twist on the parametrized fibre. -/
def fiberToTotalSpaceTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (fiberToTotalSpace k E p hr)).obj (twistingSheaf X E.obj m).obj ≅
      Proj.twistingSheaf 𝒜 m :=
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let Fp := (QuasicoherentSheaf.pullback p).obj (fiberQC E)
  let s : (fiberAlg k E p).gradedSectionsGrading ⊤ 1 → _ := fun t ↦ t.val
  have hcov := Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top
    ((fiberAlg k E p).gradedSectionsGrading ⊤) (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra Fp) ⊤ (isAffineOpen_top _))
  let φ := fiberCoordMap k E p hr
  have hφ := irrelevant_le_map_fiberCoordMap k E p hr
  (Scheme.Modules.pullbackComp (fiberIso k E p hr).hom (pullbackHom p (fiberQC E))).symm.app _ ≪≫
    (Scheme.Modules.pullback _).mapIso (pullbackHomTwistingSheafIso p (fiberQC E) m) ≪≫
    eqToIso (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
      (twistingSheaf (Spec (.of k)) Fp.obj m).obj) (fiberIso_hom k E p hr)) ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app _ ≪≫
    (Scheme.Modules.pullback (Proj.map φ hφ)).mapIso
      ((fiberAlg k E p).pullbackRelativeProjTwistingSheafIso m U) ≪≫
    Proj.pullbackTwistingSheafIso φ hφ s (fun t ↦ t.property) hcov m

/-- The class of every relative twist restricts to the corresponding twisting class. -/
@[simp] theorem pullback_fiberToTotalSpace_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace k E p hr)).obj
        (twistingSheaf X E.obj m)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ := by
  rw [LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    fiberToTotalSpaceTwistingSheafIso k E p hr m⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
