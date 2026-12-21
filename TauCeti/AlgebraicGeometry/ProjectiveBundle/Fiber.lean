/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Fibers of projective bundles of fixed rank

We choose a basis of the rank `r` bundle pulled back to a field-valued point. This choice
parametrizes the fiber by the projective space associated to `k^r`. The construction uses the
affine chart `projectionChartIso` for the whole spectrum and changes scalars from global sections
to the field. The pullback square comes from `projectiveBundle.isPullback`, and the twisting-sheaf
comparison uses `pullbackHomTwistingSheafIso`.

## References

* [The Stacks Project, Example 27.21.2](https://stacks.math.columbia.edu/tag/0FCY).
* [The Stacks Project, Lemma 27.16.10](https://stacks.math.columbia.edu/tag/01O3).

* `isPullback_fiberToTotalSpace` identifies the parametrized fiber with the base change.
* `isClosedImmersion_fiberToTotalSpace` applies when the point map is a closed immersion.
* `pullback_fiberToTotalSpace_twistingSheaf_one` identifies the restricted twisting sheaf.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable (k : Type u) [Field k] {X : Scheme.{u}} {r : ℕ}
  (E : FiniteLocallyFreeSheaf.FixedRank X r)

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin r → k)

private abbrev fiberQC : QuasicoherentSheaf X :=
  ⟨E.obj.obj, inferInstance⟩

private abbrev specRingEquiv : Γ(Spec (.of k), ⊤) ≃+* k :=
  (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

private lemma pullbackSectionsEquiv_pair (p : Spec (.of k) ⟶ X) :
    Nonempty (((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) ≃ₗ[Γ(Spec (.of k), ⊤)]
      (Fin r → Γ(Spec (.of k), ⊤))) := by
  let F := (FiniteLocallyFreeSheaf.FixedRank.pullback p).obj E
  obtain ⟨b⟩ := F.nonempty_basis_sections_top_of_subsingleton
  have hF : F.obj.obj = ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj := by
    dsimp only [F]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj, QuasicoherentSheaf.pullback_obj_obj]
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

private def pullbackSectionsEquiv (p : Spec (.of k) ⟶ X) :
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) ≃ₛₗ[
        (specRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)] (Fin r → k) :=
  (pullbackSectionsEquiv_pair k E p).some.trans
    (LinearEquiv.piCongrRightₛₗ fun _ : Fin r ↦ (specRingEquiv k).toSemilinearEquiv)

variable (p : Spec (.of k) ⟶ X)

private abbrev fiberGrading :=
  SymmetricAlgebra.homogeneousSubmodule Γ(Spec (.of k), ⊤)
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj)

private theorem gradedMap_rightInverse :
    Function.RightInverse
      (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p).symm.toLinearMap)
      (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p).toLinearMap) := by
  intro x
  simpa only [LinearEquiv.symm_symm] using
    SymmetricAlgebra.gradedMapₛₗ_symm_gradedMapₛₗ (pullbackSectionsEquiv k E p).symm x

/-- Change from the field to the global sections of its spectrum in projective coordinates. -/
private def fiberChartIso : Proj 𝒜 ≅ Proj (fiberGrading k E p) :=
  Proj.mapIso (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p).toLinearMap)
    (SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsEquiv k E p).symm.toLinearMap)
    (gradedMap_rightInverse k E p)
    (SymmetricAlgebra.gradedMapₛₗ_symm_gradedMapₛₗ (pullbackSectionsEquiv k E p))

/-- The chosen coordinates on the fiber of a projective bundle at a field-valued point. -/
def fiberIso : Proj 𝒜 ≅ projectiveBundle (Spec (.of k))
    ((QuasicoherentSheaf.pullback p).obj ⟨E.obj.obj, inferInstance⟩).obj :=
  let F := ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj
  fiberChartIso k E p ≪≫ (projectionChartIso (E := F) (isAffineOpen_top _)).symm ≪≫
    (projectiveBundle _ F).isoOfEq (projection _ F).preimage_top ≪≫
      (projectiveBundle _ F).topIso

/-- The map from the projective space of `k^r` to the total space over `p`. It composes the
coordinates from an arbitrary choice of basis with the canonical base-change map. -/
def fiberToTotalSpace : Proj 𝒜 ⟶ projectiveBundle X E.obj.obj :=
  (fiberIso k E p).hom ≫ pullbackHom p ⟨E.obj.obj, inferInstance⟩

/-- The fibre map is the chosen parametrization followed by the base-change map. -/
theorem fiberToTotalSpace_def :
    fiberToTotalSpace k E p = (fiberIso k E p).hom ≫ pullbackHom p ⟨E.obj.obj, inferInstance⟩ :=
  (rfl)

private theorem fiberChartIso_hom_projToSpec :
    (fiberChartIso k E p).hom ≫ Proj.toSpecCoeff (fiberGrading k E p) =
      Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom (specRingEquiv k).toRingHom) := by
  let e := pullbackSectionsEquiv k E p
  have hcomp : (SymmetricAlgebra.gradedMapₛₗ e.toLinearMap).gradedZeroRingHom.comp
      (algebraMap Γ(Spec (.of k), ⊤) (fiberGrading k E p 0)) =
      (algebraMap k (𝒜 0)).comp (specRingEquiv k).toRingHom := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply]
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      SetLike.GradeZero.coe_algebraMap]
    rw [SymmetricAlgebra.gradedMapₛₗ_apply]
    exact SymmetricAlgebra.mapₛₗ_algebraMap e.toLinearMap x
  rw [fiberChartIso, Proj.mapIso_hom, Proj.toSpecCoeff_def]
  calc
    _ = Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (SymmetricAlgebra.gradedMapₛₗ e.toLinearMap).gradedZeroRingHom)
          ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec (.of k), ⊤) (fiberGrading k E p 0))) :=
      Proj.map_toSpecZero_assoc _ _ _
    _ = _ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, CommRingCat.ofHom_comp,
        Spec.map_comp, Proj.toSpecCoeff_def, Category.assoc]

/-- The chosen parametrization of the fiber respects the projection to the field. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_projection :
    (fiberIso k E p).hom ≫ projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ⟨E.obj.obj, inferInstance⟩).obj =
      Proj 𝒜 ↘ Spec (.of k) := by
  let F := ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj
  let π := projection (Spec (.of k)) F
  let a := isAffineOpen_top (Spec (.of k))
  let c := projectionChartIso (E := F) a
  simp only [fiberIso, Iso.trans_hom, Iso.symm_hom, Scheme.topIso_hom,
    Scheme.isoOfEq_hom_ι, Category.assoc, ← morphismRestrict_ι]
  have hc := projectionChartIso_hom_comp_projToSpec (E := F) a
  have he : c.inv ≫ (π ∣_ ⊤) = Proj.toSpecCoeff (fiberGrading k E p) ≫ a.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Proj.toSpecCoeff_homogeneousSubmodule, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc c.inv, he]
  simp only [Category.assoc, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.fromSpec_top]
  rw [← Category.assoc, fiberChartIso_hom_projToSpec]
  have hs : CommRingCat.ofHom (specRingEquiv k).toRingHom = (Scheme.ΓSpecIso (.of k)).hom := by
    exact (congrArg CommRingCat.ofHom
      (Iso.commRingCatIsoToRingEquiv_toRingHom (Scheme.ΓSpecIso (.of k)))).trans
        (CommRingCat.ofHom_hom _)
  rw [hs, ← Scheme.isoSpec_Spec_hom (.of k)]
  rw [SymmetricAlgebra.over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The parameterized fiber and the projective bundle projection form a cartesian square. -/
theorem isPullback_fiberToTotalSpace :
    IsPullback (fiberToTotalSpace k E p) (Proj 𝒜 ↘ Spec (.of k)) (projection X E.obj.obj) p := by
  have hp : IsPullback (fiberIso k E p).hom (Proj 𝒜 ↘ Spec (.of k))
      (projection (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) (𝟙 (Spec (.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [fiberIso_hom_projection, Category.comp_id]⟩
  rw [fiberToTotalSpace_def]
  simpa only [Category.id_comp] using
    hp.paste_horiz (projectiveBundle.isPullback p (fiberQC E)).flip

/-- The map from the fiber to the total space lies above the given point. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection :
    fiberToTotalSpace k E p ≫ projection X E.obj.obj = (Proj 𝒜 ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace k E p).w

/-- If `p` is a closed immersion, so is the parameterized map from the fiber to the total space. -/
instance isClosedImmersion_fiberToTotalSpace [IsClosedImmersion p] :
    IsClosedImmersion (fiberToTotalSpace k E p) :=
  MorphismProperty.of_isPullback (isPullback_fiberToTotalSpace k E p).flip ‹_›

private abbrev fiberAlg :=
  ((gradedSymmetricAlgebra (Spec (.of k))).obj
    ((QuasicoherentSheaf.pullback p).obj (fiberQC E))).obj

private lemma fiberIso_hom :
    ∃ (φ : (fiberAlg k E p).gradedSectionsGrading ⊤ →+*ᵍ 𝒜)
      (hφ : HomogeneousIdeal.irrelevant 𝒜 ≤
        (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map φ),
      (fiberIso k E p).hom = Proj.map φ hφ ≫
        (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ := by
  simp only [fiberIso, Iso.trans_hom, Iso.symm_hom, fiberChartIso, Proj.mapIso_hom,
    Scheme.topIso_hom, Scheme.isoOfEq_hom_ι]
  let F := (QuasicoherentSheaf.pullback p).obj (fiberQC E)
  let hU := isAffineOpen_top (Spec (.of k))
  have hφ := HomogeneousIdeal.irrelevant_le_map_of_surjective
    (gradedSymmetricAlgebraSectionsGradedHomInv F hU)
    (gradedSymmetricAlgebraSectionsGradedHomInv_surjective F hU)
  rw [projectionChartIso_inv_ι]
  let e := pullbackSectionsEquiv k E p
  have hψ := HomogeneousIdeal.irrelevant_le_map_of_surjective
    (SymmetricAlgebra.gradedMapₛₗ e.toLinearMap)
    (gradedMap_rightInverse k E p).surjective
  refine ⟨_, HomogeneousIdeal.irrelevant_le_map_comp hφ hψ, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top _⟩)
      (Proj.map_comp _ _ hφ hψ).symm)

/-- Pulling back `𝒪(1)` to the parametrized fibre over any `p` gives `𝒪(1)`. -/
@[simp]
theorem pullback_fiberToTotalSpace_twistingSheaf_one :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace k E p)).obj
        (twistingSheaf X E.obj.obj 1)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ := by
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let Fp := (QuasicoherentSheaf.pullback p).obj (fiberQC E)
  rw [← LineBundleClass.pullback_mk, fiberToTotalSpace,
    ← LineBundleClass.pullback_comp]
  have h1 : LineBundleClass.pullback (projectiveBundle.pullbackHom p (fiberQC E))
      (LineBundleClass.mk (projectiveBundle.twistingSheaf X E.obj.obj 1)) =
      LineBundleClass.mk (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      projectiveBundle.pullbackHomTwistingSheafIso p (fiberQC E) 1⟩
  obtain ⟨φ, hφ, hiso⟩ := fiberIso_hom k E p
  let s : (fiberAlg k E p).gradedSectionsGrading ⊤ 1 → _ := fun t ↦ t.val
  have hcov := Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top
    ((fiberAlg k E p).gradedSectionsGrading ⊤) (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra Fp) ⊤ (isAffineOpen_top _))
  have hinv_top : SheafOfModules.isInvertible
      (Proj ((fiberAlg k E p).gradedSectionsGrading ⊤))
      (Proj.twistingSheaf ((fiberAlg k E p).gradedSectionsGrading ⊤) 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top s
      (fun t ↦ t.property)
      hcov 1
  have h2 := CommMon.pullback_relativeProjCover_f_mk_relativeProjTwistingSheaf
    (fiberAlg k E p) U 1
    (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1).property hinv_top
  have h12 : LineBundleClass.pullback (fiberIso k E p).hom
      (LineBundleClass.mk (projectiveBundle.twistingSheaf (Spec (.of k)) Fp.obj 1)) =
      LineBundleClass.pullback (Proj.map φ hφ)
        (LineBundleClass.mk ⟨Proj.twistingSheaf
          ((fiberAlg k E p).gradedSectionsGrading ⊤) 1, hinv_top⟩) :=
    (congrArg (fun φ ↦ LineBundleClass.pullback φ _) hiso).trans <|
      (LineBundleClass.pullback_comp _ _ _).symm.trans <|
        congrArg (LineBundleClass.pullback (Proj.map φ hφ)) h2
  rw [h1, h12, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    Proj.pullbackTwistingSheafIso φ hφ s
      (fun t ↦ t.property)
      hcov 1⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
