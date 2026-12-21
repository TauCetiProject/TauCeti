/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

/-!
# Fibers of projective bundles of fixed rank

A basis of the pullback of a rank `r` bundle to a field-valued point gives a parametrization
of the fiber by the projective space associated to `k^r`. The construction uses the affine
chart for the whole spectrum and changes scalars from global sections to the field.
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
  let x : Spec (.of k) := default
  obtain ⟨U, _, hxU, _, ⟨b⟩⟩ :=
    F.exists_isAffineOpen_basis_sections (W := ⊤) (x := x) trivial
  have hU : U = ⊤ := top_unique fun y _ ↦ Subsingleton.elim x y ▸ hxU
  subst U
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

private def fiberGradedHom : fiberGrading k E p →+*ᵍ 𝒜 where
  toRingHom := SymmetricAlgebra.mapₛₗ (pullbackSectionsEquiv k E p).toLinearMap
  map_mem hx := SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hx

private def fiberGradedHomInv : 𝒜 →+*ᵍ fiberGrading k E p where
  toRingHom := SymmetricAlgebra.mapₛₗ (pullbackSectionsEquiv k E p).symm.toLinearMap
  map_mem hx := SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ hx

private lemma fiberGradedHom_comp_inv (x) :
    fiberGradedHom k E p (fiberGradedHomInv k E p x) = x := by
  let f := (pullbackSectionsEquiv k E p).toLinearMap
  let f' := (pullbackSectionsEquiv k E p).symm.toLinearMap
  have hcomp : (SymmetricAlgebra.mapₛₗ f).comp (SymmetricAlgebra.mapₛₗ f') = RingHom.id _ :=
    (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f' f LinearMap.id
      (fun r ↦ (specRingEquiv k).apply_symm_apply r)
      ((pullbackSectionsEquiv k E p).apply_symm_apply)).trans
      (SymmetricAlgebra.mapₛₗ_eq_id (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact DFunLike.congr_fun hcomp x

private lemma fiberGradedHomInv_comp (x) :
    fiberGradedHomInv k E p (fiberGradedHom k E p x) = x := by
  let f := (pullbackSectionsEquiv k E p).toLinearMap
  let f' := (pullbackSectionsEquiv k E p).symm.toLinearMap
  have hcomp : (SymmetricAlgebra.mapₛₗ f').comp (SymmetricAlgebra.mapₛₗ f) = RingHom.id _ :=
    (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f f' LinearMap.id
      (fun r ↦ (specRingEquiv k).symm_apply_apply r)
      ((pullbackSectionsEquiv k E p).symm_apply_apply)).trans
      (SymmetricAlgebra.mapₛₗ_eq_id (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact DFunLike.congr_fun hcomp x

/-- Change from the field to the global sections of its spectrum in projective coordinates. -/
private def fiberChartIso : Proj 𝒜 ≅ Proj (fiberGrading k E p) :=
  Proj.mapIso (fiberGradedHom k E p) (fiberGradedHomInv k E p)
    (fiberGradedHom_comp_inv k E p) (fiberGradedHomInv_comp k E p)

/-- The chosen coordinates on the fiber of a projective bundle at a field-valued point. -/
def fiberIso : Proj 𝒜 ≅ projectiveBundle (Spec (.of k))
    ((QuasicoherentSheaf.pullback p).obj ⟨E.obj.obj, inferInstance⟩).obj :=
  let F := ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj
  fiberChartIso k E p ≪≫ (projectionChartIso (E := F) (isAffineOpen_top _)).symm ≪≫
    (projectiveBundle _ F).isoOfEq (projection _ F).preimage_top ≪≫
      (projectiveBundle _ F).topIso

/-- Inclusion of the fiber into the total space, in the chosen coordinates. -/
def fiberInclusion : Proj 𝒜 ⟶ projectiveBundle X E.obj.obj :=
  (fiberIso k E p).hom ≫ pullbackHom p ⟨E.obj.obj, inferInstance⟩

private theorem fiberChartIso_hom_projToSpec :
    (fiberChartIso k E p).hom ≫ Proj.toSpecCoeff (fiberGrading k E p) =
      Proj.toSpecCoeff 𝒜 ≫ Spec.map (CommRingCat.ofHom (specRingEquiv k).toRingHom) := by
  have hcomp : (fiberGradedHom k E p).gradedZeroRingHom.comp
      (algebraMap Γ(Spec (.of k), ⊤) (fiberGrading k E p 0)) =
      (algebraMap k (𝒜 0)).comp (specRingEquiv k).toRingHom := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply]
    rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      SetLike.GradeZero.coe_algebraMap]
    exact SymmetricAlgebra.mapₛₗ_algebraMap _ _
  rw [fiberChartIso, Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, CommRingCat.ofHom_comp,
    Spec.map_comp, Proj.toSpecCoeff_def, Category.assoc]

/-- The chosen parametrization of the fiber respects the projection to the field. -/
theorem fiberIso_hom_projection :
    (fiberIso k E p).hom ≫ projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ⟨E.obj.obj, inferInstance⟩).obj =
      Proj 𝒜 ↘ Spec (.of k) := by
  let F := ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj
  let π := projection (Spec (.of k)) F
  let i := (projectiveBundle _ F).isoOfEq π.preimage_top ≪≫ (projectiveBundle _ F).topIso
  have hi : i.hom = (π ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)).ι := by simp [i, π]
  let a := isAffineOpen_top (Spec (.of k))
  let c := projectionChartIso (E := F) a
  change ((fiberChartIso k E p).hom ≫ c.inv ≫ i.hom) ≫ π = _
  rw [Category.assoc, Category.assoc, hi, ← morphismRestrict_ι]
  have hc := projectionChartIso_hom_comp_projToSpec (E := F) a
  have he : c.inv ≫ (π ∣_ ⊤) = Proj.toSpecCoeff (fiberGrading k E p) ≫ a.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Proj.toSpecCoeff_homogeneousSubmodule, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc c.inv, he, ← Category.assoc, ← Category.assoc _ _ a.isoSpec.inv,
    fiberChartIso_hom_projToSpec, Category.assoc, Category.assoc,
    IsAffineOpen.isoSpec_inv_ι,
    IsAffineOpen.fromSpec_top, SymmetricAlgebra.over_eq_projToSpec,
    ← Proj.toSpecCoeff_homogeneousSubmodule]
  rw [show Spec.map (CommRingCat.ofHom (specRingEquiv k).toRingHom) =
      (Spec (.of k)).isoSpec.hom from (Scheme.isoSpec_Spec_hom (.of k)).symm,
    Iso.hom_inv_id, Category.comp_id]

/-- The parameterized fiber and the projective bundle projection form a cartesian square. -/
theorem isPullback_fiberInclusion :
    IsPullback (fiberInclusion k E p) (Proj 𝒜 ↘ Spec (.of k)) (projection X E.obj.obj) p := by
  have hp : IsPullback (fiberIso k E p).hom (Proj 𝒜 ↘ Spec (.of k))
      (projection (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj (fiberQC E)).obj) (𝟙 (Spec (.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [fiberIso_hom_projection, Category.comp_id]⟩
  rw [fiberInclusion]
  simpa only [Category.id_comp] using
    hp.paste_horiz (projectiveBundle.isPullback p (fiberQC E)).flip

/-- The fiber inclusion lies above the given point. -/
@[reassoc (attr := simp)]
theorem fiberInclusion_projection :
    fiberInclusion k E p ≫ projection X E.obj.obj = (Proj 𝒜 ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberInclusion k E p).w

/-- A closed point gives a closed immersion of the parameterized fiber. -/
theorem isClosedImmersion_fiberInclusion [IsClosedImmersion p] :
    IsClosedImmersion (fiberInclusion k E p) :=
  MorphismProperty.of_isPullback (isPullback_fiberInclusion k E p).flip ‹_›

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
  obtain ⟨hφ, he⟩ := projectionChartIso_inv_ι
    ((QuasicoherentSheaf.pullback p).obj (fiberQC E)) (isAffineOpen_top _)
  rw [he]
  have hψ := HomogeneousIdeal.irrelevant_le_map_of_surjective (fiberGradedHom k E p)
    (show Function.RightInverse (fiberGradedHomInv k E p) (fiberGradedHom k E p) from
      fiberGradedHom_comp_inv k E p).surjective
  refine ⟨_, HomogeneousIdeal.irrelevant_le_map_comp hφ hψ, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top _⟩)
      (Proj.map_comp _ _ hφ hψ).symm)

/-- Pulling back `𝒪(1)` to the parametrized fibre over any `p` gives `𝒪(1)`. -/
theorem pullback_fiberInclusion_twistingSheaf_one
    (hinv : SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 1)) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberInclusion k E p)).obj
        (twistingSheaf X E.obj.obj 1)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, hinv⟩ := by
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let Fp := (QuasicoherentSheaf.pullback p).obj (fiberQC E)
  rw [← LineBundleClass.pullback_mk, fiberInclusion,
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
