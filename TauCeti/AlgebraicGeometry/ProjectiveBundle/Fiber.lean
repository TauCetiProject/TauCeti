/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.Affine
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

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

open FiniteLocallyFreeSheaf
variable (p : Spec (.of k) ⟶ X) (hr : E.rank (p (IsLocalRing.closedPoint k)) = r)

private abbrev fiberGrading :=
  SymmetricAlgebra.homogeneousSubmodule Γ(Spec (.of k), ⊤)
    ((Scheme.Modules.sectionsFunctor (⊤ : (Spec (.of k)).Opens)).obj
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj)

/-- Change from the local ring to the global sections of its spectrum in projective coordinates. -/
private def fiberChartIso : Proj 𝒜 ≅ Proj (fiberGrading k E p) :=
  Proj.mapIso
    (TauCeti.SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsBasisEquiv k E p hr).toLinearMap)
    (TauCeti.SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsBasisEquiv k E p hr).symm.toLinearMap)
    (LinearEquiv.symmetricAlgebraGradedMap_symm_rightInverse (pullbackSectionsBasisEquiv k E p hr))
    (LinearEquiv.symmetricAlgebraGradedMap_symm_leftInverse (pullbackSectionsBasisEquiv k E p hr))

/-- The graded symmetric algebra of the bundle pulled back to the local spectrum. -/
abbrev fiberAlg :=
  ((gradedSymmetricAlgebra (Spec (.of k))).obj
    ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E))).obj

local notation "Ψ" => sectionsProjIso (Functor.obj (QuasicoherentSheaf.pullback p)
  (Functor.obj (toQuasicoherent X) E))
  (isAffineOpen_top (Spec (CommRingCat.of k)))

/-- The chosen coordinates on the fiber of a projective bundle at a local-ring-valued point. -/
def fiberIso : Proj 𝒜 ≅ projectiveBundle (Spec (.of k))
    ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj :=
  fiberChartIso k E p hr ≪≫ Ψ ≪≫ (fiberAlg k E p).relativeProjIsoProj.symm

/-- The map from the projective space of `k^r` to the total space over `p`. It composes the
coordinates from an arbitrary choice of basis with the canonical base-change map. -/
def fiberToTotalSpace : Proj 𝒜 ⟶ projectiveBundle X E.obj :=
  (fiberIso k E p hr).hom ≫ pullbackHom p ((toQuasicoherent X).obj E)

/-- The fibre map is the chosen parametrization followed by the base-change map. -/
theorem fiberToTotalSpace_def :
    fiberToTotalSpace k E p hr = (fiberIso k E p hr).hom ≫ pullbackHom p
      ((toQuasicoherent X).obj E) :=
  (rfl)

private theorem fiberChartIso_hom_projToSpec :
    (fiberChartIso k E p hr).hom ≫ Proj.toSpecCoeff (fiberGrading k E p) =
      Proj.toSpecCoeff 𝒜 ≫
        Spec.map (CommRingCat.ofHom (ΓSpecRingEquiv k : Γ(Spec (.of k), ⊤) →+* k)) := by
  let e := pullbackSectionsBasisEquiv k E p hr
  have hcomp := TauCeti.SymmetricAlgebra.gradedMapₛₗ_gradedZeroRingHom_comp_algebraMap e.toLinearMap
  rw [fiberChartIso, Proj.mapIso_hom, Proj.toSpecCoeff_def]
  calc
    _ = Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom
          (TauCeti.SymmetricAlgebra.gradedMapₛₗ e.toLinearMap).gradedZeroRingHom)
          ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec (.of k), ⊤) (fiberGrading k E p 0))) :=
      Proj.map_toSpecZero_assoc _ _ _
    _ = _ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp, CommRingCat.ofHom_comp,
        Spec.map_comp, Proj.toSpecCoeff_def, Category.assoc]

-- Rewriting the inner Iso.trans_hom directly cannot match the bundled projective bundle
-- against its relative Proj presentation. Record the definitional equality at this type.
private lemma fiberIso_hom_eq :
    (fiberIso k E p hr).hom =
      (fiberChartIso k E p hr).hom ≫ (Ψ).hom ≫
        (fiberAlg k E p).relativeProjIsoProj.inv := (rfl)

/-- The chosen parametrization of the fiber respects the projection to the local ring. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_projection :
    (fiberIso k E p hr).hom ≫ projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj =
      Proj 𝒜 ↘ Spec (.of k) := by
  -- Rewriting projection_def fails to match the bundled pullback sheaf at implicit transparency.
  change ((fiberChartIso k E p hr).hom ≫ (Ψ).hom ≫
    (fiberAlg k E p).relativeProjIsoProj.inv) ≫ (fiberAlg k E p).relativeProjToBase = _
  rw [
    Category.assoc, Category.assoc, CommMon.relativeProjIsoProj_inv_relativeProjToBase,
    ← Category.assoc (Ψ).hom, sectionsProjIso_hom_toSpecCoeff,
    ← Category.assoc, fiberChartIso_hom_projToSpec]
  rw [ofHom_ΓSpecRingEquiv, ← Scheme.isoSpec_Spec_hom (.of k)]
  rw [SymmetricAlgebra.over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The parameterized fiber and the projective bundle projection form a cartesian square. -/
theorem isPullback_fiberToTotalSpace :
    IsPullback (fiberToTotalSpace k E p hr) (Proj 𝒜 ↘ Spec (.of k)) (projection X E.obj) p := by
  have hp : IsPullback (fiberIso k E p hr).hom (Proj 𝒜 ↘ Spec (.of k))
      (projection (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj) (𝟙 (Spec (.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [fiberIso_hom_projection, Category.comp_id]⟩
  rw [fiberToTotalSpace_def]
  have h := hp.paste_horiz (projectiveBundle.isPullback p ((toQuasicoherent X).obj E)).flip
  rw [Category.id_comp] at h
  -- The inclusion into quasicoherent sheaves preserves the underlying module.
  exact h

/-- The map from the fiber to the total space lies above the given point. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection :
    fiberToTotalSpace k E p hr ≫ projection X E.obj = (Proj 𝒜 ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace k E p hr).w

/-- If `p` is a closed immersion, so is the parameterized map from the fiber to the total space. -/
instance isClosedImmersion_fiberToTotalSpace [IsClosedImmersion p] :
    IsClosedImmersion (fiberToTotalSpace k E p hr) :=
  MorphismProperty.of_isPullback (isPullback_fiberToTotalSpace k E p hr).flip ‹_›

/-- The homogeneous coordinate map in the chosen frame of the pullback. -/
def fiberCoordMap : (fiberAlg k E p).gradedSectionsGrading ⊤ →+*ᵍ 𝒜 :=
  (TauCeti.SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsBasisEquiv k E p hr).toLinearMap).comp
    (gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)) (isAffineOpen_top _))

/-- The coordinate map transports the symmetric algebra of the pullback sections. -/
theorem fiberCoordMap_def : fiberCoordMap k E p hr =
    (TauCeti.SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsBasisEquiv k E p hr).toLinearMap).comp
      (gradedSymmetricAlgebraSectionsGradedHomInv
        ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E))
          (isAffineOpen_top _)) := (rfl)

omit [IsLocalRing k] in
private lemma irrelevant_le_map_sectionsInv :
    HomogeneousIdeal.irrelevant (fiberGrading k E p) ≤
      (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map
        (gradedSymmetricAlgebraSectionsGradedHomInv
          ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)) (isAffineOpen_top _)) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsGradedHomInv_surjective _ _)

private lemma irrelevant_le_map_fiberChart :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant (fiberGrading k E p)).map
        (TauCeti.SymmetricAlgebra.gradedMapₛₗ (pullbackSectionsBasisEquiv k E p hr).toLinearMap) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (LinearEquiv.symmetricAlgebraGradedMap_symm_rightInverse
      (pullbackSectionsBasisEquiv k E p hr)).surjective

lemma irrelevant_le_map_fiberCoordMap :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map
        (fiberCoordMap k E p hr) :=
  HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_le_map_sectionsInv k E p)
    (irrelevant_le_map_fiberChart k E p hr)

/-- The fibre parametrization is induced by the coordinate map on the affine chart. -/
theorem fiberIso_hom :
    (fiberIso k E p hr).hom =
      Proj.map (fiberCoordMap k E p hr) (irrelevant_le_map_fiberCoordMap k E p hr) ≫
        (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ := by
  rw [fiberIso_hom_eq,
    fiberChartIso, sectionsProjIso_hom, Proj.mapIso_hom,
    CommMon.relativeProjIsoProj_inv]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top _⟩)
      (Proj.map_comp _ _ (irrelevant_le_map_sectionsInv k E p)
        (irrelevant_le_map_fiberChart k E p hr)).symm)

/-- The graded change of coordinates identifies the twist on the affine chart with the
twist on the coordinate projective space. -/
private def fiberCoordMapTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (Proj.map (fiberCoordMap k E p hr)
      (irrelevant_le_map_fiberCoordMap k E p hr))).obj
        (Proj.twistingSheaf ((fiberAlg k E p).gradedSectionsGrading ⊤) m) ≅
      Proj.twistingSheaf 𝒜 m :=
  let Fp := (QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)
  let s : (fiberAlg k E p).gradedSectionsGrading ⊤ 1 → _ := fun t ↦ t.val
  have hcov := Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top
    ((fiberAlg k E p).gradedSectionsGrading ⊤) (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra Fp) ⊤ (isAffineOpen_top _))
  let φ := fiberCoordMap k E p hr
  have hφ := irrelevant_le_map_fiberCoordMap k E p hr
  Proj.pullbackTwistingSheafIso φ hφ s (fun t ↦ t.property) hcov m

/-- The pullback along the fibre isomorphism factors through the top affine chart. -/
private def fiberIsoPullbackComp (m : ℤ) :
    (Scheme.Modules.pullback (fiberIso k E p hr).hom).obj
      (twistingSheaf (Spec (.of k)) ((QuasicoherentSheaf.pullback p).obj
        ((toQuasicoherent X).obj E)).obj m).obj ≅
    (Scheme.Modules.pullback (Proj.map (fiberCoordMap k E p hr)
      (irrelevant_le_map_fiberCoordMap k E p hr))).obj
        ((Scheme.Modules.pullback ((fiberAlg k E p).relativeProjCover.f
          ⟨⊤, isAffineOpen_top (Spec (.of k))⟩)).obj
            ((fiberAlg k E p).relativeProjTwistingSheaf m)) :=
  let Fp := (QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)
  eqToIso (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
      (twistingSheaf (Spec (.of k)) Fp.obj m).obj) (fiberIso_hom k E p hr)) ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app _

/-- The fibre isomorphism restricts the relative twist along the top affine chart. -/
private def fiberIsoTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (fiberIso k E p hr).hom).obj
      (twistingSheaf (Spec (.of k)) ((QuasicoherentSheaf.pullback p).obj
        ((toQuasicoherent X).obj E)).obj m).obj ≅ Proj.twistingSheaf 𝒜 m :=
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let φ := fiberCoordMap k E p hr
  have hφ := irrelevant_le_map_fiberCoordMap k E p hr
  fiberIsoPullbackComp k E p hr m ≪≫
    (Scheme.Modules.pullback (Proj.map φ hφ)).mapIso
      ((fiberAlg k E p).pullbackRelativeProjTwistingSheafIso m U) ≪≫
    fiberCoordMapTwistingSheafIso k E p hr m

/-- On the chart the restriction map is affine comparison followed by graded pullback. -/
private theorem fiberIsoTwistingSheafIso_hom (m : ℤ) :
  let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  let φ := fiberCoordMap k E p hr
  have hφ := irrelevant_le_map_fiberCoordMap k E p hr
  (fiberIsoTwistingSheafIso k E p hr m).hom =
    (fiberIsoPullbackComp k E p hr m).hom ≫
    (Scheme.Modules.pullback (Proj.map φ hφ)).map
      ((fiberAlg k E p).pullbackRelativeProjTwistingSheafIso m U).hom ≫
    (fiberCoordMapTwistingSheafIso k E p hr m).hom :=
  (rfl)

/-- Every relative twist restricts to the corresponding twist on the parametrized fibre. -/
def fiberToTotalSpaceTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (fiberToTotalSpace k E p hr)).obj (twistingSheaf X E.obj m).obj ≅
      Proj.twistingSheaf 𝒜 m :=
  eqToIso (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
      (twistingSheaf X E.obj m).obj) (fiberToTotalSpace_def k E p hr)) ≪≫
    (Scheme.Modules.pullbackComp (fiberIso k E p hr).hom (pullbackHom p
      ((toQuasicoherent X).obj E))).symm.app _ ≪≫
    (Scheme.Modules.pullback _).mapIso (pullbackHomTwistingSheafIso p
      ((toQuasicoherent X).obj E) m) ≪≫
    fiberIsoTwistingSheafIso k E p hr m

/-- The restriction map is the base-change comparison followed by the fibre chart map. -/
private theorem fiberToTotalSpaceTwistingSheafIso_hom_aux (m : ℤ) :
    (fiberToTotalSpaceTwistingSheafIso k E p hr m).hom =
      eqToHom (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
        (twistingSheaf X E.obj m).obj) (fiberToTotalSpace_def k E p hr)) ≫
      (Scheme.Modules.pullbackComp (fiberIso k E p hr).hom (pullbackHom p
        ((toQuasicoherent X).obj E))).inv.app _ ≫
      (Scheme.Modules.pullback (fiberIso k E p hr).hom).map (pullbackHomTwistingSheafIso p
        ((toQuasicoherent X).obj E) m).hom ≫
      (fiberIsoTwistingSheafIso k E p hr m).hom :=
  (rfl)

/-- The restriction map is the composite of the base-change, affine-chart, and graded
pullback comparisons. -/
theorem fiberToTotalSpaceTwistingSheafIso_hom (m : ℤ) :
    let U : (Spec (.of k)).AffineZariskiSite := ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
    let ψ := Proj.map (fiberCoordMap k E p hr) (irrelevant_le_map_fiberCoordMap k E p hr)
    let chart :
        (Scheme.Modules.pullback (fiberIso k E p hr).hom).obj
          (twistingSheaf (Spec (.of k)) ((QuasicoherentSheaf.pullback p).obj
            ((toQuasicoherent X).obj E)).obj m).obj ≅
        (Scheme.Modules.pullback (Proj.map (fiberCoordMap k E p hr)
          (irrelevant_le_map_fiberCoordMap k E p hr))).obj
            ((Scheme.Modules.pullback ((fiberAlg k E p).relativeProjCover.f
              ⟨⊤, isAffineOpen_top (Spec (.of k))⟩)).obj
                ((fiberAlg k E p).relativeProjTwistingSheaf m)) :=
      let Fp := (QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)
      eqToIso (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
          (twistingSheaf (Spec (.of k)) Fp.obj m).obj) (fiberIso_hom k E p hr)) ≪≫
        (Scheme.Modules.pullbackComp _ _).symm.app _
    (fiberToTotalSpaceTwistingSheafIso k E p hr m).hom =
      eqToHom (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj
        (twistingSheaf X E.obj m).obj) (fiberToTotalSpace_def k E p hr)) ≫
      (Scheme.Modules.pullbackComp (fiberIso k E p hr).hom (pullbackHom p
        ((toQuasicoherent X).obj E))).inv.app _ ≫
      (Scheme.Modules.pullback (fiberIso k E p hr).hom).map (pullbackHomTwistingSheafIso p
        ((toQuasicoherent X).obj E) m).hom ≫
      chart.hom ≫
      (Scheme.Modules.pullback ψ).map
        ((fiberAlg k E p).pullbackRelativeProjTwistingSheafIso m U).hom ≫
      Proj.pullbackTwistingSheafMap (fiberCoordMap k E p hr)
        (irrelevant_le_map_fiberCoordMap k E p hr) m := by
  intro U ψ chart
  rw [fiberToTotalSpaceTwistingSheafIso_hom_aux, fiberIsoTwistingSheafIso_hom]
  have hc : fiberIsoPullbackComp k E p hr m = chart := rfl
  rw [hc]
  simp only [ψ, U, fiberCoordMapTwistingSheafIso, Proj.pullbackTwistingSheafIso_hom]

/-- The class of every relative twist restricts to the corresponding twisting class. -/
@[simp] theorem pullback_fiberToTotalSpace_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace k E p hr)).obj
        (twistingSheaf X E.obj m)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ := by
  rw [LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    fiberToTotalSpaceTwistingSheafIso k E p hr m⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
