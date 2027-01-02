/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.RelativeProj.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension

/-!
# Fibers of projective bundles at local-ring-valued points

We choose a basis of the pullback of a bundle of rank `r` at the chosen point. This choice
parametrizes the fiber by the projective space associated to `k^r`. The construction uses the
affine comparison `relativeProjIsoProj` for the spectrum and changes scalars from global sections
to the local ring. The pullback square comes from `projectiveBundle.isPullback`, and the
twisting-sheaf comparison uses `pullbackHomTwistingSheafIso`.

## Main results

* `isPullback_fiberToTotalSpace` identifies the parametrized fiber with the base change.
* `isClosedImmersion_fiberToTotalSpace` applies when the point map is a closed immersion, and
  `isIso_fiberToTotalSpace` when it is an isomorphism.
* `isIntegral_of_field` and `topologicalKrullDim_of_field`: over a field `κ`, the projective bundle
  of a sheaf of rank `e + 1` is integral of dimension `e`.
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

local notation "Φ" => LinearEquiv.symmetricAlgebraMapIsoₛₗ
  (pullbackSectionsBasisEquiv k E p hr)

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
  Φ ≪≫ Ψ ≪≫ (fiberAlg k E p).relativeProjIsoProj.symm

/-- The map from the projective space of `k^r` to the total space over `p`. It composes the
coordinates from an arbitrary choice of basis with the canonical base-change map. -/
def fiberToTotalSpace : Proj 𝒜 ⟶ projectiveBundle X E.obj :=
  (fiberIso k E p hr).hom ≫ pullbackHom p ((toQuasicoherent X).obj E)

/-- The fibre map is the chosen parametrization followed by the base-change map. -/
theorem fiberToTotalSpace_def :
    fiberToTotalSpace k E p hr = (fiberIso k E p hr).hom ≫ pullbackHom p
      ((toQuasicoherent X).obj E) :=
  (rfl)

-- Rewriting the inner Iso.trans_hom directly cannot match the bundled projective bundle
-- against its relative Proj presentation. Record the definitional equality at this type.
private lemma fiberIso_hom_eq :
    (fiberIso k E p hr).hom =
      (Φ).hom ≫ (Ψ).hom ≫
        (fiberAlg k E p).relativeProjIsoProj.inv := (rfl)

/-- The chosen parametrization of the fiber respects the projection to the local ring. -/
@[reassoc (attr := simp)]
theorem fiberIso_hom_projection :
    (fiberIso k E p hr).hom ≫ projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)).obj =
      Proj 𝒜 ↘ Spec (.of k) := by
  rw [fiberIso_hom_eq]
  -- Rewriting projection_def fails to match the bundled pullback sheaf at implicit transparency.
  change _ ≫ (fiberAlg k E p).relativeProjToBase = _
  rw [
    Category.assoc, Category.assoc, CommMon.relativeProjIsoProj_inv_relativeProjToBase,
    ← Category.assoc (Ψ).hom, sectionsProjIso_hom_toSpecCoeff,
    ← Category.assoc, LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom_toSpecCoeff]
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
  simpa only [toQuasicoherent_obj_obj] using h

/-- The map from the fiber to the total space lies above the given point. -/
@[reassoc (attr := simp)]
theorem fiberToTotalSpace_projection :
    fiberToTotalSpace k E p hr ≫ projection X E.obj = (Proj 𝒜 ↘ Spec (.of k)) ≫ p :=
  (isPullback_fiberToTotalSpace k E p hr).w

/-- If `p` is a closed immersion, so is the parameterized map from the fiber to the total space. -/
instance isClosedImmersion_fiberToTotalSpace [IsClosedImmersion p] :
    IsClosedImmersion (fiberToTotalSpace k E p hr) :=
  MorphismProperty.of_isPullback (isPullback_fiberToTotalSpace k E p hr).flip ‹_›

/-- If `p` is an isomorphism, so is the parameterized map from the fiber to the total space: over
a point, the projective bundle is the projective space of `k^r`. -/
instance isIso_fiberToTotalSpace [IsIso p] : IsIso (fiberToTotalSpace k E p hr) :=
  (isPullback_fiberToTotalSpace k E p hr).isIso_fst_of_isIso

/-- The homogeneous coordinate map in the chosen frame of the pullback. -/
def fiberCoordMap : (fiberAlg k E p).gradedSectionsGrading ⊤ →+*ᵍ 𝒜 :=
  (pullbackSectionsBasisEquiv k E p hr).toLinearMap.symmetricAlgebraGradedMapₛₗ.comp
    (gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)) (isAffineOpen_top _))

/-- The coordinate map transports the symmetric algebra of the pullback sections. -/
theorem fiberCoordMap_def : fiberCoordMap k E p hr =
    (pullbackSectionsBasisEquiv k E p hr).toLinearMap.symmetricAlgebraGradedMapₛₗ.comp
      (gradedSymmetricAlgebraSectionsGradedHomInv
        ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E))
          (isAffineOpen_top _)) := (rfl)

lemma irrelevant_le_map_fiberCoordMap :
    HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant ((fiberAlg k E p).gradedSectionsGrading ⊤)).map
        (fiberCoordMap k E p hr) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv
      ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)) (isAffineOpen_top _))
    (pullbackSectionsBasisEquiv k E p hr).irrelevant_le_map_symmetricAlgebraGradedMapₛₗ

/-- The fibre parametrization is induced by the coordinate map on the affine chart. -/
theorem fiberIso_hom :
    (fiberIso k E p hr).hom =
      Proj.map (fiberCoordMap k E p hr) (irrelevant_le_map_fiberCoordMap k E p hr) ≫
        (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ := by
  rw [fiberIso_hom_eq,
    LinearEquiv.symmetricAlgebraMapIsoₛₗ_hom, sectionsProjIso_hom,
    CommMon.relativeProjIsoProj_inv]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fiberAlg k E p).relativeProjCover.f ⟨⊤, isAffineOpen_top _⟩)
      (Proj.map_comp _ _ (irrelevant_le_map_gradedSymmetricAlgebraSectionsGradedHomInv
        ((QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)) (isAffineOpen_top _))
        (pullbackSectionsBasisEquiv k E p hr).irrelevant_le_map_symmetricAlgebraGradedMapₛₗ).symm)

/-- The graded change of coordinates identifies the twist on the affine chart with the
twist on the coordinate projective space. -/
private def fiberCoordMapTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (Proj.map (fiberCoordMap k E p hr)
      (irrelevant_le_map_fiberCoordMap k E p hr))).obj
        (Proj.twistingSheaf ((fiberAlg k E p).gradedSectionsGrading ⊤) m) ≅
      Proj.twistingSheaf 𝒜 m :=
  let Fp := (QuasicoherentSheaf.pullback p).obj ((toQuasicoherent X).obj E)
  let s : (fiberAlg k E p).gradedSectionsGrading ⊤ 1 → _ := fun t ↦ t.val
  have hcov := iSup_basicOpen_symAlg_eq_top (Spec (.of k)) Fp.obj ⊤ (isAffineOpen_top _)
  let φ := fiberCoordMap k E p hr
  have hφ := irrelevant_le_map_fiberCoordMap k E p hr
  Proj.pullbackTwistingSheafIso φ hφ s (fun t ↦ t.property) hcov m

/-- The fibre isomorphism restricts the relative twist along the top affine chart. -/
private def fiberIsoTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (fiberIso k E p hr).hom).obj
      (twistingSheaf (Spec (.of k)) ((QuasicoherentSheaf.pullback p).obj
        ((toQuasicoherent X).obj E)).obj m).obj ≅ Proj.twistingSheaf 𝒜 m :=
  Scheme.Modules.pullbackObjIsoOfEqComp (fiberIso_hom k E p hr)
    ((fiberAlg k E p).pullbackRelativeProjTwistingSheafIso m
      ⟨⊤, isAffineOpen_top (Spec (.of k))⟩) (fiberCoordMapTwistingSheafIso k E p hr m)

/-- Every relative twist restricts to the corresponding twist on the parametrized fibre. -/
def fiberToTotalSpaceTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (fiberToTotalSpace k E p hr)).obj (twistingSheaf X E.obj m).obj ≅
      Proj.twistingSheaf 𝒜 m :=
  Scheme.Modules.pullbackObjIsoOfEqComp (fiberToTotalSpace_def k E p hr)
    (pullbackHomTwistingSheafIso p ((toQuasicoherent X).obj E) m)
    (fiberIsoTwistingSheafIso k E p hr m)

/-- The class of every relative twist restricts to the corresponding twisting class. -/
@[simp] theorem pullback_fiberToTotalSpace_twistingSheaf (m : ℤ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberToTotalSpace k E p hr)).obj
        (twistingSheaf X E.obj m)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ := by
  rw [LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    fiberToTotalSpaceTwistingSheafIso k E p hr m⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

variable (κ : Type u) [Field κ] {e : ℕ}
  (E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of κ)) (e + 1))

/-- Over a field `κ`, the projective bundle of a sheaf of constant rank `e + 1` is integral, being
isomorphic to the projective space `ℙ^e_κ`. -/
instance isIntegral_of_field : IsIntegral (projectiveBundle (Spec (.of κ)) E.obj.obj) :=
  IsIntegral.of_isIso (fiberToTotalSpace κ E.obj (𝟙 (Spec (.of κ))) (E.rank_apply _))

/-- Over a field `κ`, the projective bundle of a sheaf of constant rank `e + 1` has dimension `e`,
being isomorphic to the projective space `ℙ^e_κ`. -/
theorem topologicalKrullDim_of_field :
    topologicalKrullDim (projectiveBundle (Spec (.of κ)) E.obj.obj) = e :=
  (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso
    (fiberToTotalSpace κ E.obj (𝟙 (Spec (.of κ))) (E.rank_apply _)))).isHomeomorph).symm.trans
    (TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_eq_of_finrank_eq_succ (by simp))

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
