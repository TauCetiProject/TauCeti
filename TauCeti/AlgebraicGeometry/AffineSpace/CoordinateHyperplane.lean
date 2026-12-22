/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Coordinate hyperplanes and strata in affine space

The coordinate hyperplanes are the zero schemes of the standard coordinate functions. Their
scheme-theoretic intersections are affine spaces on the remaining coordinates, with the
inclusion given by setting the selected coordinates to zero. This identifies the relative
dimension of each stratum over the base scheme.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.AffineSpace

section CoordHyperplane

variable (S : Scheme.{u})

/-- The coordinate hyperplane `V(x_i)` on affine space `𝔸(σ; S)` over `S`. -/
noncomputable def coordHyperplane {σ : Type u} (i : σ) : (𝔸(σ; S)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {AffineSpace.coord S i})

theorem coordHyperplane_def {σ : Type u} (i : σ) :
    coordHyperplane S i = Scheme.IdealSheafData.ofIdealTop (Ideal.span {AffineSpace.coord S i}) :=
  (rfl)

open Scheme.IdealSheafData in
/-- Pullback of a coordinate hyperplane is cut out by the pulled-back coordinate. -/
theorem comap_coordHyperplane_eq_ofIdealTop {S Y : Scheme.{u}} {σ : Type u} (i : σ)
    (f : Y ⟶ 𝔸(σ; S)) :
    (coordHyperplane S i).comap f = ofIdealTop (Ideal.span {f.appTop (coord S i)}) := by
  rw [coordHyperplane_def, comap_ofIdealTop, Ideal.map_span, Set.image_singleton]

/-- Pulling back a coordinate hyperplane along base change `𝔸(σ; S) ⟶ 𝔸(σ; T)` gives the
corresponding coordinate hyperplane over `S`. -/
@[simp]
theorem comap_coordHyperplane {T : Scheme.{u}} (f : S ⟶ T) {σ : Type u} (i : σ) :
    (coordHyperplane T i).comap (AffineSpace.map σ f) = coordHyperplane S i := by
  rw [coordHyperplane_def, coordHyperplane_def, Scheme.IdealSheafData.comap_ofIdealTop,
    Ideal.map_span, Set.image_singleton, AffineSpace.map_appTop_coord]

section Stratum

variable {σ : Type u} (J : Finset σ)

open Classical in
/-- The inclusion of the coordinate subspace `𝔸({i // i ∉ J}; S) ⟶ 𝔸(σ; S)` setting the
coordinates in `J` to zero. -/
noncomputable def coordStratumι : 𝔸({i : σ // i ∉ J}; S) ⟶ 𝔸(σ; S) :=
  AffineSpace.homOfVector (𝔸({i : σ // i ∉ J}; S) ↘ S)
    (fun i ↦ if hi : i ∈ J then 0 else AffineSpace.coord S ⟨i, hi⟩)

@[simp]
theorem coordStratumι_over :
    coordStratumι S J ≫ 𝔸(σ; S) ↘ S = 𝔸({i : σ // i ∉ J}; S) ↘ S :=
  AffineSpace.homOfVector_over _ _

open Classical in
/-- The inclusion pulls back the coordinates in `J` to zero and preserves the others. -/
@[simp]
theorem coordStratumι_appTop_coord (i : σ) :
    (coordStratumι S J).appTop (AffineSpace.coord S i) =
      if hi : i ∈ J then 0 else AffineSpace.coord S ⟨i, hi⟩ :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private noncomputable def coordStratumRingHom :
    MvPolynomial σ (ULift.{u} ℤ) →+* MvPolynomial {i : σ // i ∉ J} (ULift.{u} ℤ) :=
  (MvPolynomial.killCompl (Subtype.val_injective (p := (· ∉ J)))).toRingHom

private theorem isClosedImmersion_specMap_coordStratumRingHom :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (coordStratumRingHom J))) :=
  IsClosedImmersion.spec_of_surjective _
    (Function.RightInverse.surjective (MvPolynomial.killCompl_rename_app _))

private theorem isPullback_coordStratumι :
    IsPullback (coordStratumι S J) (AffineSpace.toSpecMvPoly _ S)
      (AffineSpace.toSpecMvPoly _ S) (Spec.map (CommRingCat.ofHom (coordStratumRingHom J))) := by
  let φ := CommRingCat.ofHom (coordStratumRingHom J)
  have hcomm : AffineSpace.toSpecMvPoly {i : σ // i ∉ J} S ≫ Spec.map φ =
      coordStratumι S J ≫ AffineSpace.toSpecMvPoly σ S := by
    apply (AffineSpace.toSpecMvPolyIntEquiv σ).injective
    ext i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp]
    rw [← AffineSpace.coord, coordStratumι_appTop_coord, AffineSpace.toSpecMvPolyIntEquiv_apply]
    rw [Spec.map_appTop_ΓSpecIso_inv]
    simp only [φ, ConcreteCategory.hom_ofHom]
    by_cases hi : i ∈ J
    · have hnot : i ∉ Set.range (Subtype.val : {j : σ // j ∉ J} → σ) := by
        rintro ⟨⟨j, hj⟩, rfl⟩
        exact hj hi
      have hX : coordStratumRingHom J (.X i) = 0 :=
        MvPolynomial.killCompl_X_of_notMem_range _ hnot
      rw [hX, map_zero, map_zero, dite_eq_left hi]
    · have hX : coordStratumRingHom J (.X i) = .X ⟨i, hi⟩ := by
        rw [← MvPolynomial.rename_X Subtype.val (⟨i, hi⟩ : {j : σ // j ∉ J})]
        exact MvPolynomial.killCompl_rename_app _ _
      rw [hX, dite_eq_right hi, AffineSpace.coord, AffineSpace.toSpecMvPolyIntEquiv_apply]
  have hs : IsPullback (coordStratumι S J ≫ 𝔸(σ; S) ↘ S) (AffineSpace.toSpecMvPoly _ S)
      (terminal.from S) (Spec.map φ ≫ terminal.from _) := by
    rw [coordStratumι_over, terminal.comp_from]
    exact IsPullback.of_hasPullback (terminal.from S) _
  exact IsPullback.of_right hs hcomm.symm (IsPullback.of_hasPullback (terminal.from S) _)

/-- The inclusion of a coordinate subspace is a closed immersion. -/
instance isClosedImmersion_coordStratumι : IsClosedImmersion (coordStratumι S J) :=
  MorphismProperty.of_isPullback (isPullback_coordStratumι S J).flip
    (isClosedImmersion_specMap_coordStratumRingHom J)

private theorem ofIdealTop_span_coord_eq_iSup {σ : Type u} (J : Finset σ) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span ((AffineSpace.coord S) '' (J : Set σ))) =
      ⨆ i ∈ J, coordHyperplane S i := by
  refine le_antisymm (Scheme.IdealSheafData.le_def.mpr fun U ↦ ?_) (iSup₂_le fun i hi U ↦ ?_)
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hle : coordHyperplane S i ≤ ⨆ j ∈ J, coordHyperplane S j :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    have hU := hle U
    rw [coordHyperplane_def, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_le_iff_mem] at hU
    exact hU
  · rw [coordHyperplane_def, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨i, hi, rfl⟩))

/-- The kernel of the coordinate-subspace inclusion is generated by the selected coordinates. -/
theorem ker_coordStratumι :
    (coordStratumι S J).ker = ⨆ i ∈ J, coordHyperplane S i := by
  let φ := CommRingCat.ofHom (coordStratumRingHom J)
  have : IsClosedImmersion (Spec.map φ) := isClosedImmersion_specMap_coordStratumRingHom J
  have hker : RingHom.ker φ.hom = Ideal.span (MvPolynomial.X '' (J : Set σ)) :=
    MvPolynomial.ker_killCompl_subtype (R := ULift.{u} ℤ) (J : Set σ)
  rw [← (isPullback_coordStratumι S J).isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.Hom.ker_pullback_fst_Spec_map φ, hker, Ideal.map_span, Set.image_image]
  -- The images of the polynomial generators under the section map are the standard coordinates.
  exact ofIdealTop_span_coord_eq_iSup S J

/-- **Coordinate strata are smaller affine spaces.** The closed subscheme cut out by the
coordinate hyperplanes `V(x_i)` for `i ∈ J` in `𝔸(σ; S)` is isomorphic over `S` to
`𝔸({i : σ // i ∉ J}; S)`. -/
noncomputable def coordStratumIso :
    (⨆ i ∈ J, coordHyperplane S i).subscheme ≅ 𝔸({i : σ // i ∉ J}; S) :=
  let hker : (coordStratumι S J).ker = (⨆ i ∈ J, coordHyperplane S i).subschemeι.ker :=
    (ker_coordStratumι S J).trans (Scheme.IdealSheafData.ker_subschemeι _).symm
  haveI : IsIso (IsClosedImmersion.lift (coordStratumι S J)
      (⨆ i ∈ J, coordHyperplane S i).subschemeι hker.le) :=
    IsClosedImmersion.isIso_lift _ _ hker
  asIso (IsClosedImmersion.lift (coordStratumι S J)
    (⨆ i ∈ J, coordHyperplane S i).subschemeι hker.le)

/-- The inverse stratum isomorphism recovers the inclusion into the ambient affine space. -/
@[reassoc (attr := simp)]
theorem coordStratumIso_inv_subschemeι :
    (coordStratumIso S J).inv ≫ (⨆ i ∈ J, coordHyperplane S i).subschemeι =
      coordStratumι S J := by
  rw [← cancel_epi (coordStratumIso S J).hom, Iso.hom_inv_id_assoc]
  rw [coordStratumIso, asIso_hom, IsClosedImmersion.lift_fac]

/-- The stratum isomorphism is compatible with the structure morphisms to `S`. -/
-- Not `@[simp]`: with the instance `Scheme.IdealSheafData.instOverSubscheme`,
-- `CategoryTheory.comp_over` already rewrites both sides to the structure morphism of the stratum.
@[reassoc]
theorem coordStratumIso_hom_over :
    (coordStratumIso S J).hom ≫ 𝔸({i : σ // i ∉ J}; S) ↘ S =
      (⨆ i ∈ J, coordHyperplane S i).subschemeι ≫ 𝔸(σ; S) ↘ S := by
  rw [← coordStratumι_over S J, ← coordStratumIso_inv_subschemeι_assoc, Iso.hom_inv_id_assoc]

/-- The intersection of `#J` coordinate hyperplanes in finite-dimensional affine space is smooth
over the base of relative dimension `Fintype.card σ - #J`. -/
theorem smoothOfRelativeDimension_coordStratum [Fintype σ] :
    SmoothOfRelativeDimension (Fintype.card σ - J.card)
      ((⨆ i ∈ J, coordHyperplane S i).subschemeι ≫ 𝔸(σ; S) ↘ S) := by
  classical
  rw [← coordStratumIso_hom_over S J]
  have hcard : Nat.card {i : σ // i ∉ J} = Fintype.card σ - J.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension (Fintype.card σ - J.card)) (coordStratumIso S J).hom
    (𝔸({i : σ // i ∉ J}; S) ↘ S)).mpr (AffineSpace.smoothOfRelativeDimension_of_card_eq S hcard)

end Stratum

end CoordHyperplane

end AlgebraicGeometry.AffineSpace
