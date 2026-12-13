/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Pullback.Over

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Regular.Flat
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.CenterFiber
import TauCeti.AlgebraicGeometry.Blowup.EtaleCoordinates
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Smooth.Section

/-!
# Blowing up a section of a smooth morphism

For a closed-immersion section `s : S ⟶ X` of a smooth morphism `f : X ⟶ S`, this file proves
the following results.

* `smoothOfRelativeDimension_blowupToBase_comp_of_comp_eq_id`: if `f` is smooth of relative
  dimension `d`, so is `Bl_s X ⟶ S`.
* `exists_isPullback_exceptional_projSymmetricAlgebra_of_comp_eq_id`: in relative dimension `d`,
  the exceptional divisor is locally `Proj (Sym (Fin d → 𝒪_S))`.
* `exists_isPullback_exceptional_projectiveLine_of_comp_eq_id`: in relative dimension two, the
  exceptional divisor is locally a projective line.
* `smoothOfRelativeDimension_exceptional_subschemeι_comp_of_comp_eq_id`: in relative dimension
  `d`, the exceptional divisor is smooth over `S` of relative dimension `d - 1`.
* `isProper_exceptional_subschemeι_comp_of_comp_eq_id`: the exceptional divisor is proper over
  `S`.
* `isRelativeEffectiveCartier_exceptional_of_comp_eq_id`: the exceptional divisor is relative
  effective Cartier over `S`.
* `isIso_blowupBaseChangeHom_ker_of_comp_eq_id`: the blowup commutes with arbitrary base change.
  `SplitEpi.isPullback_blowupMap_ker_pullback_section` and
  `SplitEpi.isPullback_blowupToBase_comp_ker_pullback_section` give the cartesian squares over
  `X` and over `S`.
* `isIso_blowupBaseChangeHom_affineSpace_zeroSection_dualNumber`: the zero-section blowup of
  affine two-space commutes with base change along `Spec k ⟶ Spec (DualNumber k)`.
* `IdealSheafData.section_pullback_map_not_mem_range_of_not_isEffectiveCartier`: section-extension
  obstruction over non-Cartier centers.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- For a separated scheme `X` over `S`, consider the composite of `p` with the blowup
morphism. A section after schematically dense base change cannot extend over `S` if the
blowup centre is not effective Cartier. -/
theorem section_pullback_map_not_mem_range_of_not_isEffectiveCartier
    {η Y S : Scheme.{u}} {f : X ⟶ S} (j : η ⟶ S) [IsSeparated f]
    [IsSchemeTheoreticallyDominant (pullback.fst f j)] {p : Y ⟶ I.blowup}
    {s : (Over.pullback j).obj (Over.mk f) ⟶
      (Over.pullback j).obj (Over.mk (p ≫ I.blowupToBase ≫ f))}
    (hs : s ≫ (Over.pullback j).map
      (Over.homMk (p ≫ I.blowupToBase) (Category.assoc _ _ _) :
        Over.mk (p ≫ I.blowupToBase ≫ f) ⟶ Over.mk f) = 𝟙 _) (hI : ¬ I.IsEffectiveCartier) :
    s ∉ Set.range ((Over.pullback j).map : (Over.mk f ⟶ Over.mk (p ≫ I.blowupToBase ≫ f)) → _) := by
  rintro ⟨g, rfl⟩
  have hd : IsSchemeTheoreticallyDominant (pullback.fst (Over.mk f).hom j) := by
    simpa only [Over.mk_hom] using
      (inferInstance : IsSchemeTheoreticallyDominant (pullback.fst f j))
  have hf : IsSeparated (Over.mk f).hom := by
    simpa only [Over.mk_hom] using (inferInstance : IsSeparated f)
  have he : g ≫ (Over.homMk (p ≫ I.blowupToBase) (Category.assoc _ _ _) :
      Over.mk (p ≫ I.blowupToBase ≫ f) ⟶ Over.mk f) = 𝟙 _ := by
    apply Over.pullback_map_injective_of_isSchemeTheoreticallyDominant j
    rw [(Over.pullback j).map_comp, (Over.pullback j).map_id]
    exact hs
  apply hI (I.isSplitEpi_blowupToBase_iff.mp (IsSplitEpi.mk' ⟨g.left ≫ p, ?_⟩))
  simpa only [Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left, Category.assoc] using
    congrArg Over.Hom.left he

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open scoped Pointwise TensorProduct

variable {X S : Scheme.{u}} {f : X ⟶ S} (s : S ⟶ X)

section LocalCoordinates

private lemma apply_section_apply (hs : s ≫ f = 𝟙 S) (y : S) : f (s y) = y := by
  rw [← Scheme.Hom.comp_apply, hs]
  rfl

private lemma appLE_comp_appLE_eq_id_of_comp_eq_id (hs : s ≫ f = 𝟙 S)
    {W : S.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ W) (hsV : W ≤ s ⁻¹ᵁ V) :
    f.appLE W V e ≫ s.appLE V W hsV = 𝟙 _ := by
  rw [Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_id_of_eq_id hs _ _

private abbrev HasStandardSmoothChart (f : X ⟶ S) (d : ℕ) (x : X) : Prop :=
  ∃ (W : S.Opens) (_ : IsAffineOpen W) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
    (e : V ≤ f ⁻¹ᵁ W), (f.appLE W V e).hom.IsStandardSmoothOfRelativeDimension d

private lemma exists_shrunk_section_charts {d : ℕ} (hs : s ≫ f = 𝟙 S)
    {y : S} (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ (W : S.affineOpens) (V : X.affineOpens) (_ : y ∈ W.val) (e : V.val ≤ f ⁻¹ᵁ W.val)
      (_ : s ⁻¹ᵁ V.val = W.val), (f.appLE W V e).hom.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨W₂, hW₂, V₂, hV₂, hxV₂, e₂, h₂⟩ := hchart
  obtain ⟨c, hcle, hyc⟩ := hW₂.exists_basicOpen_le (V := s ⁻¹ᵁ V₂) ⟨y, hxV₂⟩
    (by simpa only [Scheme.Hom.mem_preimage, apply_section_apply s hs] using e₂ hxV₂)
  let W : S.affineOpens := ⟨S.basicOpen c, hW₂.basicOpen c⟩
  let V : X.affineOpens := ⟨X.basicOpen (f.appLE W₂ V₂ e₂ c), hV₂.basicOpen _⟩
  have hV_eq : V.val = V₂ ⊓ f ⁻¹ᵁ W.val := Scheme.basicOpen_appLE f V₂ W₂ e₂ c
  have := hV₂.isLocalization_basicOpen (f.appLE W₂ V₂ e₂ c)
  have := hW₂.isLocalization_basicOpen c
  refine ⟨W, V, hyc, hV_eq ▸ inf_le_right, ?_, ?_⟩
  · apply SetLike.ext
    intro z
    rw [Scheme.Hom.mem_preimage, hV_eq, Opens.mem_inf, Scheme.Hom.mem_preimage,
      apply_section_apply s hs]
    exact ⟨And.right, fun hz ↦ ⟨hcle hz, hz⟩⟩
  · rw [hW₂.appLE_eq_away_map f hV₂]
    exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves d).away _ _ _ _ h₂

private lemma preimage_basicOpen_eq_of_appLE_eq_one {W : S.Opens} {V : X.Opens}
    (hsV : s ⁻¹ᵁ V = W) {r : Γ(X, V)} (hr : s.appLE V W hsV.ge r = 1) :
    s ⁻¹ᵁ X.basicOpen r = W := by
  have he := Scheme.basicOpen_appLE s W V hsV.ge r
  rw [hr, S.basicOpen_of_isUnit isUnit_one] at he
  exact le_antisymm ((s.preimage_mono (X.basicOpen_le r)).trans_eq hsV)
    (he.le.trans inf_le_right)

private lemma exists_affineOpen_etale_mvPolynomial_ker_eq {d : ℕ} (hs : s ≫ f = 𝟙 S)
    [IsClosedImmersion s] {y : S} (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ (W : S.affineOpens) (V : X.affineOpens) (_ : y ∈ W.val) (_ : s y ∈ V.val)
      (e : V.val ≤ f ⁻¹ᵁ W.val) (hsV : s ⁻¹ᵁ V.val = W.val),
      letI : Algebra Γ(S, W) Γ(X, V) := (f.appLE W V e).hom.toAlgebra
      ∃ φ : MvPolynomial (Fin d) Γ(S, W) →ₐ[Γ(S, W)] Γ(X, V),
        φ.toRingHom.Etale ∧
        s.ker.ideal V = (MvPolynomial.idealOfVars (Fin d) Γ(S, W)).map φ.toRingHom ∧
        s.ker.ideal V = RingHom.ker (s.appLE V W hsV.ge).hom := by
  obtain ⟨W, V, hyW, e, hsV, h⟩ := exists_shrunk_section_charts s hs hchart
  have hσ := appLE_comp_appLE_eq_id_of_comp_eq_id s hs e hsV.ge
  let := (f.appLE W V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension d Γ(S, W) Γ(X, V) := h
  obtain ⟨g, hg, hgX, r, hr, hle⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial_smul_ker_le d
      { (s.appLE V W hsV.ge).hom with commutes' a := congr($hσ a) }
  let V' : X.affineOpens := ⟨X.basicOpen r, V.property.basicOpen r⟩
  have hleV : V'.val ≤ V.val := X.basicOpen_le r
  have hsV' : s ⁻¹ᵁ V'.val = W.val := preimage_basicOpen_eq_of_appLE_eq_one s hsV hr
  have := V.property.isLocalization_basicOpen r
  let := (f.appLE W.val V'.val (hleV.trans e)).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, V) Γ(X, V') := .of_algebraMap_eq' <| by
    simp only [RingHom.algebraMap_toAlgebra]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map f e (homOfLE hleV).op).symm
  refine ⟨W, V', hyW, hsV'.ge hyW, hleV.trans e, hsV',
    (IsScalarTower.toAlgHom Γ(S, W) Γ(X, V) Γ(X, V')).comp g,
    RingHom.Etale.stableUnderComposition _ _ hg
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)), ?_,
    ker_ideal_eq_ker_appLE s V'.property hsV'⟩
  have hmap_open : s.ker.ideal V' = (s.ker.ideal V).map (algebraMap Γ(X, V) Γ(X, V')) :=
    (s.ker.map_ideal_basicOpen V r).symm
  rw [hmap_open, ker_ideal_eq_ker_appLE s V.property hsV]
  refine Ideal.map_eq_map_of_isUnit_of_smul_le g.toRingHom (algebraMap Γ(X, V) Γ(X, V'))
    (s.appLE V'.val W.val hsV'.ge).hom _ _ (IsLocalization.Away.algebraMap_isUnit r) hle
    (by rw [← ker_ideal_eq_ker_appLE s V.property hsV, ← hmap_open,
      ker_ideal_eq_ker_appLE s V'.property hsV']) ?_
  rw [MvPolynomial.idealOfVars, Ideal.span_le]; rintro _ ⟨i, rfl⟩
  exact (congrArg (fun ψ : Γ(X, V) ⟶ Γ(S, W) ↦ ψ.hom (g (MvPolynomial.X i)))
    (Scheme.Hom.map_appLE s hsV'.ge (homOfLE hleV).op)).trans (hgX i)

end LocalCoordinates

section Smoothness

private lemma smoothOfRelativeDimension_affineBlowupι_comp {d : ℕ}
    (W : S.affineOpens) (V : X.affineOpens) (e : V.val ≤ f ⁻¹ᵁ W.val) (i : Fin d)
    [Algebra Γ(S, W) Γ(X, V)] (halg : algebraMap Γ(S, W) Γ(X, V) = (f.appLE W V e).hom)
    (φ : MvPolynomial (Fin d) Γ(S, W) →ₐ[Γ(S, W)] Γ(X, V)) (J : Ideal Γ(X, V))
    (hφ : φ.toRingHom.Etale)
    (hJ : J = (Ideal.span ((MvPolynomial.X : Fin d → MvPolynomial (Fin d) Γ(S, W)) ''
      Set.univ)).map φ.toRingHom)
    (hi : φ (MvPolynomial.X i) ∈ J) :
    SmoothOfRelativeDimension d
      (affineBlowupι (Localization.Away (φ (MvPolynomial.X i))) hi ≫
        Proj.toSpecCoeff (reesAlgebra.grade J) ≫
          Spec.map (f.appLE W V e) ≫ W.property.fromSpec) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower Γ(S, W) (MvPolynomial (Fin d) Γ(S, W)) Γ(X, V) :=
    .of_algebraMap_eq (fun r ↦ (φ.commutes r).symm)
  have : Algebra.Etale (MvPolynomial (Fin d) Γ(S, W)) Γ(X, V) := hφ
  subst hJ
  have hchartMap : affineBlowupι (Localization.Away (φ (MvPolynomial.X i))) hi ≫
        Proj.toSpecCoeff (reesAlgebra.grade _) ≫ Spec.map (f.appLE W V e) ≫ W.property.fromSpec =
      coordinateBlowupChartMap (R := Γ(S, W)) Set.univ i Γ(X, V) ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(S, W) (MvPolynomial (Fin d) Γ(S, W)))) ≫ W.property.fromSpec := by
    rw [← Category.assoc, affineBlowupι_toSpecCoeff, coordinateBlowupChartMap_def,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2; apply CommRingCat.hom_ext; ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [← halg, ← IsScalarTower.algebraMap_apply Γ(S, W) Γ(X, V)]
    exact congrArg Subtype.val
      ((coordinateBlowupChartHom (R := Γ(S, W)) Set.univ i Γ(X, V)).commutes r).symm
  rw [hchartMap]
  have := etale_coordinateBlowupChartMap (R := Γ(S, W)) Set.univ i Γ(X, V)
  have : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(S, W) (MvPolynomial (Fin d) Γ(S, W))))) := by
    simpa only [Nat.card_fin] using SmoothOfRelativeDimension.specMap_mvPolynomial Γ(S, W) (Fin d)
  have := IsAffineOpen.isOpenImmersion_fromSpec W.property
  simpa only [Nat.zero_add, Nat.add_zero] using
    (inferInstance : SmoothOfRelativeDimension (0 + (d + 0)) _)

private lemma exists_open_smoothOfRelativeDimension_blowup (d : ℕ) (hs : s ≫ f = 𝟙 S)
    [IsClosedImmersion s] [SmoothOfRelativeDimension d f] (p : s.ker.blowup) :
    ∃ V : (s.ker.blowup).Opens, p ∈ V ∧
      SmoothOfRelativeDimension d (V.ι ≫ s.ker.blowupToBase ≫ f) := by
  by_cases hp : s.ker.blowupToBase p ∈ s.ker.support
  · rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      s.isClosedEmbedding.isClosed_range.closure_eq] at hp
    obtain ⟨y, hy⟩ := hp
    obtain ⟨W, V, -, hsyV, e, -, φ, hφ, hmap, -⟩ :=
      exists_affineOpen_etale_mvPolynomial_ker_eq s hs
        (SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f)
          (s y))
    let := (f.appLE W V e).hom.toAlgebra
    have hVa : IsAffineOpen V.val := V.property
    have hpV : p ∈ (s.ker.blowupChart hVa).opensRange := by
      rwa [s.ker.opensRange_blowupChart hVa, Scheme.Hom.mem_preimage, ← hy]
    obtain ⟨q, rfl⟩ := Scheme.Hom.mem_opensRange.mp hpV
    let hi_mem (j : Fin d) : φ (MvPolynomial.X j) ∈ s.ker.ideal V :=
      hmap ▸ Ideal.mem_map_of_mem φ.toRingHom (Ideal.subset_span ⟨j, rfl⟩)
    have hq_mem : q ∈ ⨆ i : Fin d,
        (affineBlowupι (Localization.Away (φ (MvPolynomial.X i))) (hi_mem i)).opensRange := by
      rw [iSup_opensRange_affineBlowupι]; · trivial
      · rw [hmap, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]; rfl
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hq_mem
    let m := affineBlowupι (Localization.Away (φ (MvPolynomial.X i))) (hi_mem i) ≫
      s.ker.blowupChart hVa
    have hsm : SmoothOfRelativeDimension d (m ≫ s.ker.blowupToBase ≫ f) := by
      dsimp only [m]
      rw [Category.assoc, s.ker.blowupChart_blowupToBase_assoc hVa,
        ← IsAffineOpen.SpecMap_appLE_fromSpec f W.property hVa e]
      exact smoothOfRelativeDimension_affineBlowupι_comp W V e i rfl φ (s.ker.ideal V) hφ
        (hmap.trans (by rw [MvPolynomial.idealOfVars, Set.image_univ])) (hi_mem i)
    have : IsOpenImmersion m := IsOpenImmersion.comp _ _
    refine ⟨m.opensRange, Scheme.Hom.mem_opensRange.mpr
      (by obtain ⟨u, rfl⟩ := hi; exact ⟨u, rfl⟩), ?_⟩
    rw [← IsOpenImmersion.isoOfRangeEq_hom_fac m.opensRange.ι m (by simp), Category.assoc]
    exact IsZariskiLocalAtSource.comp hsm _
  · have hU := s.ker.compl_support_comap s.ker.blowupToBase
    refine ⟨(s.ker.comap s.ker.blowupToBase).support.compl, hU ▸ hp, ?_⟩
    rw [hU, ← morphismRestrict_ι_assoc]
    have := s.ker.isIso_blowupToBase_restrict_compl_support
    exact IsZariskiLocalAtSource.comp
      (IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) inferInstance _) _

/-- **The blowup of a section of a smooth morphism is smooth.** If `s : S ⟶ X` is a
closed-immersion section of a morphism `f : X ⟶ S` smooth of relative dimension `d`, then
`Bl_s X ⟶ S` is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_blowupToBase_comp_of_comp_eq_id {d : ℕ}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension d (s.ker.blowupToBase ≫ f) := by
  choose V hVp hsm using fun p : s.ker.blowup ↦
    exists_open_smoothOfRelativeDimension_blowup s d hs p
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension d) V
    (eq_top_iff.mpr fun p _ ↦ Opens.mem_iSup.mpr ⟨p, hVp p⟩)).mpr hsm

end Smoothness

section ExceptionalDivisor

open RingTheory.Sequence

private lemma isPullback_projSymmetricAlgebra_of_ringEquiv {R₀ R₁ : Type u}
    [CommRing R₀] [CommRing R₁] {n d : ℕ} (hn : n = d) (e : R₀ ≃+* R₁) :
    ∃ j : Proj (SymmetricAlgebra.homogeneousSubmodule R₁ (Fin d → R₁)) ⟶
        Proj (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin n → R₀)),
      IsPullback j (SymmetricAlgebra.projToSpec R₁ (Fin d → R₁))
        (SymmetricAlgebra.projToSpec R₀ (Fin n → R₀))
        (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  let := e.toRingHom.toAlgebra
  let flin : R₁ ⊗[R₀] (Fin n → R₀) ≃ₗ[R₁] (Fin d → R₁) :=
    (TensorProduct.piRight R₀ R₁ R₁ (fun _ ↦ R₀)).trans <|
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid R₀ _ _).trans
        (LinearEquiv.piCongrLeft R₁ (fun _ ↦ R₁) (finCongr hn))
  let iso := Proj.symmetricAlgebraMapIso R₁ flin
  have hbc := AlgebraicGeometry.Proj.isPullback_symmetricAlgebra_baseChange R₀ R₁ (Fin n → R₀)
  refine ⟨iso.hom ≫ (Proj.symmetricAlgebraScalarTensorIso R₀ R₁ (Fin n → R₀)).hom ≫
    Proj.baseChangeProjection (SymmetricAlgebra.homogeneousSubmodule R₀ (Fin n → R₀)) R₁,
    hbc.of_iso iso.symm (.refl _) (.refl _) (.refl _) (by simp) (by simp [iso]) (by simp) rfl⟩

private theorem exists_isPullback_exceptional_projSymmetricAlgebra_of_chart {d : ℕ}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] {y : S}
    (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ (W : S.affineOpens)
      (p : Proj (SymmetricAlgebra.homogeneousSubmodule Γ(S, W) (Fin d → Γ(S, W))) ⟶
        (s.ker.comap s.ker.blowupToBase).subscheme),
      y ∈ W.val ∧
        IsPullback p (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)))
          ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f)
          W.property.fromSpec := by
  obtain ⟨W, V, hyW, -, e, hsV, φ, hφ, hmap, hker⟩ :=
    exists_affineOpen_etale_mvPolynomial_ker_eq s hs hchart
  let := (f.appLE W V e).hom.toAlgebra; let := φ.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin d) Γ(S, W)) Γ(X, V) :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ).1
  let xs : List Γ(X, V) := List.ofFn fun i : Fin d ↦ φ (MvPolynomial.X i)
  have hxs : IsWeaklyRegular Γ(X, V) xs := by
    convert (MvPolynomial.isWeaklyRegular_map_X (R := Γ(S, W)) (List.finRange d)
      (List.nodup_finRange d)).of_flat (S := Γ(X, V)) using 2
    simp [xs, List.ofFn_eq_map, RingHom.algebraMap_toAlgebra]
  have hIxs : Ideal.ofList xs = s.ker.ideal V := by
    rw [hmap, MvPolynomial.idealOfVars, Ideal.map_span, Ideal.ofList]
    dsimp only [xs]; congr 1; ext; simp [Set.mem_range]
  have hcomp := appLE_comp_appLE_eq_id_of_comp_eq_id s hs e hsV.ge
  let e_quot : Γ(X, V) ⧸ s.ker.ideal V ≃+* Γ(S, W) :=
    (Ideal.quotEquivOfEq hker).trans
      (RingHom.quotientKerEquivOfRightInverse fun a ↦ congr($hcomp a))
  have hquot_comp : CommRingCat.ofHom (Ideal.Quotient.mk (s.ker.ideal V)) ≫
      CommRingCat.ofHom e_quot.toRingHom = s.appLE V W hsV.ge := by ext; simp [e_quot]
  obtain ⟨k, hk⟩ := isPullback_projSymmetricAlgebra_of_ringEquiv
    (n := xs.length) (d := d) (by simp [xs]) e_quot
  have hpasted := hk.paste_horiz <| by
    simpa only [Proj.toSpecCoeff_homogeneousSubmodule] using
      (isPullback_affineBlowupExceptionalIsoProjSymmetricAlgebra hxs hIxs).paste_horiz
        (s.ker.isPullback_blowupChart_fromSpec V.property).flip
  rw [← Spec.map_comp_assoc, hquot_comp,
    IsAffineOpen.SpecMap_appLE_fromSpec s V.property W.property hsV.ge] at hpasted
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, IsPullback m₀
      (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)))
      s.ker.blowupToBase (W.property.fromSpec ≫ s) := ⟨_, hpasted⟩
  have := s.isIso_ker_subschemeι_comp hs
  let E := s.ker.comap s.ker.blowupToBase
  have hE := s.ker.isPullback_comap_subschemeι s.ker.blowupToBase
  have hbot : IsPullback s.ker.subschemeι (s.ker.subschemeι ≫ f) (𝟙 X) s :=
    IsPullback.of_vert_isIso ⟨by
      conv_rhs => arg 2; rw [(s.ker.eq_sectionOfIsIso_iff f hs).mpr rfl]
      simp⟩
  have hES : IsPullback E.subschemeι (E.subschemeι ≫ s.ker.blowupToBase ≫ f)
      (s.ker.blowupToBase ≫ 𝟙 X) s := by
    simpa only [← hE.w_assoc, Category.assoc] using hE.paste_vert hbot
  let p := hES.lift m₀ (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)) ≫
    W.property.fromSpec) (by simpa only [Category.assoc, Category.comp_id] using hm₀.w)
  exact ⟨W, p, hyW, IsPullback.of_right ((hES.lift_fst _ _ _).symm ▸ hm₀)
    (hES.lift_snd _ _ _) hES⟩

/-- **Local projective-space structure of the exceptional divisor.** Over an affine cover of `S`,
the exceptional divisor of `Bl_s X` is the projective spectrum of the symmetric algebra on `d`
generators. -/
theorem exists_isPullback_exceptional_projSymmetricAlgebra_of_comp_eq_id {d : ℕ}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [SmoothOfRelativeDimension d f] (y : S) :
    ∃ (W : S.affineOpens)
      (p : Proj (SymmetricAlgebra.homogeneousSubmodule Γ(S, W) (Fin d → Γ(S, W))) ⟶
        (s.ker.comap s.ker.blowupToBase).subscheme),
      y ∈ W.val ∧
        IsPullback p (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)))
          ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f)
          W.property.fromSpec :=
  exists_isPullback_exceptional_projSymmetricAlgebra_of_chart s (f := f) hs
    (SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) (s y))

private lemma morphismProperty_exceptional_of_projSymmetricAlgebra
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s]
    (h : ∀ y : S, ∃ d : ℕ, HasStandardSmoothChart f d (s y) ∧
      ∀ W : S.affineOpens, P (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)))) :
    P ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f) := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := P) fun y ↦ ?_
  obtain ⟨d, hchart, hP⟩ := h y
  obtain ⟨W, p, hyW, hpb⟩ :=
    exists_isPullback_exceptional_projSymmetricAlgebra_of_chart s (f := f) hs hchart
  have := IsAffineOpen.isOpenImmersion_fromSpec W.property
  refine ⟨W.property.fromSpec.opensRange, by rw [W.property.opensRange_fromSpec]; exact hyW, ?_⟩
  refine (MorphismProperty.arrow_mk_iso_iff _
      (morphismRestrictOpensRange _ W.property.fromSpec)).mpr
    ((MorphismProperty.arrow_mk_iso_iff _ ?_).mp (hP W))
  exact Arrow.isoMk hpb.isoPullback (Iso.refl _) (by simp)

private lemma morphismProperty_exceptional_of_smooth
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [Smooth f]
    (hP : ∀ (d : ℕ) (W : S.affineOpens),
      P (SymmetricAlgebra.projToSpec Γ(S, W) (Fin d → Γ(S, W)))) :
    P ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f) := by
  refine morphismProperty_exceptional_of_projSymmetricAlgebra s (f := f) P hs fun y ↦ ?_
  obtain ⟨d, hchart⟩ := f.exists_isStandardSmoothOfRelativeDimension_of_smooth (s y)
  exact ⟨d, hchart, hP d⟩

/-- **The exceptional divisor of a section blowup is smooth** of relative dimension `d - 1`. -/
theorem smoothOfRelativeDimension_exceptional_subschemeι_comp_of_comp_eq_id {d : ℕ}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [SmoothOfRelativeDimension d f] :
    SmoothOfRelativeDimension (d - 1)
      ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f) :=
  morphismProperty_exceptional_of_projSymmetricAlgebra s (f := f)
    (@SmoothOfRelativeDimension (d - 1)) hs fun y ↦
      ⟨d, SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := f) (s y), fun W ↦ by simpa only [Nat.card_fin] using
        SymmetricAlgebra.smoothOfRelativeDimension_projToSpec Γ(S, W) (Pi.basisFun Γ(S, W) (Fin d))⟩

/-- **The exceptional divisor of a section blowup is proper over the base.** -/
theorem isProper_exceptional_subschemeι_comp_of_comp_eq_id
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [Smooth f] :
    IsProper ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f) :=
  morphismProperty_exceptional_of_smooth s (f := f) (@IsProper) hs (fun _ _ ↦ inferInstance)

/-- **The exceptional divisor of a section blowup is a relative effective Cartier divisor.** -/
theorem isRelativeEffectiveCartier_exceptional_of_comp_eq_id
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [Smooth f] :
    (s.ker.comap s.ker.blowupToBase).IsRelativeEffectiveCartier (s.ker.blowupToBase ≫ f) := by
  have : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{u}) (Q := RingHom.Flat)
  have : Flat ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f) :=
    morphismProperty_exceptional_of_smooth s (f := f) (@Flat.{u}) hs
      (fun _ _ ↦ inferInstance)
  exact (Scheme.IdealSheafData.isRelativeEffectiveCartier_iff _ _).mpr
    ⟨s.ker.isEffectiveCartier_comap_blowupToBase, inferInstance⟩

/-- In relative dimension two, the exceptional divisor of a section blowup is locally over `S`
isomorphic to the projective line `ℙ¹_S`. -/
theorem exists_isPullback_exceptional_projectiveLine_of_comp_eq_id
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [SmoothOfRelativeDimension 2 f] (y : S) :
    ∃ (W : S.affineOpens)
      (p : projectiveLine Γ(S, W) ⟶ (s.ker.comap s.ker.blowupToBase).subscheme),
      y ∈ W.val ∧
        IsPullback p (projectiveLine Γ(S, W) ↘ Spec (.of Γ(S, W)))
          ((s.ker.comap s.ker.blowupToBase).subschemeι ≫ s.ker.blowupToBase ≫ f)
          W.property.fromSpec :=
  exists_isPullback_exceptional_projSymmetricAlgebra_of_comp_eq_id s hs y

end ExceptionalDivisor

section BaseChange

private lemma baseChangeHom_injective_on_pullback_chart {T : Scheme.{u}} (g : T ⟶ S)
    (W : S.affineOpens) (V : X.affineOpens) (e : V.val ≤ f ⁻¹ᵁ W.val)
    {W' : T.Opens} (hW' : IsAffineOpen W') (hW'W : W' ≤ g ⁻¹ᵁ W.val) {d : ℕ} :
    letI := (f.appLE W V e).hom.toAlgebra
    ∀ (φ : MvPolynomial (Fin d) Γ(S, W) →ₐ[Γ(S, W)] Γ(X, V)) (_ : φ.toRingHom.Etale),
      let U' := pullback.fst f g ⁻¹ᵁ V.val ⊓ pullback.snd f g ⁻¹ᵁ W'
      letI := ((pullback.fst f g).appLE V.val U' inf_le_left).hom.toAlgebra
      Function.Injective (reesAlgebra.baseChangeHom
        ((MvPolynomial.idealOfVars (Fin d) Γ(S, W)).map φ.toRingHom) Γ(pullback f g, U')) := by
  dsimp only
  intro φ hφ
  let U' := pullback.fst f g ⁻¹ᵁ V.val ⊓ pullback.snd f g ⁻¹ᵁ W'
  -- Sections on the fibre product of the affine opens form a pushout of rings.
  have hpush := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f g) hW'W e rfl).mp
    (isIso_pushoutSection_of_isAffineOpen _ hW'W e rfl W.property hW' V.property)
  let := (f.appLE W V e).hom.toAlgebra
  let := (g.appLE W.val W' hW'W).hom.toAlgebra
  let := ((pullback.snd f g).appLE W' U' inf_le_right).hom.toAlgebra
  let := ((pullback.fst f g).appLE V.val U' inf_le_left).hom.toAlgebra
  let := (((pullback.fst f g).appLE V.val U' inf_le_left).hom.comp
    (f.appLE W.val V.val e).hom).toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, V) Γ(pullback f g, U') := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, W) Γ(T, W') Γ(pullback f g, U') := .of_algebraMap_eq' (by
    simpa only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.appLE_eq_app]
      using congrArg CommRingCat.Hom.hom hpush.w)
  have hAB : Algebra.IsPushout Γ(S, W) Γ(T, W') Γ(X, V) Γ(pullback f g, U') :=
    CommRingCat.isPushout_iff_isPushout.mp (by simpa only
      [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.Hom.appLE_eq_app]
        using hpush.flip)
  exact reesAlgebra.baseChangeHom_injective_of_etale_mvPolynomial_pushout hAB φ hφ

/-- **Arbitrary base change for section blowups.** `Bl_s X ⟶ X` commutes with base change along
every morphism `g : T ⟶ S`, without any flatness assumption on `g`. -/
theorem isIso_blowupBaseChangeHom_ker_of_comp_eq_id {T : Scheme.{u}}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [Smooth f] (g : T ⟶ S) :
    IsIso (s.ker.blowupBaseChangeHom (pullback.fst f g)) := by
  refine s.ker.isIso_blowupBaseChangeHom_of_forall_exists (pullback.fst f g) fun p ↦ ?_
  by_cases hp : pullback.fst f g p ∈ s.ker.support
  · rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      s.isClosedEmbedding.isClosed_range.closure_eq] at hp
    obtain ⟨y, hy⟩ := hp
    obtain ⟨d, hchart⟩ := f.exists_isStandardSmoothOfRelativeDimension_of_smooth (s y)
    obtain ⟨W, V, hyW, hsyV, e, -, φ, hφ, hmap, -⟩ :=
      exists_affineOpen_etale_mvPolynomial_ker_eq s hs (d := d) hchart
    have hpW : pullback.snd f g p ∈ g ⁻¹ᵁ W.val := by
      rwa [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
        Scheme.Hom.comp_apply, ← hy, apply_section_apply s hs]
    obtain ⟨_, ⟨W', hW', rfl⟩, hpW', hW'W⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open hpW (g ⁻¹ᵁ W.val).isOpen
    let U' : (pullback f g).Opens := pullback.fst f g ⁻¹ᵁ V.val ⊓ pullback.snd f g ⁻¹ᵁ W'
    have : IsAffine W.val := W.property
    have : IsAffine W' := hW'
    have : IsAffine V.val := V.property
    have hU' : IsAffineOpen U' := .of_isIso
      (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f g) hW'W e rfl).isoPullback.hom
    refine ⟨V.val, V.property, U', hU', inf_le_left,
      ⟨by simpa [Scheme.Hom.mem_preimage, hy] using hsyV, hpW'⟩, ?_⟩
    rw [hmap]
    exact baseChangeHom_injective_on_pullback_chart g W V e hW' hW'W φ hφ
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUs⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hp s.ker.support.isClosed.isOpen_compl
    obtain ⟨_, ⟨U', hU', rfl⟩, hpU', hU'U⟩ :=
      (pullback f g).isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_preimage.mp hxU : p ∈ pullback.fst f g ⁻¹ᵁ U) (pullback.fst f g ⁻¹ᵁ U).isOpen
    let := ((pullback.fst f g).appLE U U' hU'U).hom.toAlgebra
    exact ⟨U, hU, U', hU', hU'U, hpU',
      ker_ideal_eq_top_of_disjoint_support s hU (Set.disjoint_left.mpr hUs) ▸
        reesAlgebra.baseChangeHom_injective_top _⟩

/-- The blowup of `X ×_S T` along the inverse image of the section is the base change of
`Bl_s X ⟶ X` along the projection `X ×_S T ⟶ X`. -/
theorem isPullback_blowupMap_ker_of_comp_eq_id {T : Scheme.{u}}
    (hs : s ≫ f = 𝟙 S) [IsClosedImmersion s] [Smooth f] (g : T ⟶ S) :
    IsPullback (s.ker.comap (pullback.fst f g)).blowupToBase
      (s.ker.blowupMap (pullback.fst f g)) (pullback.fst f g) s.ker.blowupToBase :=
  have := isIso_blowupBaseChangeHom_ker_of_comp_eq_id s hs g
  s.ker.isPullback_blowupMap_of_isIso (pullback.fst f g)

end BaseChange

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.SplitEpi

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom

/-- The blowup of `X ×_S T` along `(h.pullback g).section_` is the base change of
`Bl_{h.section_} X`. -/
theorem isPullback_blowupMap_ker_pullback_section {X S T : Scheme.{u}} {f : X ⟶ S}
    (h : SplitEpi f) [IsClosedImmersion h.section_] [Smooth f] (g : T ⟶ S) :
    IsPullback (h.pullback g).section_.ker.blowupToBase
      (h.section_.ker.blowupMapOfEq (h.ker_pullback_section g))
      (pullback.fst f g) h.section_.ker.blowupToBase :=
  have := isIso_blowupBaseChangeHom_ker_of_comp_eq_id h.section_ h.id g
  h.section_.ker.isPullback_blowupMapOfEq_of_isIso (h.ker_pullback_section g)

/-- Over `g : T ⟶ S`, the blowup of `X ×_S T` along `(h.pullback g).section_` is the base
change of `Bl_{h.section_} X ⟶ S`. -/
theorem isPullback_blowupToBase_comp_ker_pullback_section {X S T : Scheme.{u}} {f : X ⟶ S}
    (h : SplitEpi f) [IsClosedImmersion h.section_] [Smooth f] (g : T ⟶ S) :
    IsPullback ((h.pullback g).section_.ker.blowupToBase ≫ pullback.snd f g)
      (h.section_.ker.blowupMapOfEq (h.ker_pullback_section g))
      g (h.section_.ker.blowupToBase ≫ f) :=
  (h.isPullback_blowupMap_ker_pullback_section g).paste_horiz
    (IsPullback.of_hasPullback f g).flip

end CategoryTheory.SplitEpi

namespace TauCeti

open CategoryTheory Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Hom

/-- **Arbitrary base change for the zero-section blowup of affine space.** -/
theorem isIso_blowupBaseChangeHom_affineSpace_zeroSection {R T : Type u} [CommRing R] [CommRing T]
    (d : ℕ) (ψ : R →+* T) :
    IsIso
      (((MvPolynomial.aeval (R := R) (0 : Fin d → R)).specSplitEpi).section_.ker.blowupBaseChangeHom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))))
          (Spec.map (CommRingCat.ofHom ψ)))) := by
  let hA := (MvPolynomial.aeval (R := R) (0 : Fin d → R)).specSplitEpi
  have := (SmoothOfRelativeDimension.specMap_mvPolynomial R (Fin d)).smooth
  have : IsClosedImmersion hA.section_ := by
    rw [AlgHom.specSplitEpi_section]
    exact IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨MvPolynomial.C r, by simp⟩
  exact isIso_blowupBaseChangeHom_ker_of_comp_eq_id hA.section_ hA.id _

/-- **Dual-numbers non-flat base change check** along `Spec k ⟶ Spec (DualNumber k)`. -/
theorem isIso_blowupBaseChangeHom_affineSpace_zeroSection_dualNumber (k : Type u) [CommRing k] :
    let R : CommRingCat := .of (DualNumber k)
    IsIso (((MvPolynomial.aeval (R := R)
        (0 : Fin 2 → R)).specSplitEpi).section_.ker.blowupBaseChangeHom
      (pullback.fst
        (Spec.map (CommRingCat.ofHom (R := R) (S := MvPolynomial (Fin 2) R) (algebraMap _ _)))
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k : R →+* k))))) := by
  exact isIso_blowupBaseChangeHom_affineSpace_zeroSection (R := DualNumber k) (T := k) 2
    (TrivSqZeroExt.fstHom k k k)

end TauCeti
