/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.AffineCover
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.FpqcLocal
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocalIso

/-!
# Spreading out elliptic curves along cofiltered limits

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of schemes with affine transition maps, one
of whose members `Dᵢ₀` is quasi-compact and quasi-separated. Every elliptic curve `E` over `S` is
the base change of an elliptic curve over some member `Dᵢ`, by a cartesian square carrying the zero
section of `E` to that of the model
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_of_isLimit`).

The curve `E ⟶ S` is proper and smooth, hence of finite presentation, so it is the base change of a
finitely presented `p : Y ⟶ Dᵢ` (Stacks 01ZM), and its zero section comes from a section of `p` at a
later stage (Stacks 01ZC). The content is that, for some `j ⟶ i`, every section of the base change
of `p` to `Dⱼ` makes it an elliptic curve with that section as origin: it has a pointed Weierstrass
atlas
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_nonempty_pointedWeierstrassAtlas_of_isLimit`).
This is deduced from the recognition of elliptic curves on fpqc covers, as follows.

* `E` has a Weierstrass equation `W` over an affine Zariski cover `q : Spec B ⟶ S`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_projModel`). The cover is a
  surjective local isomorphism, hence flat and of finite presentation, so it is the base change of
  a flat surjective finitely presented `r : T ⟶ Dⱼ`
  (`CategoryTheory.Limits.IsLimit.exists_flat_surjective_isPullback`: Stacks 01ZM, Stacks 04AI for
  flatness, and EGA IV₃, Théorème 8.10.5 (vi) for surjectivity).
* `Spec B` is the limit of the base changes `Tₖ` of `r`. The equation `W` is classified by a
  morphism `Spec B ⟶ Spec ℤ[a₁, a₂, a₃, a₄, a₆, Δ⁻¹]` to a scheme of finite presentation
  (`WeierstrassCurve.specializeElliptic`), which factors through some `Tₖ` (Stacks 01ZC,
  `CategoryTheory.Limits.IsLimit.exists_π_app_comp_eq_of_locallyOfFinitePresentation_terminal_from`).
  The base change of the universal elliptic curve along it is an elliptic curve over `Tₖ`.
* Over `Spec B`, this curve and the base change of `Y` are both the projective model of `W`, so
  they become isomorphic over a later `Tₗ` (Stacks 01ZM, 081E).
* `Tₗ` is an fpqc cover of `Dₗ` over which `Y` becomes an elliptic curve, so `Y` is one over `Dₗ`
  (`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_isFpqcCover`).

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_nonempty_pointedWeierstrassAtlas_of_isLimit`:
  for a finitely presented model of an elliptic curve over the limit, every section of its base
  change to some later stage makes that base change an elliptic curve with the section as origin.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_of_isLimit`: **elliptic curves
  spread out** to a finite stage.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8, in particular
  Théorème 8.10.5 (vi).
* The Stacks Project, Lemmas 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  32.8.7 ([Tag 04AI](https://stacks.math.columbia.edu/tag/04AI)) and
  32.8.11 ([Tag 081E](https://stacks.math.columbia.edu/tag/081E)), and
  [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {c : Cone D}

/-- `ℤ[a₁, a₂, a₃, a₄, a₆, Δ⁻¹]`, the base of the universal elliptic Weierstrass curve, in
universe `u`. -/
private abbrev UnivRing : Type u := ULift.{u} WeierstrassCurve.Universal.EllipticRing

/-- The universal elliptic Weierstrass curve over `UnivRing`. -/
private noncomputable abbrev univCurve : WeierstrassCurve UnivRing.{u} :=
  WeierstrassCurve.Universal.ellipticCurve.map ULift.ringEquiv.symm.toRingHom

-- The projective model of an elliptic Weierstrass curve `W` over `B` is the base change of the
-- universal elliptic curve along the morphism `Spec B ⟶ Spec ℤ[a₁, …, a₆, Δ⁻¹]` classifying `W`.
private theorem exists_isPullback_univCurve {B : Type u} [CommRing B] (W : WeierstrassCurve B)
    [W.IsElliptic] :
    ∃ (ψ : Spec (.of B) ⟶ Spec (.of UnivRing.{u}))
      (m : W.projModel ⟶ univCurve.{u}.toEllipticCurveGeom.carrier),
      IsPullback m W.projModelOver univCurve.toEllipticCurveGeom.structureMap ψ := by
  let φ : UnivRing.{u} →+* B := W.specializeElliptic.comp ULift.ringEquiv.toRingHom
  have hφ : (1 : WeierstrassCurve.VariableChange B) • univCurve.map φ = W := by
    rw [one_smul, WeierstrassCurve.map_map, RingHom.comp_assoc,
      RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id,
      WeierstrassCurve.map_specializeElliptic]
  have hF : IsPullback univCurve.toEllipticCurveGeomIso.inv univCurve.projModelOver
      univCurve.toEllipticCurveGeom.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, Category.comp_id,
        WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]⟩
  exact ⟨_, _, by simpa only [Category.comp_id] using
    (WeierstrassCurve.isPullback_projModelHom φ 1 hφ).paste_horiz hF⟩

-- Let `r : T ⟶ Dⱼ`, with base changes `Tₖ = Dₖ ×_{Dⱼ} T`, and let `t : l ⟶ k` over `j`. If the
-- base change of `p : Y ⟶ Dᵢ` along `Tₖ ⟶ T ⟶ Dⱼ ⟶ Dᵢ` and the base change of an elliptic curve
-- `E₀` along `b : Tₖ ⟶ U` become isomorphic over `Tₗ`, then over `Tₗ ⟶ D_L` the base change of `Y`
-- to `D_L` is the base change of `E₀` along `Tₗ ⟶ Tₖ ⟶ U`.
private theorem exists_isPullback_baseChange_of_iso {i j : I} (tj : j ⟶ i) {Y T U : Scheme.{u}}
    (p : Y ⟶ D.obj i) (r : T ⟶ D.obj j) (E₀ : EllipticCurveGeom U) {k l : Over j} (t : l ⟶ k)
    (b : (D.pullbackOver r).obj k ⟶ U)
    (e : pullback ((D.pullbackOver r).map t)
        (pullback.snd p (pullback.snd (D.map k.hom) r ≫ r ≫ D.map tj)) ≅
      pullback ((D.pullbackOver r).map t) (pullback.snd E₀.structureMap b))
    (he : e.hom ≫ pullback.fst _ _ = pullback.fst _ _) :
    ∃ h : (E₀.baseChange ((D.pullbackOver r).map t ≫ b)).carrier ⟶ pullback p (D.map (l.hom ≫ tj)),
      IsPullback h (E₀.baseChange ((D.pullbackOver r).map t ≫ b)).structureMap
        (pullback.snd p (D.map (l.hom ≫ tj))) (pullback.fst (D.map l.hom) r) := by
  let D' := D.pullbackOver r
  let rk : D'.obj k ⟶ D.obj i := pullback.snd _ _ ≫ r ≫ D.map tj
  -- Both the base change of `E₀` and the target of `e` are base changes of `E₀` along `Tₗ ⟶ U`.
  have hA := E₀.isPullback_baseChange (D'.map t ≫ b)
  have hB := (IsPullback.of_hasPullback (D'.map t)
    (pullback.snd E₀.structureMap b)).flip.paste_horiz (.of_hasPullback E₀.structureMap b)
  -- The source of `e` is the base change of `Y` along `Tₗ ⟶ D_L ⟶ Dᵢ`.
  have hC := (IsPullback.of_hasPullback (D'.map t) (pullback.snd p rk)).flip.paste_horiz
    (.of_hasPullback p rk)
  have hrc : D'.map t ≫ rk = pullback.fst (D.map l.hom) r ≫ D.map (l.hom ≫ tj) := by
    simp only [rk, D', Functor.pullbackOver_map_snd_assoc, pullback.condition_assoc, D.map_comp]
  rw [hrc] at hC
  have hC' := hC.of_right' (.of_hasPullback p (D.map (l.hom ≫ tj)))
  let ε := hA.isoIsPullback _ _ hB ≪≫ e.symm
  have hε : ε.hom ≫ pullback.fst (D'.map t) (pullback.snd p rk) =
      (E₀.baseChange (D'.map t ≫ b)).structureMap := by
    have he' : e.inv ≫ pullback.fst (D'.map t) (pullback.snd p rk) =
        pullback.fst (D'.map t) (pullback.snd E₀.structureMap b) := by
      rw [← he, e.inv_hom_id_assoc]
    simp only [ε, Iso.trans_hom, Iso.symm_hom, Category.assoc, he',
      IsPullback.isoIsPullback_hom_snd]
  have hε' : IsPullback ε.hom (E₀.baseChange (D'.map t ≫ b)).structureMap
      (pullback.fst (D'.map t) (pullback.snd p rk)) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [hε, Category.comp_id]⟩
  exact ⟨_, by simpa only [Category.id_comp] using hε'.paste_horiz hC'⟩

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

section AllStages

variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

-- A finitely presented model `p` of an elliptic curve over the limit becomes, at a later stage
-- `Dⱼ`, the base change of an elliptic curve along an fpqc cover of `Dⱼ`.
private theorem exists_isFpqcCover_isPullback (hc : IsLimit c) {i : I} {Y : Scheme.{u}}
    (p : Y ⟶ D.obj i) [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    (E : EllipticCurveGeom c.pt) {g : E.carrier ⟶ Y}
    (H : IsPullback g E.structureMap p (c.π.app i)) :
    ∃ (j : I) (t : j ⟶ i) (T : Scheme.{u}) (r : T ⟶ D.obj j) (_ : IsFpqcCover r)
      (E' : EllipticCurveGeom T) (h : E'.carrier ⟶ pullback p (D.map t)),
      IsPullback h E'.structureMap (pullback.snd p (D.map t)) r := by
  have : CompactSpace c.pt := Scheme.compactSpace_of_isLimit D c hc
  have : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app i)
  -- A Weierstrass equation `W` of `E` over a cover `q : Spec B ⟶ S`, a surjective local
  -- isomorphism, which is the base change of a flat surjective finitely presented `r : T ⟶ Dⱼ`.
  obtain ⟨B, _, q, W, κ, _, _, _, hκ, -⟩ := E.exists_isPullback_projModel
  obtain ⟨j, tj, T, r, _, _, _, _, _, a, sq⟩ := hc.exists_flat_surjective_isPullback i q
  -- The base changes `Tₖ = Dₖ ×_{Dⱼ} T` of `r` form a cofiltered diagram with limit `Spec B`.
  let D' := D.pullbackOver r
  let c' := c.pullbackOverOfIsPullback sq
  have hc' : IsLimit c' := hc.pullbackOverOfIsPullback sq
  -- The classifying morphism `ψ` of `W` factors through some `Tₖ`.
  let F := univCurve.{u}.toEllipticCurveGeom
  obtain ⟨ψ, m, hm⟩ := exists_isPullback_univCurve W
  have : LocallyOfFinitePresentation (terminal.from (Spec (.of UnivRing.{u}))) :=
    CommRingCat.locallyOfFinitePresentation_terminal_from_Spec_ulift
  obtain ⟨k, -, b, hb⟩ :=
    hc'.exists_π_app_comp_eq_of_locallyOfFinitePresentation_terminal_from (Over.mk (𝟙 j)) ψ
  -- Over `Tₖ`, the base change of `Y` and the base change of `F` along `b` have isomorphic base
  -- changes to `Spec B`: both are the projective model of `W`.
  let rk : D'.obj k ⟶ D.obj i := pullback.snd _ _ ≫ r ≫ D.map tj
  have hrk : c'.π.app k ≫ rk = q ≫ c.π.app i := by
    rw [← Category.assoc (c'.π.app k), Cone.pullbackOverOfIsPullback_π_app_snd, sq.w_assoc,
      c.w tj]
  have s₁ : IsPullback (κ ≫ g) W.projModelOver p (c'.π.app k ≫ rk) := by
    rw [hrk]; exact hκ.paste_horiz H
  have s₂ : IsPullback m W.projModelOver F.structureMap (c'.π.app k ≫ b) := by rwa [hb]
  have t₁ := s₁.of_right' (.of_hasPullback p rk)
  have t₂ := s₂.of_right' (.of_hasPullback F.structureMap b)
  let e₀ := t₁.flip.isoPullback.symm ≪≫ t₂.flip.isoPullback
  have := SmoothOfRelativeDimension.smooth 1 F.structureMap
  -- The isomorphism descends to a later stage `Tₗ` (Stacks 01ZM, 081E), and `Tₗ ⟶ D_L` is an
  -- fpqc cover over which the base change of `Y` is that of `F`.
  obtain ⟨l, t, e, he, -⟩ := hc'.exists_iso_pullback_of_iso e₀ (by simp [e₀])
  obtain ⟨h, hh⟩ := exists_isPullback_baseChange_of_iso tj p r F t b e he
  exact ⟨l.left, l.hom ≫ tj, _, pullback.fst (D.map l.hom) r, inferInstance, _, h, hh⟩

end AllStages

/-- **Being an elliptic curve spreads out.** Let `S = lim Dⱼ` be a cofiltered limit of schemes with
affine transition maps, and let `p : Y ⟶ Dᵢ` be quasi-compact, quasi-separated and locally of
finite presentation over a quasi-compact quasi-separated member `Dᵢ`. If the base change of `p` to
`S` is an elliptic curve `E`, then for some `j ⟶ i`, every section of the base change of `p` to
`Dⱼ` makes it an elliptic curve with that section as origin: it has a pointed Weierstrass atlas.
This does not provide a section; one comes from the zero section of `E` at a later stage
(Stacks 01ZC), as in `exists_isPullback_of_isLimit`. -/
theorem exists_nonempty_pointedWeierstrassAtlas_of_isLimit (E : EllipticCurveGeom c.pt)
    (hc : IsLimit c) {i : I} [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    {Y : Scheme.{u}} (p : Y ⟶ D.obj i) [QuasiCompact p] [QuasiSeparated p]
    [LocallyOfFinitePresentation p] {g : E.carrier ⟶ Y}
    (H : IsPullback g E.structureMap p (c.π.app i)) :
    ∃ (j : I) (t : j ⟶ i), ∀ s : D.obj j ⟶ pullback p (D.map t),
      s ≫ pullback.snd p (D.map t) = 𝟙 _ →
        Nonempty (PointedWeierstrassAtlas (pullback.snd p (D.map t)) s) := by
  -- Restrict to the members over `Dᵢ`, which are quasi-compact and quasi-separated.
  have hc' : IsLimit (c.whisker (Over.forget i)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  obtain ⟨j, t, T, r, _, E', h, H'⟩ :=
    exists_isFpqcCover_isPullback hc' (i := Over.mk (𝟙 i)) p E H
  exact ⟨j.left, t.left, fun s hs ↦ nonempty_pointedWeierstrassAtlas_of_isFpqcCover hs E' H'⟩

/-- **Elliptic curves spread out to a finite stage of a limit.** Let `S = lim Dⱼ` be a cofiltered
limit of schemes with affine transition maps, one of whose members `Dᵢ₀` is quasi-compact and
quasi-separated. Every elliptic curve `E` over `S` is, for some `i ⟶ i₀`, the base change of an
elliptic curve `E'` over `Dᵢ`: there is a cartesian square from `E` to `E'` over `S ⟶ Dᵢ`, which
carries the zero section of `E` to that of `E'`. -/
theorem exists_isPullback_of_isLimit (E : EllipticCurveGeom c.pt) (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)] :
    ∃ (i : I) (_ : i ⟶ i₀) (E' : EllipticCurveGeom (D.obj i)) (g : E.carrier ⟶ E'.carrier),
      IsPullback g E.structureMap E'.structureMap (c.π.app i) ∧
        E.zero ≫ g = c.π.app i ≫ E'.zero := by
  have := SmoothOfRelativeDimension.smooth 1 E.structureMap
  -- A finitely presented model `p : Y ⟶ Dᵢ` of `E` (Stacks 01ZM).
  obtain ⟨i, ti, Y, p, _, _, _, g, H⟩ :=
    hc.exists_isPullback_of_finitePresentation i₀ E.structureMap
  have : CompactSpace (D.obj i) := QuasiCompact.compactSpace_of_compactSpace (D.map ti)
  have : QuasiSeparatedSpace (D.obj i) := quasiSeparatedSpace_of_quasiSeparated (D.map ti)
  -- The morphism `E.zero ≫ g : S ⟶ Y` over `Dᵢ` factors through a stage `Dⱼ` (Stacks 01ZC); after
  -- base change to `Dⱼ`, it is a section of the model.
  obtain ⟨j, tj, s, hs, hsp⟩ := hc.exists_π_app_comp_eq_of_locallyOfFinitePresentation p
    (E.zero ≫ g) (by rw [Category.assoc, H.w, E.zero_comp_assoc])
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map tj)
  have : QuasiSeparatedSpace (D.obj j) := quasiSeparatedSpace_of_quasiSeparated (D.map tj)
  obtain ⟨g₁, H₁, hg₁⟩ := c.exists_isPullback_pullback_snd tj H
  let σ₁ : D.obj j ⟶ pullback p (D.map tj) := pullback.lift s (𝟙 _) (by rw [hsp, Category.id_comp])
  have hσ₁ : E.zero ≫ g₁ = c.π.app j ≫ σ₁ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hg₁, Category.assoc, pullback.lift_fst, hs]
    · rw [Category.assoc, H₁.w, E.zero_comp_assoc, Category.assoc, pullback.lift_snd,
        Category.comp_id]
  -- The model is an elliptic curve at a later stage `Dₖ`, with the base change of `σ₁` as origin.
  obtain ⟨k, tk, hk⟩ := E.exists_nonempty_pointedWeierstrassAtlas_of_isLimit hc
    (pullback.snd p (D.map tj)) H₁
  let σ₂ : D.obj k ⟶ pullback (pullback.snd p (D.map tj)) (D.map tk) :=
    pullback.lift (D.map tk ≫ σ₁) (𝟙 _) (by simp [σ₁])
  have hσ₂ : σ₂ ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨g₂, H₂, hg₂⟩ := c.exists_isPullback_pullback_snd tk H₁
  refine ⟨k, tk ≫ tj ≫ ti, ⟨_, _, σ₂, hk σ₂ hσ₂⟩, g₂, H₂, ?_⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, hg₂, hσ₁, Category.assoc, pullback.lift_fst, ← Category.assoc,
      c.w tk]
  · rw [Category.assoc, H₂.w, E.zero_comp_assoc, Category.assoc, hσ₂, Category.comp_id]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
