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
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Spreading out elliptic curves along cofiltered limits

Let `S = lim Dⱼ` be the limit of a cofiltered diagram of schemes with affine transition maps, one
of whose members `Dᵢ₀` is quasi-compact and quasi-separated. Every elliptic curve `E` over `S` is
the base change of an elliptic curve over some member `Dᵢ`, by a cartesian square carrying the zero
section of `E` to that of the model
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_of_isLimit`).

The curve `E ⟶ S` is proper and smooth, hence of finite presentation, so it is the base change of a
finitely presented `p : Y ⟶ Dᵢ` (Stacks 01ZM), and its zero section comes from a section of `p` at a
later stage (Stacks 01ZC). The content is that `p` becomes an elliptic curve at a later stage, with
any given section as origin
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_nonempty_pointedWeierstrassAtlas_of_isLimit`).
This is deduced from the recognition of elliptic curves on fpqc covers, as follows.

* `E` has a Weierstrass equation `W` over an affine Zariski cover `q : Spec B ⟶ S`
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_projModel`). The cover is of
  finite presentation, flat and surjective, so it is the base change of a flat surjective
  finitely presented `r : T ⟶ Dⱼ` (Stacks 01ZM, 04AI).
* `Spec B` is the limit of the base changes `Tₖ` of `r`. The equation `W` is classified by a
  morphism `Spec B ⟶ Spec ℤ[a₁, a₂, a₃, a₄, a₆, Δ⁻¹]` to a scheme of finite presentation
  (`WeierstrassCurve.specializeElliptic`), which factors through some `Tₖ` (Stacks 01ZC). The
  base change of the universal elliptic curve along it is an elliptic curve over `Tₖ`.
* Over `Spec B`, this curve and the base change of `Y` are both the projective model of `W`, so
  they become isomorphic over a later `Tₗ` (Stacks 01ZM, 081E).
* `Tₗ` is an fpqc cover of `Dₗ` over which `Y` becomes an elliptic curve, so `Y` is one over `Dₗ`
  (`TauCeti.AlgebraicGeometry.nonempty_pointedWeierstrassAtlas_of_isFpqcCover`).

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_nonempty_pointedWeierstrassAtlas_of_isLimit`:
  a finitely presented model of an elliptic curve over the limit is an elliptic curve at a later
  stage, for every section.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isPullback_of_isLimit`: **elliptic curves
  spread out** to a finite stage.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, §8.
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

-- A model `p : Y ⟶ Dᵢ` of `f : X ⟶ lim D` base changes to a model over a later stage `Dⱼ`.
private theorem isPullback_pullback_lift {i j : I} (t : j ⟶ i) {X Y : Scheme.{u}}
    {f : X ⟶ c.pt} {p : Y ⟶ D.obj i} {g : X ⟶ Y} (H : IsPullback g f p (c.π.app i)) :
    ∃ g' : X ⟶ pullback p (D.map t), IsPullback g' f (pullback.snd p (D.map t)) (c.π.app j) ∧
      g' ≫ pullback.fst p (D.map t) = g := by
  have H' : IsPullback g f p (c.π.app j ≫ D.map t) := by rwa [c.w]
  exact ⟨_, H'.of_right' (.of_hasPullback p (D.map t)), IsPullback.lift_fst _ _ _ _⟩

/-- `ℤ[a₁, a₂, a₃, a₄, a₆, Δ⁻¹]`, the base of the universal elliptic Weierstrass curve, in
universe `u`. -/
private abbrev UnivRing : Type u := ULift.{u} WeierstrassCurve.Universal.EllipticRing

/-- The universal elliptic Weierstrass curve over `UnivRing`. -/
private noncomputable abbrev univCurve : WeierstrassCurve UnivRing.{u} :=
  WeierstrassCurve.Universal.ellipticCurve.map ULift.ringEquiv.symm.toRingHom

-- `ℤ[a₁, a₂, a₃, a₄, a₆, Δ⁻¹]` is a finitely presented `ℤ`-algebra.
private theorem locallyOfFinitePresentation_specULift :
    LocallyOfFinitePresentation (specULiftZIsTerminal.{u}.from (Spec (.of UnivRing.{u}))) := by
  let e₁ : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let e₂ : WeierstrassCurve.Universal.EllipticRing ≃+* UnivRing.{u} := ULift.ringEquiv.symm
  let φ : ULift.{u} ℤ →+* UnivRing.{u} :=
    (e₂ : WeierstrassCurve.Universal.EllipticRing →+* UnivRing.{u}).comp
      ((algebraMap ℤ WeierstrassCurve.Universal.EllipticRing).comp e₁)
  have h₀ : (algebraMap ℤ WeierstrassCurve.Universal.EllipticRing).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have h₁ : (e₁ : ULift.{u} ℤ →+* ℤ).FinitePresentation :=
    .of_surjective _ e₁.surjective (by rw [RingHom.ker_coe_equiv]; exact Submodule.fg_bot)
  have h₂ : (e₂ : WeierstrassCurve.Universal.EllipticRing →+* UnivRing.{u}).FinitePresentation :=
    .of_surjective _ e₂.surjective (by rw [RingHom.ker_coe_equiv]; exact Submodule.fg_bot)
  have hφ : φ.FinitePresentation := h₂.comp (h₀.comp h₁)
  rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from _) (Spec.map (CommRingCat.ofHom φ))]
  exact HasRingHomProperty.Spec_iff.mpr hφ

-- An elliptic curve over a quasi-compact quasi-separated scheme `S` is, over a flat surjective
-- finitely presented `q : Spec B ⟶ S`, the projective model of an elliptic Weierstrass curve.
private theorem exists_isPullback_projModel_of_quasiSeparatedSpace {S : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S] (E : EllipticCurveGeom S) :
    ∃ (B : Type u) (_ : CommRing B) (q : Spec (.of B) ⟶ S) (_ : LocallyOfFinitePresentation q)
      (_ : QuasiCompact q) (_ : QuasiSeparated q) (_ : Flat q) (_ : Surjective q)
      (W : WeierstrassCurve B) (_ : W.IsElliptic) (κ : W.projModel ⟶ E.carrier),
      IsPullback κ W.projModelOver E.structureMap q := by
  obtain ⟨B, _, q, W, κ, _, hq, _, hκ, -⟩ := E.exists_isPullback_projModel
  -- `q` is a local isomorphism, hence flat and locally of finite presentation.
  have : Flat q := by
    let P : MorphismProperty Scheme.{u} := @Flat
    have : P.IsMultiplicative := inferInstanceAs (MorphismProperty.IsMultiplicative @Flat)
    have : IsZariskiLocalAtSource P :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    exact IsLocalIso.le_of_isZariskiLocalAtSource P _ _ q hq
  have : LocallyOfFinitePresentation q := by
    let P : MorphismProperty Scheme.{u} := @LocallyOfFinitePresentation
    have : P.ContainsIdentities :=
      ⟨fun X ↦ inferInstanceAs (LocallyOfFinitePresentation (𝟙 X))⟩
    have : IsZariskiLocalAtSource P :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
    exact IsLocalIso.le_of_isZariskiLocalAtSource P _ _ q hq
  exact ⟨B, _, q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, W,
    inferInstance, κ, hκ⟩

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

-- A flat surjective finitely presented `q : V ⟶ lim D` is the base change of a flat surjective
-- finitely presented morphism to a stage.
private theorem exists_flat_surjective_isPullback (hc : IsLimit c) (i : I) {V : Scheme.{u}}
    (q : V ⟶ c.pt) [LocallyOfFinitePresentation q] [QuasiCompact q] [QuasiSeparated q] [Flat q]
    [Surjective q] :
    ∃ (j : I) (_ : j ⟶ i) (T : Scheme.{u}) (r : T ⟶ D.obj j) (_ : LocallyOfFinitePresentation r)
      (_ : QuasiCompact r) (_ : QuasiSeparated r) (_ : Flat r) (_ : Surjective r) (a : V ⟶ T),
      IsPullback a q r (c.π.app j) := by
  obtain ⟨j, tj, T, r, _, _, _, a, sq⟩ := hc.exists_isPullback_of_finitePresentation i q
  have hr : pullback.snd r (c.π.app j) = sq.isoPullback.inv ≫ q := by simp
  have : Flat (pullback.snd r (c.π.app j)) := by rw [hr]; infer_instance
  have : Surjective (pullback.snd r (c.π.app j)) := by rw [hr]; infer_instance
  -- Flatness and surjectivity hold at later stages (Stacks 04AI), and at a common one.
  obtain ⟨j₁, a₁, h₁⟩ := hc.exists_flat_pullback_snd r
  obtain ⟨j₂, a₂, h₂⟩ := hc.exists_surjective_pullback_snd r
  obtain ⟨k, t₁, t₂, ht⟩ := IsCofiltered.cospan a₁ a₂
  have : MorphismProperty.RespectsIso @Flat.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hf : Flat (pullback.snd r (D.map (t₁ ≫ a₁))) := by
    rw [D.map_comp]
    exact MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @Flat) _ _ _
      (inferInstanceAs (Flat (pullback.snd (pullback.snd r (D.map a₁)) (D.map t₁))))
  have hs : Surjective (pullback.snd r (D.map (t₁ ≫ a₁))) := by
    rw [ht, D.map_comp]
    exact MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @Surjective) _ _ _
      (inferInstanceAs (Surjective (pullback.snd (pullback.snd r (D.map a₂)) (D.map t₂))))
  obtain ⟨a', sq', -⟩ := isPullback_pullback_lift (t₁ ≫ a₁) sq
  exact ⟨k, t₁ ≫ a₁ ≫ tj, _, pullback.snd r (D.map (t₁ ≫ a₁)), inferInstance, inferInstance,
    inferInstance, hf, hs, a', sq'⟩

-- Every morphism from the limit to `Spec ℤ[a₁, …, a₆, Δ⁻¹]` factors through a stage
-- (Stacks 01ZC).
private theorem exists_π_app_comp_eq_univ (hc : IsLimit c) (x : c.pt ⟶ Spec (.of UnivRing.{u})) :
    ∃ (k : I) (b : D.obj k ⟶ Spec (.of UnivRing.{u})), c.π.app k ≫ b = x := by
  let τ : D ⟶ (Functor.const _).obj (Spec (.of (ULift.{u} ℤ))) :=
    { app _ := specULiftZIsTerminal.from _
      naturality _ _ _ := specULiftZIsTerminal.hom_ext _ _ }
  have := locallyOfFinitePresentation_specULift.{u}
  obtain ⟨k, b, hb, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D τ
    (specULiftZIsTerminal.from _) c hc x (by ext; exact specULiftZIsTerminal.hom_ext _ _)
  exact ⟨k, b, hb⟩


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
  -- A Weierstrass equation `W` of `E` over a cover `q : Spec B ⟶ S`, which is the base change of a
  -- flat surjective finitely presented `r : T ⟶ Dⱼ`.
  obtain ⟨B, _, q, _, _, _, _, _, W, _, κ, hκ⟩ :=
    E.exists_isPullback_projModel_of_quasiSeparatedSpace
  obtain ⟨j, tj, T, r, _, _, _, _, _, a, sq⟩ := exists_flat_surjective_isPullback hc i q
  -- The base changes `Tₖ = Dₖ ×_{Dⱼ} T` of `r` form a cofiltered diagram with limit `Spec B`.
  let D' := D.pullbackOver r
  let c' := c.pullbackOverOfIsPullback sq
  have hc' : IsLimit c' := hc.pullbackOverOfIsPullback sq
  -- The classifying morphism `ψ` of `W` factors through some `Tₖ`.
  let F := univCurve.{u}.toEllipticCurveGeom
  obtain ⟨ψ, m, hm⟩ := exists_isPullback_univCurve W
  obtain ⟨k, b, hb⟩ := exists_π_app_comp_eq_univ hc' ψ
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
`S` is an elliptic curve `E`, then for some `j ⟶ i` the base change of `p` to `Dⱼ` is an elliptic
curve with origin any of its sections: it has a pointed Weierstrass atlas for every section. -/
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
  obtain ⟨g₁, H₁, hg₁⟩ := isPullback_pullback_lift tj H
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
  obtain ⟨g₂, H₂, hg₂⟩ := isPullback_pullback_lift tk H₁
  refine ⟨k, tk ≫ tj ≫ ti, ⟨_, _, σ₂, hk σ₂ hσ₂⟩, g₂, H₂, ?_⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, hg₂, hσ₁, Category.assoc, pullback.lift_fst, ← Category.assoc,
      c.w tk]
  · rw [Category.assoc, H₂.w, E.zero_comp_assoc, Category.assoc, hσ₂, Category.comp_id]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
