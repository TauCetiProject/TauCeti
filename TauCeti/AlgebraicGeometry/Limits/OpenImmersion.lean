/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Open immersions of finitely presented schemes descend along cofiltered limits

Let `D : I ⥤ Scheme` be a cofiltered diagram with limit `S = lim Dⱼ` and affine transition maps
into `Dᵢ`. Let `g : X ⟶ Y` be a quasi-compact locally finitely presented morphism of schemes
over `Dᵢ` with `X` quasi-compact. If the base change `g_S` of `g` to `S` is an
open immersion, then so is the base change of `g` to some `Dⱼ` (Stacks, Lemma 32.8.12 (0EUU)).

The image of `g_S` is a quasi-compact open of `S ×_{Dᵢ} Y`, which is the limit of the base changes
`Dₗ ×_{Dᵢ} Y`. Quasi-compact opens of such a limit come from a member (Stacks, Tag 01Z4,
Mathlib's `AlgebraicGeometry.exists_preimage_eq`), so the image is the preimage of a
quasi-compact open `V ⊆ Dₗ ×_{Dᵢ} Y`; after enlarging `l`, the base change of `g` to `Dₗ` lands
in `V` (Mathlib's `AlgebraicGeometry.exists_map_eq_top`). The quasi-compact corestriction to
`V` becomes an isomorphism over the limit, hence is an isomorphism at a later stage by
`CategoryTheory.Limits.IsLimit.exists_isIso_pullbackMap` (Stacks, Lemma 32.8.11 (081E)), and
the base change of `g` is this isomorphism followed by the inclusion of `V`.

For descent of a prescribed open immersion, suppose `X` and `Y` are quasi-separated schemes
locally of finite presentation over `Dᵢ` and `X` is quasi-compact. At each `j ⟶ i`, transitions
into `Dⱼ` are affine, so inheritance gives the hypothesis of
`CategoryTheory.Limits.IsLimit.exists_pullbackMap_comp_eq_with_property` for open
immersions (Stacks, Lemmas 32.10.1 (01ZM) and 32.8.12 (0EUU)).

## Main declarations

* `CategoryTheory.Limits.IsLimit.exists_isOpenImmersion_pullbackMap`: a quasi-compact locally
  finitely presented morphism over `Dᵢ` with quasi-compact source that becomes an open immersion
  over the limit is an open immersion over some `Dⱼ`.
* `CategoryTheory.Limits.IsLimit.exists_isOpenImmersion_pullbackMap_comp_eq`: an open immersion
  over `S` between the base changes of `X` and `Y`, quasi-separated schemes locally of finite
  presentation over `Dᵢ` with `X` quasi-compact, is the base change of an open immersion over
  some `Dⱼ`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D} (hc : IsLimit c)

include hc in
/-- The case of `exists_isOpenImmersion_pullbackMap` in which some quasi-compact open `V` of `Y`
contains the image of `g`, and its preimage in `S ×_{Dᵢ} Y` lies in the image of the base change
of `g` to `S`. -/
private lemma exists_isOpenImmersion_pullbackMap_of_le_opensRange {i : I}
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    (g : X ⟶ Y) (hg : g ≫ q = p) [QuasiCompact g] [LocallyOfFinitePresentation g]
    [IsOpenImmersion
      (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]))]
    (V : Y.Opens) (hVc : IsCompact (V : Set Y)) (hgV : g ⁻¹ᵁ V = ⊤)
    (hV : pullback.snd (c.π.app i) q ⁻¹ᵁ V ≤
      (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) _ _).opensRange) :
    ∃ (j : I) (hji : j ⟶ i), IsOpenImmersion
      (pullback.map (D.map hji) p (D.map hji) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hVc
  -- `g` factors as `ψ : X ⟶ V` followed by the inclusion of `V`.
  let ψ : X ⟶ V := IsOpenImmersion.lift V.ι g (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hgV.ge trivial)
  have hψ : ψ ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hψq : ψ ≫ V.ι ≫ q = p := by rw [reassoc_of% hψ, hg]
  -- Over every base, the base change of `g` is that of `ψ` followed by that of `V.ι`, which is an
  -- open immersion.
  have fac {T : Scheme.{u}} (t : T ⟶ D.obj i) :
      pullback.map t p t (V.ι ≫ q) (𝟙 _) ψ (𝟙 _) (by simp) (by simp [hψq]) ≫
        pullback.map t (V.ι ≫ q) t q (𝟙 _) V.ι (𝟙 _) (by simp) (by simp) =
      pullback.map t p t q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]) := by
    apply pullback.hom_ext <;> simp [hψ]
  have hι {T : Scheme.{u}} (t : T ⟶ D.obj i) :
      IsOpenImmersion (pullback.map t (V.ι ≫ q) t q (𝟙 _) V.ι (𝟙 _) (by simp) (by simp)) :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (inferInstanceAs (IsOpenImmersion (𝟙 T))) inferInstance (by simp) rfl
  -- Over the limit, the base change `Ψ` of `ψ` is an open immersion, and it is surjective since
  -- the image of the base change of `g` contains the preimage of `V`.
  let Ψ := pullback.map (c.π.app i) p (c.π.app i) (V.ι ≫ q) (𝟙 _) ψ (𝟙 _) (by simp)
    (by simp [hψq])
  let ι := pullback.map (c.π.app i) (V.ι ≫ q) (c.π.app i) q (𝟙 _) V.ι (𝟙 _) (by simp) (by simp)
  have := hι (c.π.app i)
  have : IsOpenImmersion (Ψ ≫ ι) := by rw [fac]; infer_instance
  have : IsOpenImmersion Ψ := .of_comp _ ι
  have : IsIso Ψ := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨fun z ↦ ?_⟩⟩
    obtain ⟨x, hx⟩ := hV (show ι z ∈ pullback.snd (c.π.app i) q ⁻¹ᵁ V by
      rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.lift_snd,
        Scheme.Hom.comp_apply]
      exact (pullback.snd (c.π.app i) (V.ι ≫ q) z).property)
    refine ⟨x, ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, fac]
    exact hx
  -- Hence some finite-stage base change of `ψ` is an isomorphism, and that of `g` is the
  -- composite of this isomorphism with the open immersion base changed from `V.ι`.
  have : QuasiCompact (ψ ≫ V.ι) := hψ ▸ inferInstance
  have := QuasiCompact.of_comp ψ V.ι
  have : LocallyOfFinitePresentation (ψ ≫ V.ι) := hψ ▸ inferInstance
  have : LocallyOfFinitePresentation ψ := locallyOfFinitePresentation_of_comp ψ V.ι
  obtain ⟨j, hji, hj⟩ := hc.exists_isIso_pullbackMap ψ hψq
  refine ⟨j, hji, ?_⟩
  have := hι (D.map hji)
  rw [← fac]
  infer_instance

include hc in
/-- If the base change of `g` to the limit is an open immersion, its image is the preimage of a
quasi-compact open `V` of the base change of `Y` to some `Dₗ` over `Dᵢ` which contains the image
of the base change of `g` to `Dₗ`. -/
private lemma exists_opens_preimage_eq_opensRange {i : I}
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i} [CompactSpace X] (g : X ⟶ Y)
    (hg : g ≫ q = p)
    [IsOpenImmersion
      (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]))] :
    ∃ (l : Over i) (V : (pullback (D.map l.hom) q).Opens),
      IsCompact (V : Set ↑(pullback (D.map l.hom) q)) ∧
      pullback.map (D.map l.hom) p (D.map l.hom) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]) ⁻¹ᵁ V =
        ⊤ ∧
      pullback.map (c.π.app i) q (D.map l.hom) q (c.π.app l.left) (𝟙 _) (𝟙 _) (by simp)
          (by simp) ⁻¹ᵁ V =
        (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) _ _).opensRange := by
  let φ := pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  let φB (j : Over i) : (D.pullbackOver p).obj j ⟶ (D.pullbackOver q).obj j :=
    pullback.map (D.map j.hom) p (D.map j.hom) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  have π_φB (j : Over i) :
      (c.pullbackOver p).π.app j ≫ φB j = φ ≫ (c.pullbackOver q).π.app j := by
    apply pullback.hom_ext <;> simp [φB, φ]
  have map_φB {j k : Over i} (f : j ⟶ k) :
      (D.pullbackOver p).map f ≫ φB k = φB j ≫ (D.pullbackOver q).map f := by
    apply pullback.hom_ext <;> simp [φB]
  -- The base changes of `X` are quasi-compact, since the projections to `X` are affine.
  have := isAffineHom_π_app D c hc i
  have : CompactSpace ↑(pullback (c.π.app i) p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (c.π.app i) p)
  have (j : Over i) : CompactSpace ((D.pullbackOver p).obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) p)
  -- The image of `φ` is a quasi-compact open of the limit of the base changes of `Y`, hence the
  -- preimage of a quasi-compact open `V` of some member.
  obtain ⟨k, V, hVc, hVφ⟩ := exists_preimage_eq _ _ (hc.pullbackOver q) φ.opensRange
    (isCompact_range φ.continuous)
  -- The preimage of `V` in the corresponding member for `X` pulls back to everything in the
  -- limit, so it is everything at some later member.
  obtain ⟨l, f, hl⟩ := exists_map_eq_top _ _ (hc.pullbackOver p) (φB k ⁻¹ᵁ V) (by
    rw [← Scheme.Hom.comp_preimage, π_φB, Scheme.Hom.comp_preimage, hVφ]
    exact φ.preimage_opensRange)
  refine ⟨l, (D.pullbackOver q).map f ⁻¹ᵁ V, ?_, ?_, ?_⟩
  · exact QuasiCompact.isCompact_preimage _ V.isOpen hVc
  · rw [← Scheme.Hom.comp_preimage, ← map_φB, Scheme.Hom.comp_preimage, hl]
  · rw [← Scheme.Hom.comp_preimage, ← hVφ]
    exact congrArg (· ⁻¹ᵁ V) ((c.pullbackOver q).w f)

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] in
/-- The comparison isomorphisms identify the image on the iterated pullback with that over `S`. -/
private lemma preimage_eq_opensRange_of_pullbackOverIso {i j : I} (f : j ⟶ i)
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    {φ : pullback (c.π.app i) p ⟶ pullback (c.π.app i) q} [IsOpenImmersion φ]
    {ψ : pullback (c.π.app j) (pullback.fst (D.map f) p) ⟶
      pullback (c.π.app j) (pullback.fst (D.map f) q)} [IsOpenImmersion ψ]
    (hψ : ψ = (c.pullbackOverIso f p).hom ≫ φ ≫ (c.pullbackOverIso f q).inv)
    {V : (pullback (D.map f) q).Opens}
    (hV : pullback.map (c.π.app i) q (D.map f) q (c.π.app j) (𝟙 _) (𝟙 _)
        (by simp) (by simp) ⁻¹ᵁ V = φ.opensRange) :
    pullback.snd (c.π.app j) (pullback.fst (D.map f) q) ⁻¹ᵁ V = ψ.opensRange := by
  subst ψ
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Scheme.Hom.inv_image,
    ← c.pullbackOverIso_hom_pullbackMap f q, Scheme.Hom.comp_preimage, hV]

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] in
include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps into `Dᵢ`, and
`g : X ⟶ Y` a quasi-compact locally finitely presented morphism of schemes over `Dᵢ` with
quasi-compact source. If the base change of `g` to `S` is an open immersion, then so is its
base change to some `Dⱼ`. The members of the base diagram need not be quasi-compact or
quasi-separated. Stacks, Lemma 32.8.12 (0EUU). -/
theorem exists_isOpenImmersion_pullbackMap [IsCofilteredOrEmpty I]
    {i : I} [∀ {j : I} (f : j ⟶ i), IsAffineHom (D.map f)]
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [CompactSpace X] (g : X ⟶ Y) (hg : g ≫ q = p) [QuasiCompact g]
    [LocallyOfFinitePresentation g]
    [h : IsOpenImmersion
      (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]))] :
    ∃ (j : I) (hji : j ⟶ i), IsOpenImmersion
      (pullback.map (D.map hji) p (D.map hji) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) := by
  -- The image of the base change `φ` of `g` to the limit descends to an open `V` at some `Dₗ`.
  -- In Over i every transition is affine. The leg at the identity is the original leg at i,
  -- and the transition l'.hom there is sent to D.map l'.hom.left.
  have hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have hopen := hc'.exists_opens_preimage_eq_opensRange (i := Over.mk (𝟙 i)) (p := p) (q := q)
  obtain ⟨l', V, hVc, hgV, hVφ⟩ := @hopen g hg h
  let l : Over i := Over.mk l'.hom.left
  let φ := pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  let gl := pullback.map (D.map l.hom) p (D.map l.hom) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])
  have hgl : gl ≫ pullback.fst _ _ = pullback.fst _ _ := by simp [gl]
  -- Quasi-compactness and local finite presentation pass to the base change.
  have : QuasiCompact gl :=
    MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance (by simp) hg.symm
  have : LocallyOfFinitePresentation gl :=
    MorphismProperty.pullbackMap (P := @LocallyOfFinitePresentation)
      (inferInstanceAs (LocallyOfFinitePresentation (𝟙 _))) ‹_› (by simp) hg.symm
  -- Compare the base change of gl to the limit with φ.
  have hcompat :
      pullback.map (c.π.app i) p (D.map l.hom) p (c.π.app l.left) (𝟙 _) (𝟙 _)
          (by simp) (by simp) ≫ gl =
        φ ≫ pullback.map (c.π.app i) q (D.map l.hom) q (c.π.app l.left) (𝟙 _) (𝟙 _)
          (by simp) (by simp) := by
    apply pullback.hom_ext <;> simp [gl, φ]
  have hφ := c.pullbackMap_eq_of_pullbackMap_comp_eq l.hom (a := φ) (by simp [φ]) hgl hcompat
  have hglS := (MorphismProperty.pullbackMap_iff_of_pullbackMap_comp_eq @IsOpenImmersion l.hom
    (a := φ) (by simp [φ]) hgl hcompat).mpr h
  have hstage := hc'.exists_isOpenImmersion_pullbackMap_of_le_opensRange (i := l)
    (p := pullback.fst (D.map l.hom) p) (q := pullback.fst (D.map l.hom) q)
  -- Identify the leg at l with the leg at l.left and the transitions with D.map t.left.
  dsimp only [Functor.comp_obj, Over.forget_obj, Functor.comp_map, Over.forget_map,
    Cone.whisker_π, Functor.whiskerLeft_app, Functor.const_obj_obj, Cone.whisker_pt] at hstage
  have hRange := preimage_eq_opensRange_of_pullbackOverIso l.hom hφ hVφ
  obtain ⟨j, t, hj⟩ := @hstage gl hgl inferInstance inferInstance hglS V hVc hgV hRange.le
  -- Transport the open immersion at `Dⱼ ×_{Dₗ} (Dₗ ×_{Dᵢ} -)` back to `Dⱼ ×_{Dᵢ} -`.
  refine ⟨j.left, t.left ≫ l.hom, ?_⟩
  have key (w : D.obj j.left ⟶ D.obj i) (hw : D.map t.left ≫ D.map l.hom = w) :
      IsOpenImmersion (pullback.map w p w q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) := by
    subst hw
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion)
      (pullbackRightPullbackFstIso (D.map l.hom) p (D.map t.left)).hom,
      ← pullbackRightPullbackFstIso_hom_naturality p q (D.map l.hom) (D.map t.left) g hg,
      MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)]
    exact hj
  exact key _ (D.map_comp t.left l.hom).symm

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] in
include hc in
/-- Let `S = lim Dⱼ` be a cofiltered limit with affine transition maps into `Dᵢ`. Let `X` and
`Y` be quasi-separated schemes locally of finite presentation over `Dᵢ`, with `X` quasi-compact.
Every open immersion `S ×_{Dᵢ} X ⟶ S ×_{Dᵢ} Y` over `S` is the base change of an open immersion
`Dⱼ ×_{Dᵢ} X ⟶ Dⱼ ×_{Dᵢ} Y` over some `Dⱼ`. Stacks, Lemmas 32.10.1 (01ZM) and 32.8.12 (0EUU). -/
theorem exists_isOpenImmersion_pullbackMap_comp_eq [IsCofilteredOrEmpty I]
    {i : I} [∀ {j : I} (f : j ⟶ i), IsAffineHom (D.map f)]
    {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q]
    (a : pullback (c.π.app i) p ⟶ pullback (c.π.app i) q) [IsOpenImmersion a]
    (ha : a ≫ pullback.fst _ _ = pullback.fst _ _) :
    ∃ (j : I) (hji : j ⟶ i) (b : pullback (D.map hji) p ⟶ pullback (D.map hji) q),
      IsOpenImmersion b ∧ b ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        pullback.map (c.π.app i) p (D.map hji) p (c.π.app j) (𝟙 X) (𝟙 _) (by simp) (by simp) ≫ b =
          a ≫ pullback.map (c.π.app i) q (D.map hji) q (c.π.app j) (𝟙 Y) (𝟙 _) (by simp)
            (by simp) := by
  refine hc.exists_pullbackMap_comp_eq_with_property (@IsOpenImmersion) ?_ a ha inferInstance
  intro j f g hg h
  have {k : I} (t : k ⟶ j) := D.isAffineHom_map_of_map_comp_of_affine_diagonal t f
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map f) p)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map f) q)
  have := locallyOfFinitePresentation_of_comp g (pullback.fst (D.map f) q)
    (hfg := by rw [hg]; infer_instance)
  exact hc.exists_isOpenImmersion_pullbackMap g hg

end CategoryTheory.Limits.IsLimit
