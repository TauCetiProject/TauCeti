/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Stalk

import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Proper families at a finite stage

For a cofiltered diagram with affine transition maps, a finitely presented family over a
quasi-compact stage that becomes proper over the limit is proper at a later stage.
For a finitely presented morphism between models, properness descends from the limit to a
later stage if the target model is quasi-compact and the transition maps become affine after
base change to that model (`CategoryTheory.Limits.IsLimit.exists_isProper_baseChange`).

Over an affine Noetherian base, the formal Chow construction
`TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents`
supplies a proper surjective modification with a projective immersion. That immersion is closed
over the limit, hence closed at a finite stage. For a general affine base, a proper model over
a finitely presented ℤ-scheme supplies the comparison at a finite stage. Properness is local
at the target, and finitely many affine pieces admit a common stage.
If one stage is quasi-compact and quasi-separated, a proper finitely presented family over the
limit descends to a proper finitely presented Cartesian model.

Presenting the local scheme `Spec 𝒪_{S,s}` as the cofiltered limit of principal open
neighbourhoods of `s` spreads properness out from the localization at `s` to an affine open
neighbourhood of `s`
(`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_isProper_morphismRestrict`).
Consequently, a morphism of finite presentation is proper if and only if its base changes to
the local rings of `S` are proper
(`AlgebraicGeometry.Scheme.Hom.isProper_iff_forall_fromSpecStalk`), and whenever every point of
`S` specializes to a closed point — for instance when `S` is quasi-compact — it suffices to check
the closed points
(`AlgebraicGeometry.Scheme.Hom.isProper_iff_forall_isClosed_fromSpecStalk_of_forall_specializes`,
`AlgebraicGeometry.Scheme.Hom.isProper_iff_forall_isClosed_fromSpecStalk`).

References: The Stacks Project, Tags 081F and 01ZA.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CategoryTheory.Functor

private theorem exists_chowModification_over_affine {S X : Scheme.{u}} [IsAffine S]
    [IsNoetherian S] [CompactSpace X] (p : X ⟶ S) [LocallyOfFiniteType p] [IsSeparated p] :
    ∃ (W P : Over S) (a : W ⟶ Over.mk p) (b : W ⟶ P),
      IsProper a.left ∧ Surjective a.left ∧ IsImmersion b.left ∧
        LocallyOfFiniteType b.left ∧ IsProper P.hom := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : QuasiCompact p := quasiCompact_of_compactSpace p
  let e := S.isoSpec
  let p' := p ≫ e.hom
  have : IsSeparated p' := by dsimp [p']; infer_instance
  have : LocallyOfFiniteType p' := by dsimp [p']; infer_instance
  have : QuasiCompact p' := by dsimp [p']; infer_instance
  obtain ⟨Z, π, σ, hσ, j, h, hπ, hsurj, hj, _⟩ :=
    TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents p'
      NoetherianSpace.finite_irreducibleComponents
  have := hσ
  have := hπ
  have := hsurj
  have := hj
  let q := Proj.toSpecCoeff (homogeneousSubmodule σ Γ(S, ⊤))
  -- The projective-space instance uses the same coefficient map as the Proj structure map.
  have hq : IsProper (Proj (homogeneousSubmodule σ Γ(S, ⊤)) ↘
      Spec (.of Γ(S, ⊤))) := inferInstance
  have : IsProper q := hq
  let P := Over.mk (q ≫ e.inv)
  let W := Over.mk (π ≫ p)
  let a : W ⟶ Over.mk p := Over.homMk π
  let b : W ⟶ P := Over.homMk j (by
    simp only [P, W, q, Over.mk_hom, ← Category.assoc, ← h]
    simp [p', Category.assoc])
  have : IsProper P.hom := by simp only [P, Over.mk_hom]; infer_instance
  exact ⟨W, P, a, b, inferInstanceAs (IsProper π), hsurj, hj,
    inferInstanceAs (LocallyOfFiniteType j), ‹IsProper P.hom›⟩

private theorem exists_isProper_pullback_snd_of_isSeparated
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) [IsAffine (D.obj i₀)]
    [IsNoetherian (D.obj i₀)] {X : Scheme.{u}} [CompactSpace X]
    (p : X ⟶ D.obj i₀) [LocallyOfFiniteType p] [IsSeparated p]
    [IsProper (pullback.snd p (c.π.app i₀))] :
    ∃ (i : I) (t : i ⟶ i₀), IsProper (pullback.snd p (D.map t)) := by
  obtain ⟨W, P, a, b, ha, hsurj, hb, hft, hp⟩ := exists_chowModification_over_affine p
  let := ha
  let := hb
  let := hft
  let := hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace (Over.mk p).left := ‹CompactSpace X›
  have : QuasiSeparatedSpace (Over.mk p).left := inferInstanceAs (QuasiSeparatedSpace X)
  have : IsSeparated (Over.mk p).hom := ‹IsSeparated p›
  have : LocallyOfFiniteType (Over.mk p).hom := ‹LocallyOfFiniteType p›
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace a.left
  have : QuasiSeparatedSpace W.left := quasiSeparatedSpace_of_quasiSeparated a.left
  have : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  have : QuasiSeparatedSpace P.left := quasiSeparatedSpace_of_quasiSeparated P.hom
  -- Over the limit, the modification is proper, so its immersion is closed.
  let L := Over.pullback (c.π.app i₀)
  have hsep : IsSeparated (L.obj P).hom := by
    simp only [L, Over.pullback_obj_hom]
    infer_instance
  have : IsPreimmersion (L.map b).left :=
    MorphismProperty.overPullbackMap (P := @IsPreimmersion) _ b inferInstance
  have : IsProper (L.map a).left := MorphismProperty.overPullbackMap (P := @IsProper) _ a ha
  have : IsProper (L.obj (Over.mk p)).hom := by
    simp only [L, Over.pullback_obj_hom, Over.mk_hom]
    infer_instance
  have : UniversallyClosed ((L.map b).left ≫ (L.obj P).hom) := by
    rw [Over.w, ← Over.w (L.map a)]
    infer_instance
  have hclosed := IsClosedImmersion.of_comp_of_isSeparated (L.map b).left (L.obj P).hom
  obtain ⟨i, t, hstage⟩ := hc.exists_isClosedImmersion_baseChange b hclosed
  -- The descended closed immersion makes the modification proper at the stage.
  let B := Over.pullback (D.map t)
  have : IsClosedImmersion (B.map b).left := hstage
  have : IsProper (B.obj P).hom := by
    simp only [B, Over.pullback_obj_hom]
    infer_instance
  have : Surjective (B.map a).left := MorphismProperty.overPullbackMap _ a hsurj
  have : IsSeparated (B.obj (Over.mk p)).hom := by
    simp only [B, Over.pullback_obj_hom, Over.mk_hom]
    infer_instance
  have : LocallyOfFiniteType (B.obj (Over.mk p)).hom := by
    simp only [B, Over.pullback_obj_hom, Over.mk_hom]
    infer_instance
  have : UniversallyClosed ((B.map a).left ≫ (B.obj (Over.mk p)).hom) := by
    rw [Over.w, ← Over.w (B.map b)]
    infer_instance
  have hproper : IsProper (B.obj (Over.mk p)).hom :=
    IsProper.of_comp_surjective (B.map a).left _
  exact ⟨i, t, by simpa only [B, Over.pullback_obj_hom, Over.mk_hom] using hproper⟩

private theorem exists_isProper_pullback_snd_of_isLimit_affine_noetherian
    {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ i, IsNoetherian (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) [IsAffine (D.obj i₀)]
    {X : Scheme.{u}} [CompactSpace X] (p : X ⟶ D.obj i₀) [LocallyOfFiniteType p]
    [IsProper (pullback.snd p (c.π.app i₀))] :
    ∃ (i : I) (a : i ⟶ i₀), IsProper (pullback.snd p (D.map a)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : QuasiCompact p := quasiCompact_of_compactSpace p
  obtain ⟨i₁, a, hsep⟩ := hc.exists_isSeparated_pullback_snd p
  let t := D.map a
  let p₁ := pullback.snd p t
  have : IsAffine (D.obj i₁) := isAffine_of_isAffineHom t
  have : IsSeparated p₁ := hsep
  have : IsProper (pullback.snd p₁ (c.π.app i₁)) :=
    MorphismProperty.pullback_snd_pullback_snd (P := @IsProper) p t _ _ (𝟙 _)
      (by simpa only [Category.id_comp] using c.w a) inferInstance
  obtain ⟨i, b, hp⟩ := exists_isProper_pullback_snd_of_isSeparated D c hc i₁ p₁
  refine ⟨i, b ≫ a, ?_⟩
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @IsProper) p t (D.map b) hp

/-- Descend the finitely presented family first, then refine its stage to one where it is proper. -/
private theorem exists_properModel_of_stageProperness
    {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] {c : Cone D} (hc : IsLimit c)
    (i₀ : I) [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    (hstage : ∀ (i : I) [CompactSpace (D.obj i)] {Z : Scheme.{u}} (p : Z ⟶ D.obj i), ∀
      [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
      [IsProper (pullback.snd p (c.π.app i))],
      ∃ (j : I) (t : j ⟶ i), IsProper (pullback.snd p (D.map t)))
    {X : Scheme.{u}} (f : X ⟶ c.pt) [IsProper f] [LocallyOfFinitePresentation f] :
    ∃ (i : I) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ D.obj i)
      (_ : IsProper f₀) (_ : LocallyOfFinitePresentation f₀) (a : X ⟶ X₀),
      IsPullback a f f₀ (c.π.app i) := by
  obtain ⟨i, ii₀, Z, p, hfp, hqc, hqs, a, H⟩ := hc.exists_isPullback_of_finitePresentation i₀ f
  have : CompactSpace (D.obj i) := QuasiCompact.compactSpace_of_compactSpace (D.map ii₀)
  let := hfp
  let := hqc
  let := hqs
  have : IsProper (pullback.snd p (c.π.app i)) := by
    rw [← H.isoPullback_inv_snd]
    infer_instance
  obtain ⟨j, t, hp⟩ := hstage i p
  have hbase : IsPullback a f p (c.π.app j ≫ D.map t) := by rwa [c.w t]
  exact ⟨j, _, _, hp, inferInstance, _, hbase.of_right' (IsPullback.of_hasPullback p (D.map t))⟩

/-- A proper finitely presented family over an affine scheme is the Cartesian base change of
a proper finitely presented family of Noetherian schemes over an affine base finitely presented
over `Spec ℤ`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_finitePresentation_of_isProper
    {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f] :
    ∃ (S₀ : Scheme.{u}) (_ : IsAffine S₀) (_ : LocallyOfFinitePresentation (terminal.from S₀))
      (_ : IsNoetherian S₀) (X₀ : Scheme.{u}) (_ : IsNoetherian X₀)
      (f₀ : X₀ ⟶ S₀) (_ : IsProper f₀) (_ : LocallyOfFinitePresentation f₀)
      (a : X ⟶ X₀) (b : S ⟶ S₀), IsPullback a f f₀ b := by
  obtain ⟨J, hJ, hcof, A, π, ⟨hc⟩, htrans, hmodel⟩ :=
    S.exists_isLimit_noetherian_of_isAffine
  let := hJ
  let := hcof
  let := htrans
  have (j : J) : IsAffine (A.obj j) := (hmodel j).1
  have (j : J) : IsNoetherian (A.obj j) := (hmodel j).2.1
  obtain ⟨j₀⟩ : Nonempty J := IsCofiltered.nonempty
  obtain ⟨k, Z, p, hp, hfp, a, H⟩ := exists_properModel_of_stageProperness hc j₀
    (by
      intro j _ Z p hfp hqc _hqs hproper
      have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
      exact exists_isProper_pullback_snd_of_isLimit_affine_noetherian A _ hc j p) f
  have := hfp
  have := hp
  exact ⟨A.obj k, (hmodel k).1, (hmodel k).2.2, (hmodel k).2.1, Z,
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p, p, hp, hfp, a, π.app k, H⟩

private theorem exists_isProper_pullback_snd_of_isLimit_affine
    {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ i, IsAffine (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p]
    [LocallyOfFinitePresentation p] [IsProper (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), IsProper (pullback.snd p (D.map a)) := by
  -- The target of the pullback projection is the constant functor evaluated at i₀.
  have : IsAffine (((const I).obj c.pt).obj i₀) := by
    simpa only [Functor.const_obj_obj] using Scheme.isAffine_of_isLimit c hc
  obtain ⟨S₀, _, hS₀, _, X₀, _, q, hq, hqfp, a, b, H⟩ :=
    (pullback.snd p (c.π.app i₀)).exists_isPullback_over_finitePresentation_of_isProper
  let := hS₀
  let := hq
  let := hqfp
  let hterminal := Functor.isTerminalConst I (terminalIsTerminal (C := Scheme.{u}))
  let τ := hterminal.from D
  obtain ⟨j, r, hr, _⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D τ (terminal.from S₀) c hc b (hterminal.hom_ext _ _)
  obtain ⟨k, ki, kj, _⟩ := IsCofilteredOrEmpty.cone_objs i₀ j
  let p₁ := pullback.snd p (D.map ki)
  let q₁ := pullback.snd q (D.map kj ≫ r)
  have h₁ := (IsPullback.of_hasPullback (c.π.app k) p₁).flip.paste_horiz
    (IsPullback.of_hasPullback p (D.map ki))
  rw [c.w ki] at h₁
  have h₂ := (IsPullback.of_hasPullback (c.π.app k) q₁).flip.paste_horiz
    (IsPullback.of_hasPullback q (D.map kj ≫ r))
  rw [← Category.assoc, c.w kj, hr] at h₂
  let e := h₁.isoPullback ≪≫ H.isoPullback ≪≫ h₂.isoPullback.symm
  have he : e.hom ≫ pullback.fst (c.π.app k) q₁ = pullback.fst (c.π.app k) p₁ := by
    simp [e]
  obtain ⟨l, t, e', he', _⟩ := hc.exists_iso_pullback_of_iso e he
  have hproper : IsProper (pullback.fst (D.map t) p₁) := by
    rw [← he']
    infer_instance
  have hproper' : IsProper (pullback.snd p₁ (D.map t)) := by
    rw [← pullbackSymmetry_hom_comp_fst]
    infer_instance
  refine ⟨l, t ≫ ki, ?_⟩
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @IsProper) _ _ _ hproper'

private theorem exists_isProper_pullback_snd_over_affine
    {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] (c : Cone D) (hc : IsLimit c)
    (i₀ : I) {X U : Scheme.{u}} (g : U ⟶ D.obj i₀) [IsAffine U]
    (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [IsProper (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀),
      IsProper (pullback.snd (pullback.snd p (D.map a)) (pullback.fst (D.map a) g)) := by
  let E := D.pullbackOver g
  let e₀ : Over i₀ := Over.mk (𝟙 i₀)
  let c' := c.pullbackOver g
  let p' := pullback.snd p (pullback.fst (D.map e₀.hom) g)
  have {a b : Over i₀} (t : a ⟶ b) : IsAffineHom (E.map t) := inferInstance
  have (a : Over i₀) : IsAffine (E.obj a) :=
    isAffine_of_isAffineHom (pullback.snd (D.map a.hom) g)
  have hπ : c'.π.app e₀ ≫ pullback.fst (D.map e₀.hom) g =
      pullback.fst (c.π.app i₀) g ≫ c.π.app i₀ :=
    Cone.pullbackOver_π_app_fst g c e₀
  have : IsProper (pullback.snd p' (c'.π.app e₀)) :=
    MorphismProperty.pullback_snd_pullback_snd (P := @IsProper) p
      (pullback.fst (D.map e₀.hom) g) _ _ _ hπ inferInstance
  obtain ⟨j, t, hp⟩ := exists_isProper_pullback_snd_of_isLimit_affine E c'
    (hc.pullbackOver g) e₀ p'
  have ht : pullback.fst (D.map j.hom) g ≫ D.map j.hom =
      E.map t ≫ pullback.fst (D.map e₀.hom) g := by
    rw [Functor.pullbackOver_map_fst]
    have hw : t.left = j.hom := by simpa [e₀] using Over.w t
    rw [hw]
  have hbase : IsProper (pullback.snd p (E.map t ≫ pullback.fst (D.map e₀.hom) g)) :=
    MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @IsProper) _ _ _ hp
  exact ⟨j.left, j.hom, MorphismProperty.pullback_snd_pullback_snd (P := @IsProper)
    p (D.map j.hom) _ _ (𝟙 _) (by simpa only [Category.id_comp] using ht) hbase⟩

end CategoryTheory.Functor

namespace CategoryTheory.Limits.IsLimit

/-- A finitely presented family over a quasi-compact stage of a cofiltered diagram with affine
transition maps becomes proper at a later stage if its base change to the limit is proper. -/
theorem exists_isProper_pullback_snd
    {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)]
    {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p]
    [LocallyOfFinitePresentation p] [IsProper (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), IsProper (pullback.snd p (D.map a)) := by
  let 𝒰 := (D.obj i₀).affineCover.finiteSubcover
  have hl (b : 𝒰.I₀) := Functor.exists_isProper_pullback_snd_over_affine D c hc i₀ (𝒰.f b) p
  choose j a hp using hl
  obtain ⟨k, t, g, hg⟩ := IsCofiltered.wideCospan a
  refine ⟨k, t, IsZariskiLocalAtTarget.of_openCover (𝒰.pullback₁ (D.map t)) ?_⟩
  intro b
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f]
  let e := pullback.fst (D.map t) (𝒰.f b)
  let e' := pullback.fst (D.map (a b)) (𝒰.f b)
  let q := pullback.snd (pullback.snd p (D.map (a b))) e'
  let l := pullback.map (D.map t) (𝒰.f b) (D.map (a b)) (𝒰.f b)
    (D.map (g b)) (𝟙 _) (𝟙 _)
    (by rw [← D.map_comp, hg b, Category.comp_id]) (by simp)
  have hfac : e ≫ D.map t = l ≫ (e' ≫ D.map (a b)) := by
    rw [← Category.assoc]
    simp [l, e, e', ← D.map_comp, hg b]
  have hq : IsProper q := hp b
  have hbase : IsProper (pullback.snd p (e' ≫ D.map (a b))) :=
    MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @IsProper) _ _ _ hq
  exact MorphismProperty.pullback_snd_pullback_snd (P := @IsProper) p
    (D.map t) e _ l hfac hbase

/-- Let `A ⟶ B` be a morphism of finite presentation over stage `i` of a cofiltered diagram.
Suppose `B` is quasi-compact and the diagram over `i` has affine transition maps after base
change to `B`. If the morphism becomes proper over the limit, it becomes proper at some
later stage. Taking `B` to be the identity model recovers the family case
(`exists_isProper_pullback_snd`, Stacks Project, Tag 081F). -/
theorem exists_isProper_baseChange
    {I : Type u} [SmallCategory I] [IsCofilteredOrEmpty I] {D : I ⥤ Scheme.{u}}
    {c : Cone D} (hc : IsLimit c) {i : I} {A B : Over (D.obj i)}
    [∀ {j k : Over i} (a : j ⟶ k), IsAffineHom ((D.pullbackOver B.hom).map a)]
    (v : A ⟶ B) [CompactSpace B.left] [QuasiCompact v.left] [QuasiSeparated v.left]
    [LocallyOfFinitePresentation v.left]
    (hv : IsProper ((Over.pullback (c.π.app i)).map v).left) :
    ∃ (j : I) (a : j ⟶ i), IsProper ((Over.pullback (D.map a)).map v).left := by
  let P : MorphismProperty Scheme.{u} := @IsProper
  have h := (P.pullbackMap_iff_overPullbackMap (c.π.app i) v).mpr hv
  obtain ⟨j, a, ha⟩ := P.exists_pullbackMap_of_pullbackOver c v.left (Over.w v) (by
    intro b hproper
    -- The isomorphism at the identity of i transfers quasi-compactness from B.
    have := (Scheme.homeoOfIso b.symm).compactSpace
    dsimp only [P] at hproper
    exact (hc.pullbackOver B.hom).exists_isProper_pullback_snd (v.left ≫ b.inv)) h
  exact ⟨j, a, (P.pullbackMap_iff_overPullbackMap (D.map a) v).mp ha⟩

/-- A proper finitely presented family over a cofiltered limit with affine transition maps
descends to a proper finitely presented Cartesian model when one stage is quasi-compact and
quasi-separated. -/
theorem exists_isPullback_of_isProper
    {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) (i₀ : I)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    {X : Scheme.{u}} (f : X ⟶ c.pt) [IsProper f] [LocallyOfFinitePresentation f] :
    ∃ (i : I) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ D.obj i)
      (_ : IsProper f₀) (_ : LocallyOfFinitePresentation f₀) (a : X ⟶ X₀),
      IsPullback a f f₀ (c.π.app i) := by
  exact Functor.exists_properModel_of_stageProperness hc i₀
    (fun _ _ {_} q ↦ hc.exists_isProper_pullback_snd q) f

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.Scheme.Hom

/-- **Spreading out properness from a local scheme.** If `f : X ⟶ S` is of finite presentation and
its base change to `Spec 𝒪_{S,s}` is proper, then `f` is proper over some affine open
neighbourhood of `s`. -/
theorem exists_isAffineOpen_isProper_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] (s : S)
    [IsProper (pullback.snd f (S.fromSpecStalk s))] :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ IsProper (f ∣_ U) := by
  obtain ⟨A, hA, hsA, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top s)
  have hA : IsAffineOpen A := hA
  let D := hA.specStalkDiagram hsA
  let c := hA.specStalkCone hsA
  have hc : IsLimit c := hA.specStalkConeIsLimit hsA
  let g := hA.specStalkDiagramι hsA
  let t₀ : (Finset (hA.primeIdealOf ⟨s, hsA⟩).asIdeal.primeCompl)ᵒᵖ := Opposite.op ∅
  let p := pullback.snd f (g t₀)
  have : IsProper (pullback.snd p (c.π.app t₀)) :=
    MorphismProperty.pullback_snd_pullback_snd (P := @IsProper) f (g t₀) (c.π.app t₀)
      (S.fromSpecStalk s) (𝟙 _)
      (by simpa only [Category.id_comp] using hA.specStalkCone_π_app_specStalkDiagramι hsA t₀)
      inferInstance
  obtain ⟨j, a, hjp⟩ := hc.exists_isProper_pullback_snd p
  have : IsProper (pullback.snd f (g j)) := by
    have hDg : D.map a ≫ g t₀ = g j := hA.specStalkDiagram_map_specStalkDiagramι hsA a
    rw [← hDg]
    exact MorphismProperty.pullback_snd_comp_of_iterated_pullback (P := @IsProper)
      f (g t₀) (D.map a) hjp
  exact ⟨(g j).opensRange, isAffineOpen_opensRange (g j), hA.mem_opensRange_specStalkDiagramι hsA j,
    (MorphismProperty.arrow_mk_iso_iff (@IsProper) (morphismRestrictOpensRange f (g j))).mpr
      inferInstance⟩

/-- **Local properness criterion.** A morphism of finite presentation `f : X ⟶ S` is proper if
and only if its base change `X ×_S Spec 𝒪_{S,s} ⟶ Spec 𝒪_{S,s}` is proper for every `s : S`. -/
theorem isProper_iff_forall_fromSpecStalk {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    IsProper f ↔ ∀ s : S, IsProper (pullback.snd f (S.fromSpecStalk s)) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have hU (s : S) : ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ IsProper (f ∣_ U) :=
    have := h s
    f.exists_isAffineOpen_isProper_morphismRestrict s
  choose U _ hsU hprop using hU
  exact IsZariskiLocalAtTarget.of_iSup_eq_top U
    (eq_top_iff.mpr fun s _ ↦ Opens.mem_iSup.mpr ⟨s, hsU s⟩) hprop

/-- **Local properness criterion at closed points.** If every point of `S` specializes to a closed
point, then a morphism of finite presentation `f : X ⟶ S` is proper if and only if its base change
to `Spec 𝒪_{S,s}` is proper for every closed point `s : S`. -/
theorem isProper_iff_forall_isClosed_fromSpecStalk_of_forall_specializes {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]
    (hclosed : ∀ x : S, ∃ s : S, x ⤳ s ∧ IsClosed ({s} : Set S)) :
    IsProper f ↔
      ∀ s : S, IsClosed ({s} : Set S) → IsProper (pullback.snd f (S.fromSpecStalk s)) := by
  refine ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have hU (s : {s : S // IsClosed ({s} : Set S)}) :
      ∃ U : S.Opens, IsAffineOpen U ∧ s.val ∈ U ∧ IsProper (f ∣_ U) :=
    have := h s.val s.property
    f.exists_isAffineOpen_isProper_morphismRestrict s.val
  choose U _ hsU hprop using hU
  refine IsZariskiLocalAtTarget.of_iSup_eq_top U (eq_top_iff.mpr fun x _ ↦ ?_) hprop
  obtain ⟨s, hxs, hs⟩ := hclosed x
  exact Opens.mem_iSup.mpr ⟨⟨s, hs⟩, hxs.mem_open (U ⟨s, hs⟩).isOpen (hsU ⟨s, hs⟩)⟩

/-- **Local properness criterion at closed points over a quasi-compact base.** Over a
quasi-compact base `S`, a morphism of finite presentation `f : X ⟶ S` is proper if and only if its
base change to `Spec 𝒪_{S,s}` is proper for every closed point `s : S`. -/
theorem isProper_iff_forall_isClosed_fromSpecStalk {X S : Scheme.{u}} [CompactSpace S]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] :
    IsProper f ↔
      ∀ s : S, IsClosed ({s} : Set S) → IsProper (pullback.snd f (S.fromSpecStalk s)) :=
  f.isProper_iff_forall_isClosed_fromSpecStalk_of_forall_specializes fun x ↦ by
    obtain ⟨s, hsx, hs⟩ :=
      isClosed_closure.exists_closed_singleton ⟨x, subset_closure (Set.mem_singleton x)⟩
    exact ⟨s, specializes_iff_mem_closure.mpr hsx, hs⟩

end AlgebraicGeometry.Scheme.Hom
