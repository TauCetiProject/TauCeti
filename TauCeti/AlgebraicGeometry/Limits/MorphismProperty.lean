/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.RingTheory.RingHom.Etale
import TauCeti.RingTheory.RingHom.PreIndSpreads

/-!
# Morphism properties at a finite stage

Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine transition maps and let
`p : X ⟶ D_{i₀}` be quasi-compact and locally of finite presentation over a quasi-compact member.
This file shows that a property `P` of morphisms of schemes, local on the source and the target,
stable under base change, satisfying `P ≤ LocallyOfFinitePresentation`, and given by a property
`Q` of ring maps that spreads out of filtered colimits
(`CategoryTheory.MorphismProperty.PreIndSpreads`), holds for the base change of `p` to some
`Dⱼ` as soon as it holds for the base change of `p` to `S`
(`CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_hasRingHomProperty`). This applies to
smooth and to étale morphisms (Stacks, Lemmas 32.8.9 (0C0C) and 32.8.10 (07RP)).

The relative form, under the same assumptions on `P` and `Q`, for a morphism `g : X ⟶ Y` of
schemes over a member, follows by applying this to the diagram `Dⱼ ×_{D_{i₀}} Y`
(`CategoryTheory.Limits.IsLimit.exists_pullbackMap_of_hasRingHomProperty`).

The argument has three steps, each a general statement.

* Over an affine stage and for affine `X`, the base change of `p` to `S` is the base change of a
  `P`-morphism at some stage, by `Functor.exists_isPullback_of_hasRingHomProperty_of_isAffine`.
  Two finitely presented models over a stage with isomorphic base changes to `S` become isomorphic
  at a later stage (`CategoryTheory.Limits.IsLimit.exists_iso_pullback_of_iso`), so `P` holds at
  a stage for `p` itself (`CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_isPullback`).
* For a general `X` over an affine stage, cover `X` by finitely many affine opens; as `P` is local
  on the source, it holds at a stage as soon as it does for each of them.
* For a general quasi-compact stage, cover it by finitely many affine opens and base change the
  diagram to each; as `P` is local on the target, it holds at a stage as soon as it does over
  each of them (`CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_forall_isAffine`).

The first and last of these general statements are extracted from the proof of properness at a
finite stage, `CategoryTheory.Limits.IsLimit.exists_isProper_pullback_snd`, which now uses them.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_isPullback`: a property stable under base
  change holds at a stage for `p` once the base change of `p` to the limit is the base change of a
  finitely presented morphism with the property at some stage.
* `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_forall_isAffine`: inheritance of a property
  local on the target reduces to diagrams of affine schemes.
* `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_hasRingHomProperty` and
  `CategoryTheory.Limits.IsLimit.exists_pullbackMap_of_hasRingHomProperty`: the inheritance
  statements above, absolute and relative.
* `CategoryTheory.Limits.IsLimit.exists_smooth_pullback_snd` and
  `CategoryTheory.Limits.IsLimit.exists_etale_pullback_snd`: smoothness and étaleness are
  inherited from the limit by a finite stage.

## References

* The Stacks Project, Lemmas 32.8.9 ([Tag 0C0C](https://stacks.math.columbia.edu/tag/0C0C)) and
  32.8.10 ([Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] {c : Cone D}

/-- Let `S = lim Dᵢ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact, quasi-separated and locally of finite
presentation. If the base change of `p` to `S` is the base change of a morphism `q : Y ⟶ Dⱼ` with
the same finiteness properties and a property `P` stable under base change, then the base change
of `p` to some `Dₖ` has `P`. -/
theorem exists_pullback_snd_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] (hc : IsLimit c) {i₀ : I} {X : Scheme.{u}}
    (p : X ⟶ D.obj i₀) [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    {j : I} {Y : Scheme.{u}} (q : Y ⟶ D.obj j) [QuasiCompact q] [QuasiSeparated q]
    [LocallyOfFinitePresentation q] (hq : P q) {g : pullback p (c.π.app i₀) ⟶ Y}
    (sq : IsPullback g (pullback.snd p (c.π.app i₀)) q (c.π.app j)) :
    ∃ (k : I) (a : k ⟶ i₀), P (pullback.snd p (D.map a)) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- Base change `p` and `q` to a common stage `Dₖ`; their base changes to `S` are isomorphic.
  obtain ⟨k, ki, kj, -⟩ := IsCofilteredOrEmpty.cone_objs i₀ j
  let p₁ := pullback.snd p (D.map ki)
  let q₁ := pullback.snd q (D.map kj)
  have h₁ := (IsPullback.of_hasPullback (c.π.app k) p₁).flip.paste_horiz
    (IsPullback.of_hasPullback p (D.map ki))
  rw [c.w ki] at h₁
  have h₂ := (IsPullback.of_hasPullback (c.π.app k) q₁).flip.paste_horiz
    (IsPullback.of_hasPullback q (D.map kj))
  rw [c.w kj] at h₂
  let e := h₁.isoPullback ≪≫ sq.isoPullback ≪≫ h₂.isoPullback.symm
  have he : e.hom ≫ pullback.fst (c.π.app k) q₁ = pullback.fst (c.π.app k) p₁ := by
    simp [e]
  -- The isomorphism descends to a later stage `Dₗ`, where the base change of `q` has `P`.
  obtain ⟨l, t, e', he', -⟩ := hc.exists_iso_pullback_of_iso e he
  have hl : P (pullback.fst (D.map t) p₁) := by
    rw [← he']
    exact (P.cancel_left_of_respectsIso _ _).2 (P.pullback_fst _ _ (P.pullback_snd _ _ hq))
  have hl' : P (pullback.snd p₁ (D.map t)) := by
    rw [← pullbackSymmetry_hom_comp_fst]
    exact (P.cancel_left_of_respectsIso _ _).2 hl
  refine ⟨l, t ≫ ki, ?_⟩
  rw [D.map_comp]
  exact MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ hl'

/-- **Reduction to affine diagrams.** Let `P` be a property of morphisms of schemes, local on the
target and stable under base change, and `R` a property stable under base change. Suppose that for
every cofiltered limit of affine schemes with affine transition maps, `P` passes from the base
change to the limit to the base change to a stage, for morphisms to a member satisfying `R`. Then
the same holds for every cofiltered limit with affine transition maps and every morphism `p`
satisfying `R` to a quasi-compact member. -/
theorem exists_pullback_snd_of_forall_isAffine (P R : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange] [R.IsStableUnderBaseChange]
    (H : ∀ {J : Type u} [SmallCategory J] [IsCofiltered J] (E : J ⥤ Scheme.{u})
      [∀ {i j : J} (a : i ⟶ j), IsAffineHom (E.map a)] [∀ j, IsAffine (E.obj j)]
      (d : Cone E), IsLimit d → ∀ (j₀ : J) {X : Scheme.{u}} (p : X ⟶ E.obj j₀), R p →
        P (pullback.snd p (d.π.app j₀)) → ∃ (j : J) (a : j ⟶ j₀), P (pullback.snd p (E.map a)))
    (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)] {X : Scheme.{u}} (p : X ⟶ D.obj i₀)
    (hR : R p) (hP : P (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd p (D.map a)) := by
  let 𝒰 := (D.obj i₀).affineCover.finiteSubcover
  -- Over each affine open `Uᵦ` of `D_{i₀}`, base change the diagram to `Dⱼ ×_{D_{i₀}} Uᵦ`.
  have hl (b : 𝒰.I₀) : ∃ (j : I) (a : j ⟶ i₀),
      P (pullback.snd (pullback.snd p (D.map a)) (pullback.fst (D.map a) (𝒰.f b))) := by
    let g := 𝒰.f b
    have : IsAffine (𝒰.X b) := inferInstanceAs (IsAffine (Spec _))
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
    have hp' : P (pullback.snd p' (c'.π.app e₀)) :=
      MorphismProperty.pullback_snd_pullback_snd p (pullback.fst (D.map e₀.hom) g) _ _ _ hπ hP
    obtain ⟨j, t, hp⟩ := H E c' (hc.pullbackOver g) e₀ p' (R.pullback_snd _ _ hR) hp'
    have ht : pullback.fst (D.map j.hom) g ≫ D.map j.hom =
        E.map t ≫ pullback.fst (D.map e₀.hom) g := by
      rw [Functor.pullbackOver_map_fst]
      have hw : t.left = j.hom := by simpa [e₀] using Over.w t
      rw [hw]
    have hbase : P (pullback.snd p (E.map t ≫ pullback.fst (D.map e₀.hom) g)) :=
      MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ hp
    exact ⟨j.left, j.hom, MorphismProperty.pullback_snd_pullback_snd
      p (D.map j.hom) _ _ (𝟙 _) (by simpa only [Category.id_comp] using ht) hbase⟩
  choose j a hp using hl
  -- A common later stage works over every `Uᵦ`, hence everywhere, as `P` is local on the target.
  obtain ⟨k, t, g, hg⟩ := IsCofiltered.wideCospan a
  refine ⟨k, t, IsZariskiLocalAtTarget.of_openCover (𝒰.pullback₁ (D.map t)) fun b ↦ ?_⟩
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f]
  let e := pullback.fst (D.map t) (𝒰.f b)
  let e' := pullback.fst (D.map (a b)) (𝒰.f b)
  let l := pullback.map (D.map t) (𝒰.f b) (D.map (a b)) (𝒰.f b)
    (D.map (g b)) (𝟙 _) (𝟙 _)
    (by rw [← D.map_comp, hg b, Category.comp_id]) (by simp)
  have hfac : e ≫ D.map t = l ≫ (e' ≫ D.map (a b)) := by
    rw [← Category.assoc]
    simp [l, e, e', ← D.map_comp, hg b]
  have hbase : P (pullback.snd p (e' ≫ D.map (a b))) :=
    MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ (hp b)
  exact MorphismProperty.pullback_snd_pullback_snd p (D.map t) e _ l hfac hbase

section HasRingHomProperty

variable (P : MorphismProperty Scheme.{u})
  {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
  [(RingHom.toMorphismProperty Q).PreIndSpreads.{u}] [P.IsStableUnderBaseChange]

include Q

/-- The case of an affine source over a diagram of affine schemes: the base change of `p` to the
limit descends to a `P`-morphism at a stage, which agrees with a base change of `p` at a later
stage. -/
private theorem exists_pullback_snd_of_hasRingHomProperty_of_isAffine
    (hPfp : P ≤ @LocallyOfFinitePresentation) [∀ i, IsAffine (D.obj i)] (hc : IsLimit c)
    {i₀ : I} {X : Scheme.{u}} [IsAffine X] (p : X ⟶ D.obj i₀) [LocallyOfFinitePresentation p]
    (hP : P (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd p (D.map a)) := by
  -- The target of the cone projection is the constant functor evaluated at `i₀`.
  have : IsAffine (((Functor.const I).obj c.pt).obj i₀) := Scheme.isAffine_of_isLimit c hc
  obtain ⟨j, Y, _, q, hq, g, sq⟩ :=
    D.exists_isPullback_of_hasRingHomProperty_of_isAffine c hc P _ hP
  have : LocallyOfFinitePresentation q := hPfp _ hq
  exact hc.exists_pullback_snd_of_isPullback P p q hq sq

/-- The case of a diagram of affine schemes: cover the source of `p` by finitely many affine
opens, and use that `P` is local on the source. -/
private theorem exists_pullback_snd_of_hasRingHomProperty_of_forall_isAffine
    (hPfp : P ≤ @LocallyOfFinitePresentation) [∀ i, IsAffine (D.obj i)] (hc : IsLimit c)
    {i₀ : I} {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p]
    [LocallyOfFinitePresentation p] (hP : P (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd p (D.map a)) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let 𝒰 := X.affineCover.finiteSubcover
  -- Over each affine open `Uₗ` of `X`, the property holds over the limit, hence at a stage.
  have hl (l : 𝒰.I₀) : ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd (𝒰.f l ≫ p) (D.map a)) := by
    have : IsAffine (𝒰.X l) := inferInstanceAs (IsAffine (Spec _))
    refine exists_pullback_snd_of_hasRingHomProperty_of_isAffine P hPfp hc (𝒰.f l ≫ p) ?_
    have := IsZariskiLocalAtSource.comp hP
      (pullback.map (𝒰.f l ≫ p) (c.π.app i₀) p (c.π.app i₀) (𝒰.f l) (𝟙 _) (𝟙 _)
        (by simp) (by simp))
    simpa using this
  choose j a hp using hl
  obtain ⟨k, t, g, hg⟩ := IsCofiltered.wideCospan a
  refine ⟨k, t, IsZariskiLocalAtSource.of_openCover (𝒰.pullback₁ (pullback.fst p (D.map t)))
    fun l ↦ ?_⟩
  -- On the piece over `Uₗ`, the base change of `p` is the base change of `Uₗ ⟶ D_{i₀}`.
  have hpl : P (pullback.snd (𝒰.f l ≫ p) (D.map t)) := by
    rw [← hg l, D.map_comp]
    exact MorphismProperty.pullback_snd_comp _ _ _ (hp l)
  let e := pullbackSymmetry (pullback.fst p (D.map t)) (𝒰.f l) ≪≫
    pullbackRightPullbackFstIso p (D.map t) (𝒰.f l)
  have he : e.hom ≫ pullback.snd (𝒰.f l ≫ p) (D.map t) =
      (𝒰.pullback₁ (pullback.fst p (D.map t))).f l ≫ pullback.snd p (D.map t) := by
    simp [e]
    rfl
  have := (P.cancel_left_of_respectsIso e.hom _).2 hpl
  rwa [he] at this

/-- Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine transition maps, and let
`p : X ⟶ D_{i₀}` be quasi-compact and locally of finite presentation over a quasi-compact member.
Let `P` be a property of morphisms locally of finite presentation
(`P ≤ LocallyOfFinitePresentation`), stable under base change and given by a property of ring maps
that spreads out of filtered colimits. If the base change of `p` to `S` has `P`, then so does its
base change to some `Dⱼ`. -/
theorem exists_pullback_snd_of_hasRingHomProperty (hPfp : P ≤ @LocallyOfFinitePresentation)
    (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)] {X : Scheme.{u}} (p : X ⟶ D.obj i₀)
    [QuasiCompact p] [LocallyOfFinitePresentation p] (hP : P (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd p (D.map a)) := by
  let R : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @LocallyOfFinitePresentation
  have : R.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  refine hc.exists_pullback_snd_of_forall_isAffine P R (fun E _ _ d hd _ _ p hR hP ↦ ?_) p
    ⟨inferInstance, inferInstance⟩ hP
  have : QuasiCompact p := hR.1
  have : LocallyOfFinitePresentation p := hR.2
  exact exists_pullback_snd_of_hasRingHomProperty_of_forall_isAffine P hPfp hd p hP

/-- The relative form of `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_hasRingHomProperty`:
assume `P` is stable under base change, satisfies `P ≤ LocallyOfFinitePresentation`, and is given
by a property of ring maps that spreads out of filtered colimits. Let `g : X ⟶ Y` be a
quasi-compact morphism, locally of finite presentation, of schemes over a
member `Dᵢ`, with `Y` quasi-compact. If the base change `X ×_{Dᵢ} S ⟶ Y ×_{Dᵢ} S` of `g` to the
limit `S` has `P`, then so does its base change `X ×_{Dᵢ} Dⱼ ⟶ Y ×_{Dᵢ} Dⱼ` to some `Dⱼ`. -/
theorem exists_pullbackMap_of_hasRingHomProperty (hPfp : P ≤ @LocallyOfFinitePresentation)
    (hc : IsLimit c) {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i} {q : Y ⟶ D.obj i}
    [CompactSpace Y] (g : X ⟶ Y) (hg : g ≫ q = p) [QuasiCompact g]
    [LocallyOfFinitePresentation g]
    (hP : P (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg]))) :
    ∃ (j : I) (a : j ⟶ i), P (pullback.map (D.map a) p (D.map a) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg])) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine P.exists_pullbackMap_of_pullbackOver c g hg (fun b hb ↦ ?_) hP
  -- Over the diagram `Dⱼ ×_{Dᵢ} Y`, whose member at `i` is `Y`, apply the absolute form.
  have : CompactSpace ((D.pullbackOver q).obj (Over.mk (𝟙 i))) :=
    b.hom.homeomorph.symm.compactSpace
  exact (hc.pullbackOver q).exists_pullback_snd_of_hasRingHomProperty P hPfp (g ≫ b.inv) hb

end HasRingHomProperty

/-- **Smoothness at a finite stage.** Let `S = lim Dᵢ` be a cofiltered limit of schemes with
affine transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact and locally of finite
presentation over a quasi-compact member. If the base change of `p` to `S` is smooth, then so is
its base change to some `Dⱼ`. Stacks, Lemma 32.8.9 (0C0C). -/
@[stacks 0C0C]
theorem exists_smooth_pullback_snd (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)]
    {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p] [LocallyOfFinitePresentation p]
    [Smooth (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), Smooth (pullback.snd p (D.map a)) :=
  hc.exists_pullback_snd_of_hasRingHomProperty @Smooth
    (fun _ _ f (_ : Smooth f) ↦ inferInstanceAs (LocallyOfFinitePresentation f)) p ‹_›

/-- **Étaleness at a finite stage.** Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine
transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact and locally of finite presentation
over a quasi-compact member. If the base change of `p` to `S` is étale, then so is its base change
to some `Dⱼ`. Stacks, Lemma 32.8.10 (07RP). -/
@[stacks 07RP]
theorem exists_etale_pullback_snd (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)]
    {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p] [LocallyOfFinitePresentation p]
    [Etale (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), Etale (pullback.snd p (D.map a)) :=
  hc.exists_pullback_snd_of_hasRingHomProperty @Etale
    (fun _ _ f (_ : Etale f) ↦ inferInstanceAs (LocallyOfFinitePresentation f)) p ‹_›

end CategoryTheory.Limits.IsLimit
