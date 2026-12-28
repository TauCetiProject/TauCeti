/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Limits.Affine.Covering
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.RingTheory.Flat.Models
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
smooth and to étale morphisms (Stacks, Lemmas 32.8.9 (0C0C) and 32.8.10 (07RP)). It also applies
to flat morphisms locally of finite presentation, because flat ring maps of finite presentation
spread out of filtered colimits (`RingHom.preIndSpreads_flat_and_finitePresentation`); hence
flatness is inherited by a finite stage (Stacks, Lemma 32.8.7 (04AI)).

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

The first and last of these general statements are proved in
`TauCeti.AlgebraicGeometry.Limits.Finite.Presentation` and
`TauCeti.AlgebraicGeometry.Limits.BaseChange` respectively. Properness at a finite stage,
`CategoryTheory.Limits.IsLimit.exists_isProper_pullback_snd`, is another application of them.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_hasRingHomProperty` and
  `CategoryTheory.Limits.IsLimit.exists_pullbackMap_of_hasRingHomProperty`: the inheritance
  statements above, absolute and relative.
* `CategoryTheory.Limits.IsLimit.exists_smooth_pullback_snd` and
  `CategoryTheory.Limits.IsLimit.exists_etale_pullback_snd`: smoothness and étaleness are
  inherited from the limit by a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_flat_pullback_snd` and
  `CategoryTheory.Limits.IsLimit.exists_flat_pullbackMap`: flatness is inherited from the limit
  by a finite stage, in absolute and relative form.
* `CategoryTheory.Limits.IsLimit.exists_surjective_pullback_snd`: for a quasi-compact morphism
  locally of finite presentation, surjectivity is inherited from the limit by a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_flat_surjective_isPullback`: a flat surjective
  quasi-compact quasi-separated morphism to the limit, locally of finite presentation, is the base
  change of one to a finite stage.

## References

* The Stacks Project, Lemmas 32.8.7 ([Tag 04AI](https://stacks.math.columbia.edu/tag/04AI)),
  32.8.9 ([Tag 0C0C](https://stacks.math.columbia.edu/tag/0C0C)),
  32.8.10 ([Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)) and
  32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)).
* A. Grothendieck, *Éléments de géométrie algébrique IV*, Troisième partie, Théorème 8.10.5 (vi).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)] {c : Cone D}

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
    -- The map `(𝒰.pullback₁ f).f l` of the pulled back cover is by definition
    -- `pullback.fst f (𝒰.f l)`; the unfolding lemma `PreZeroHypercover.pullback₁_f` does not apply
    -- here because the index `l` is typed through the pulled back cover.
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

section Flat

/-- Flat morphisms locally of finite presentation, the property to which the general theorems
apply: it is given by the ring-map property "flat and of finite presentation", which spreads out of
filtered colimits (`RingHom.preIndSpreads_flat_and_finitePresentation`). -/
private abbrev FlatOfFinitePresentation : MorphismProperty Scheme.{u} :=
  @Flat ⊓ @LocallyOfFinitePresentation

private instance : HasRingHomProperty FlatOfFinitePresentation
    (fun f ↦ f.Flat ∧ f.FinitePresentation) :=
  HasRingHomProperty.inf

private instance : FlatOfFinitePresentation.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- **Flatness at a finite stage.** Let `S = lim Dᵢ` be a cofiltered limit of schemes with affine
transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact and locally of finite presentation over
a quasi-compact member. If the base change of `p` to `S` is flat, then so is its base change to
some `Dⱼ`. Stacks, Lemma 32.8.7 (04AI). -/
@[stacks 04AI]
theorem exists_flat_pullback_snd (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)]
    {X : Scheme.{u}} (p : X ⟶ D.obj i₀) [QuasiCompact p] [LocallyOfFinitePresentation p]
    [Flat (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), Flat (pullback.snd p (D.map a)) := by
  obtain ⟨j, a, h⟩ := hc.exists_pullback_snd_of_hasRingHomProperty FlatOfFinitePresentation
    inf_le_right p ⟨‹_›, inferInstance⟩
  exact ⟨j, a, h.1⟩

/-- **Flatness at a finite stage**, relative form. Let `S = lim Dᵢ` be a cofiltered limit of
schemes with affine transition maps, and let `g : X ⟶ Y` be a quasi-compact morphism, locally of
finite presentation, of schemes over a member `Dᵢ`, with `Y` quasi-compact. If the base change
`X ×_{Dᵢ} S ⟶ Y ×_{Dᵢ} S` of `g` to `S` is flat, then so is its base change
`X ×_{Dᵢ} Dⱼ ⟶ Y ×_{Dᵢ} Dⱼ` to some `Dⱼ`. Stacks, Lemma 32.8.7 (04AI). -/
@[stacks 04AI]
theorem exists_flat_pullbackMap (hc : IsLimit c) {i : I} {X Y : Scheme.{u}} {p : X ⟶ D.obj i}
    {q : Y ⟶ D.obj i} [CompactSpace Y] (g : X ⟶ Y) (hg : g ≫ q = p) [QuasiCompact g]
    [LocallyOfFinitePresentation g]
    [Flat (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg]))] :
    ∃ (j : I) (a : j ⟶ i), Flat (pullback.map (D.map a) p (D.map a) q (𝟙 _) g (𝟙 _)
      (by simp) (by simp [hg])) := by
  -- The base change of `g` to the limit is locally of finite presentation, as `g` is.
  have hfp : LocallyOfFinitePresentation
      (pullback.map (c.π.app i) p (c.π.app i) q (𝟙 _) g (𝟙 _) (by simp) (by simp [hg])) :=
    MorphismProperty.pullbackMap (P := @LocallyOfFinitePresentation)
      (inferInstanceAs (LocallyOfFinitePresentation (𝟙 c.pt))) ‹_› (Category.id_comp _).symm
      hg.symm
  obtain ⟨j, a, h⟩ := hc.exists_pullbackMap_of_hasRingHomProperty FlatOfFinitePresentation
    inf_le_right g hg ⟨‹_›, hfp⟩
  exact ⟨j, a, h.1⟩

end Flat

section Surjective

variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

/-- **Surjectivity at a finite stage.** Let `S = lim Dᵢ` be a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps, and let `p : X ⟶ D_{i₀}` be quasi-compact and
locally of finite presentation. If the base change of `p` to `S` is surjective, then so is its base
change to some `Dⱼ`: the image of `p` is constructible by Chevalley's theorem, and the image of the
limit lies in it (EGA IV₃, Théorème 8.10.5 (vi)). -/
theorem exists_surjective_pullback_snd (hc : IsLimit c) {i₀ : I} {X : Scheme.{u}}
    (p : X ⟶ D.obj i₀) [QuasiCompact p] [LocallyOfFinitePresentation p]
    [Surjective (pullback.snd p (c.π.app i₀))] :
    ∃ (j : I) (a : j ⟶ i₀), Surjective (pullback.snd p (D.map a)) := by
  have hU : Topology.IsConstructible (Set.range p) := by
    simpa only [Set.image_univ] using p.isConstructible_image Topology.IsConstructible.univ
  have hS := (Surjective.surj (f := pullback.snd p (c.π.app i₀))).range_eq
  rw [Scheme.Pullback.range_snd, Set.preimage_eq_univ_iff] at hS
  obtain ⟨j, a, ha⟩ := Scheme.exists_range_subset_of_isConstructible_of_isLimit hc hU hS
  refine ⟨j, a, ⟨?_⟩⟩
  rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, Set.preimage_eq_univ_iff]
  exact ha

-- The case of `exists_flat_surjective_isPullback` where every member is quasi-compact and
-- quasi-separated.
private theorem exists_flat_surjective_isPullback_allStages (hc : IsLimit c) (i₀ : I)
    {V : Scheme.{u}} (q : V ⟶ c.pt) [LocallyOfFinitePresentation q] [QuasiCompact q]
    [QuasiSeparated q] [Flat q] [Surjective q] :
    ∃ (j : I) (_ : j ⟶ i₀) (T : Scheme.{u}) (r : T ⟶ D.obj j) (_ : LocallyOfFinitePresentation r)
      (_ : QuasiCompact r) (_ : QuasiSeparated r) (_ : Flat r) (_ : Surjective r) (a : V ⟶ T),
      IsPullback a q r (c.π.app j) := by
  -- A finitely presented model `r` of `q` (Stacks 01ZM).
  obtain ⟨j, tj, T, r, _, _, _, a, sq⟩ := hc.exists_isPullback_of_finitePresentation i₀ q
  have hr : pullback.snd r (c.π.app j) = sq.isoPullback.inv ≫ q := by simp
  have : Flat (pullback.snd r (c.π.app j)) := by rw [hr]; infer_instance
  have : Surjective (pullback.snd r (c.π.app j)) := by rw [hr]; infer_instance
  -- Flatness (Stacks 04AI) and surjectivity (EGA IV₃, Théorème 8.10.5 (vi)) hold at later stages,
  -- and at a common one.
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
  obtain ⟨a', sq', -⟩ := c.exists_isPullback_pullback_snd (t₁ ≫ a₁) sq
  exact ⟨k, t₁ ≫ a₁ ≫ tj, _, pullback.snd r (D.map (t₁ ≫ a₁)), inferInstance, inferInstance,
    inferInstance, hf, hs, a', sq'⟩

end Surjective

/-- **Flat surjective finitely presented morphisms spread out.** Let `S = lim Dᵢ` be a cofiltered
limit of schemes with affine transition maps, one of whose members `D_{i₀}` is quasi-compact and
quasi-separated. Every flat surjective quasi-compact quasi-separated morphism `q : V ⟶ S`, locally
of finite presentation, is the base change of a morphism `r : T ⟶ Dⱼ` with the same properties,
for some `j ⟶ i₀`: `q` is the base change of a finitely presented model (Stacks 01ZM), which
becomes flat (Stacks 04AI) and surjective (EGA IV₃, Théorème 8.10.5 (vi)) at a later stage. -/
theorem exists_flat_surjective_isPullback (hc : IsLimit c) (i₀ : I) [CompactSpace (D.obj i₀)]
    [QuasiSeparatedSpace (D.obj i₀)] {V : Scheme.{u}} (q : V ⟶ c.pt)
    [LocallyOfFinitePresentation q] [QuasiCompact q] [QuasiSeparated q] [Flat q] [Surjective q] :
    ∃ (j : I) (_ : j ⟶ i₀) (T : Scheme.{u}) (r : T ⟶ D.obj j) (_ : LocallyOfFinitePresentation r)
      (_ : QuasiCompact r) (_ : QuasiSeparated r) (_ : Flat r) (_ : Surjective r) (a : V ⟶ T),
      IsPullback a q r (c.π.app j) := by
  -- Restrict to the members over `D_{i₀}`, which are quasi-compact and quasi-separated.
  have hc' : IsLimit (c.whisker (Over.forget i₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc
  obtain ⟨j, -, T, r, _, _, _, _, _, a, sq⟩ :=
    exists_flat_surjective_isPullback_allStages hc' (Over.mk (𝟙 i₀)) q
  exact ⟨j.left, j.hom, T, r, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, sq⟩

end CategoryTheory.Limits.IsLimit
