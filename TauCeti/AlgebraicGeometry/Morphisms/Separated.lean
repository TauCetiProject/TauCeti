/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Separated morphisms: a criterion from an open cover, and rigidity

A morphism `f : X ⟶ S` is separated when its diagonal `X ⟶ X ×_S X` is a closed immersion.
Given an open cover `{Uᵢ}` of `X`, the products `Uᵢ ×_S Uⱼ` cover `X ×_S X`, and the diagonal
restricted over `Uᵢ ×_S Uⱼ` is the canonical map `Uᵢ ×_X Uⱼ ⟶ Uᵢ ×_S Uⱼ` from the intersection of
the two pieces (`pullback.mapDesc`). Over `Uᵢ ×_S Uᵢ` this map is the diagonal of `Uᵢ ⟶ S`. So `f`
is separated as soon as each piece is separated over `S` and the maps `Uᵢ ×_X Uⱼ ⟶ Uᵢ ×_S Uⱼ` for
distinct pieces are closed immersions. When the pieces and `S` are affine and `Uᵢ ×_X Uⱼ` is affine,
the latter is the classical condition that the functions on `Uᵢ` and `Uⱼ` generate the functions on
the intersection.

This is the shape of Mathlib's proof that `Proj` is separated
(`AlgebraicGeometry.Proj.isSeparated`), with the computation on its affine charts abstracted away.
Mathlib's `AffineTargetMorphismProperty.diagonal_of_openCover_source` is the analogue for an affine
target and affine pieces, phrased for affine-target properties and asking for every pair of pieces;
here the target is arbitrary, and the pairs of equal pieces are replaced by the separatedness of
each piece over the target. It is the criterion used to show that a scheme glued from two affine
charts, such as the two-chart model of an algebraic function field, is separated.

Separated morphisms compose, so a scheme separated over a separated scheme is itself separated;
in particular a scheme proper over a separated base, such as a field, is a separated scheme.
Likewise the canonical map `X ×_S Y ⟶ X ×_T Y` over a separated `S ⟶ T` is a closed immersion, so
`X ×_S Y` is a closed subscheme of `X × Y` (through `AlgebraicGeometry.pullbackToProd`) when `S` is
a separated scheme.
Every section of a morphism is an immersion, and a section of a separated morphism is a closed
immersion, so a section with dense range is
surjective; if the source of the morphism is reduced, such a section is even its inverse.
Likewise two morphisms that agree after a separated morphism have a closed subscheme of their
source as equalizer. Separatedness descends along universally closed surjections: if
`f ≫ g` is separated and `f` is universally closed and surjective, then `g` is separated, as the
diagonal of `g` then has closed range.

Morphisms from a reduced scheme to a separated one are determined by their values on a dense
set of points. Mathlib states this for a single dominant test morphism
(`AlgebraicGeometry.ext_of_isDominant_of_isSeparated`) and for the residue-field points
(`AlgebraicGeometry.ext_of_fromSpecResidueField_eq`); here the test points form an arbitrary
family, such as a Zariski-dense set of rational points. If the source is moreover irreducible,
the same holds up to a finite ambiguity: a morphism that agrees at each test point with some
member of a finite set `W` of morphisms is a member of `W`. The proof covers the source by the
finitely many closures of the sets of test points on which it agrees with a given member; by
irreducibility one of these is the whole space. This is the rigidity lemma of Kisin, Madapusi,
Pappas and Shin (KMPS22, Lemma 2.2.11), used to compare automorphisms of a torus that agree
pointwise with members of a finite group on a dense set of rational points.

Morphisms agreeing over a separated morphism and after a dominant morphism agree on points,
even when the source is not reduced: their equalizer is closed and dense, hence surjective.
Consequently, if `X'` is separated over `S`, an `S`-extension `φExt : V' ⟶ X` of a morphism
`φ : U' ⟶ U` from an open `U' ≤ V'` dense in `V'` with an `S`-left inverse satisfies
`φExt⁻¹(U) = V'.ι⁻¹(U')`. If `φ` is an isomorphism, then `φExt ∣_ U` is an isomorphism.

## Main results

* `AlgebraicGeometry.IsSeparated.of_openCover`: `f` is separated if each piece of an open cover of
  its source is separated over the target and the pieces meet in closed subschemes of their
  products over the target.
* `AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated`: the source of a separated morphism to a
  separated scheme is a separated scheme.
* `AlgebraicGeometry.isClosedImmersion_pullbackMap_id`: the canonical map `X ×_S Y ⟶ X ×_T Y` over
  a separated `S ⟶ T` is a closed immersion.
* `AlgebraicGeometry.IsClosedImmersion.pullbackLift_specMap`: a surjective coordinate-ring map
  from the tensor product makes the affine overlap comparison a closed immersion.
* `AlgebraicGeometry.IsClosedImmersion.pullbackLift_iff_mapDesc`: a cartesian overlap is closed
  over the base exactly when the diagonal comparison is a closed immersion.
* `AlgebraicGeometry.Scheme.Opens.isClosedImmersion_pullbackLift_inf`: the restricted graph of a
  universally closed morphism on an open of a separated scheme over the base is a closed immersion.
* `AlgebraicGeometry.isClosedImmersion_equalizer_ι`: the equalizer of two morphisms agreeing
  after a separated morphism is a closed subscheme.
* `AlgebraicGeometry.surjective_of_isDominant_of_comp_eq_id`: a section of a separated morphism
  with dense range is surjective.
* `AlgebraicGeometry.isIso_of_isDominant_of_comp_eq_id`: a separated morphism with reduced source
  and a section with dense range is an isomorphism.
* `AlgebraicGeometry.apply_eq_apply_of_isDominant_of_isSeparated`: morphisms agreeing over a
  separated morphism and after a dominant morphism agree on points.
* `AlgebraicGeometry.Scheme.preimage_eq_of_comp_eq_id`: an extension from a dense open
  with a left inverse has preimage equal to the original source open.
* `AlgebraicGeometry.Scheme.isIso_morphismRestrict_of_extends_isIso`: such an extension of
  an isomorphism restricts to an isomorphism over the original target open.
* `AlgebraicGeometry.IsSeparated.of_comp_surjective`: separatedness descends along universally
  closed surjections; the instance of `MorphismProperty.HasOfPrecompProperty` records this.
* `AlgebraicGeometry.isAffineHom_hasOfPostcompProperty`: since affine morphisms are separated,
  `f` is affine whenever `f ≫ g` and `g` are; this gives finite limits of affine schemes over a
  base, computed in schemes.
* `AlgebraicGeometry.isSeparated_of_universallyInjective`: universally injective morphisms are
  separated.
* `AlgebraicGeometry.ext_of_dense_iUnion_range_of_isSeparated`: morphisms from a reduced scheme
  agreeing over a separated morphism are equal if they agree on a family of morphisms with dense
  images.
* `AlgebraicGeometry.ext_of_isSeparated_of_jointly_injective`: morphisms from an affine scheme
  `Spec R` (not necessarily reduced) agreeing over a separated morphism are equal if they agree
  after a jointly injective family of ring homomorphisms.
* `AlgebraicGeometry.exists_mem_eq_of_dense_iUnion_range_of_isSeparated` and its variant `'` over
  a base scheme: rigidity under a finite set of morphisms from a reduced irreducible scheme.
* `AlgebraicGeometry.Scheme.Hom.exists_ideal_le_ker_iff_points_eq_of_isSeparated` and
  `AlgebraicGeometry.Scheme.Hom.exists_ideal_le_ker_iff_points_eq`: for a separated morphism
  `s : X ⟶ S` (or a separated scheme `X`), the equalizer locus of two `A`-valued points agreeing
  over `S` is cut out by an ideal of `A`.

## References

* [M. Kisin, K. Madapusi Pera, G. Pappas, S. W. Shin, *Honda–Tate theory for Shimura varieties*]
  (KMPS22), Lemma 2.2.11.
* `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/General/Geometry/PointsOfProperSchemes.lean`
  (`New.Variety.exists_ideal_le_ker_iff_points_eq`).
* `AlgebraicGeometry.isIso_of_isDominant_of_comp_eq_id` adapts
  `QPainleve/AlgebraicGeometry/Morphisms/Separated.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X S : Scheme.{u}}

/-- **Separatedness from an open cover of the source.** If every piece `Uᵢ` of an open cover of
`X` is separated over `S`, and for distinct pieces the canonical map `Uᵢ ×_X Uⱼ ⟶ Uᵢ ×_S Uⱼ` is a
closed immersion, then `f : X ⟶ S` is separated. -/
theorem IsSeparated.of_openCover (f : X ⟶ S) (𝒰 : X.OpenCover) [∀ i, IsSeparated (𝒰.f i ≫ f)]
    (H : ∀ i j, i ≠ j → IsClosedImmersion (pullback.mapDesc (𝒰.f i) (𝒰.f j) f)) :
    IsSeparated f := by
  refine ⟨IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f f) ?_⟩
  rintro ⟨i, j⟩
  -- Over `Uᵢ ×_S Uⱼ`, the diagonal of `f` is the base change of `Uᵢ ×_X Uⱼ ⟶ Uᵢ ×_S Uⱼ`.
  have h := pullback_map_diagonal_isPullback (𝒰.f i) (𝒰.f j) f
  -- `Cover.pullbackHom` is by definition `pullback.snd`, and the pieces of `openCoverOfLeftRight`
  -- are by definition these `pullback.map`s; but its index type is `𝒰.I₀ × 𝒰.I₀` only up to
  -- unfolding `Cover.copy`, which blocks rewriting, so `change` states the unfolded goal.
  change IsClosedImmersion (pullback.snd (pullback.diagonal f)
    (pullback.map (𝒰.f i ≫ f) (𝒰.f j ≫ f) f f (𝒰.f i) (𝒰.f j) (𝟙 S) (by simp) (by simp)))
  rw [← h.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  obtain rfl | hij := eq_or_ne i j
  · -- For a single piece, the map is the diagonal of `Uᵢ ⟶ S`, up to the isomorphism
    -- `Uᵢ ≅ Uᵢ ×_X Uᵢ` given by the diagonal of the open immersion `Uᵢ ⟶ X`.
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      (pullback.diagonal (𝒰.f i))]
    convert (inferInstance : IsClosedImmersion (pullback.diagonal (𝒰.f i ≫ f))) using 1
    ext <;> simp
  · exact H i j hij

/-- The overlap of two affine schemes is closed in their fiber product if the induced
map from the tensor product of coordinate rings is surjective. -/
theorem IsClosedImmersion.pullbackLift_specMap {R A₁ A₂ A₁₂ : Type u} [CommRing R] [CommRing A₁]
    [CommRing A₂] [CommRing A₁₂] [Algebra R A₁] [Algebra R A₂] [Algebra R A₁₂]
    (f₁ : A₁ →ₐ[R] A₁₂) (f₂ : A₂ →ₐ[R] A₁₂)
    (hf : Function.Surjective (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ .all _ _))
    (w : Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A₁)) =
      Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A₂))) :
    IsClosedImmersion (pullback.lift _ _ w) := by
  -- Through `Spec A₁ ×_R Spec A₂ ≅ Spec (A₁ ⊗_R A₂)`, the overlap map is `Spec` of the
  -- multiplication `A₁ ⊗_R A₂ → A₁₂`.
  have e : pullback.lift _ _ w =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ .all _ _).toRingHom) ≫
        (pullbackSpecIso R _ _).inv := by
    apply pullback.hom_ext
    · simp only [AlgHom.toRingHom_eq_coe, Category.assoc, pullback.lift_fst,
        pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      ext
      simp
    · simp only [AlgHom.toRingHom_eq_coe, Category.assoc, pullback.lift_snd,
        pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      ext
      simp
  rw [e, MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]
  exact .spec_of_surjective _ hf

/-- A cartesian overlap is closed in the fiber product of the charts over the base
exactly when the corresponding diagonal comparison is a closed immersion. -/
theorem IsClosedImmersion.pullbackLift_iff_mapDesc {U X Y Z S : Scheme.{u}}
    {i : U ⟶ X} {j : U ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z} (p : Z ⟶ S)
    {f : X ⟶ S} {g : Y ⟶ S} (ha : a ≫ p = f) (hb : b ≫ p = g)
    (w : i ≫ a = j ≫ b) [IsIso (pullback.lift i j w)] (h : i ≫ f = j ≫ g) :
    IsClosedImmersion (pullback.lift i j h) ↔ IsClosedImmersion (pullback.mapDesc a b p) := by
  have he : pullback.lift i j w ≫ pullback.mapDesc a b p =
      pullback.lift i j h ≫ (pullback.congrHom ha hb).inv := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc, pullback.map]
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion
    _ (pullback.congrHom ha hb).inv, ← he,
    MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]

/-- **A scheme separated over a separated scheme is separated.** If `f : X ⟶ S` is separated and
`S` is a separated scheme, then so is `X`, since `X ⟶ ⊤_ Scheme` factors as `f` followed by the
separated morphism `S ⟶ ⊤_ Scheme`. For instance, a scheme proper over a field is separated. -/
theorem Scheme.IsSeparated.of_isSeparated (f : X ⟶ S) [IsSeparated f] [S.IsSeparated] :
    X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- **Separatedness descends along universally closed surjections**: if `f ≫ g` is separated and
`f : Y ⟶ X` is universally closed and surjective, then `g : X ⟶ S` is separated. Indeed `f ≫ Δ_g`
is the diagonal of `f ≫ g` followed by the universally closed map `f ×_S f`, so the diagonal `Δ_g`
of `g` has closed range; being an immersion, it is a closed immersion. -/
theorem IsSeparated.of_comp_surjective {Y : Scheme.{u}} (f : Y ⟶ X) (g : X ⟶ S)
    [IsSeparated (f ≫ g)] [UniversallyClosed f] [Surjective f] : IsSeparated g := by
  have : UniversallyClosed (f ≫ pullback.diagonal g) :=
    MorphismProperty.comp_diagonal f g ‹_› inferInstance
  have := UniversallyClosed.of_comp_surjective f (pullback.diagonal g)
  exact ⟨.of_isPreimmersion _ (pullback.diagonal g).isClosedMap.isClosed_range⟩

/-- Separatedness descends along universally closed surjections
(`IsSeparated.of_comp_surjective`). -/
instance : MorphismProperty.HasOfPrecompProperty @IsSeparated
    (@UniversallyClosed.{u} ⊓ @Surjective) where
  of_precomp f g hf (_ : IsSeparated (f ≫ g)) :=
    have : UniversallyClosed f := hf.1
    have : Surjective f := hf.2
    .of_comp_surjective f g

/-- **The canonical map `X ×_S Y ⟶ X ×_T Y` over a separated morphism is a closed immersion.**
Here `i : S ⟶ T` is separated and `f' : X ⟶ T`, `g' : Y ⟶ T` factor as `f ≫ i` and `g ≫ i`.
Mathlib's instance for `pullback.mapDesc` is the case where `f'` and `g'` are literally `f ≫ i` and
`g ≫ i`. For instance, `X ×_S Y ⟶ X × Y` is a closed immersion when `S` is a separated scheme. -/
instance isClosedImmersion_pullbackMap_id {Y T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (f' : X ⟶ T) (g' : Y ⟶ T) (i : S ⟶ T) [IsSeparated i] (h₁ : f ≫ i = 𝟙 X ≫ f')
    (h₂ : g ≫ i = 𝟙 Y ≫ g') :
    IsClosedImmersion (pullback.map f g f' g' (𝟙 X) (𝟙 Y) i h₁ h₂) := by
  obtain rfl : f' = f ≫ i := by simpa using h₁.symm
  obtain rfl : g' = g ≫ i := by simpa using h₂.symm
  exact inferInstanceAs (IsClosedImmersion (pullback.mapDesc f g i))

/-- The canonical map `X ×_S Y ⟶ X × Y` from the fibre product over `S` to the product, that is,
the fibre product over the terminal scheme. It is a closed immersion when `S` is a separated
scheme, by `isClosedImmersion_pullbackMap_id`. -/
noncomputable abbrev pullbackToProd {Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    pullback f g ⟶ pullback (terminal.from X) (terminal.from Y) :=
  pullback.map f g _ _ (𝟙 X) (𝟙 Y) (terminal.from S) (terminal.hom_ext _ _) (terminal.hom_ext _ _)

/-- The graph of a universally closed map `V ⟶ X` on an open of `Y`, restricted over
`W ⊆ Y`, is closed in `X ×[S] W` when `Y ⟶ S` is separated. -/
theorem Scheme.Opens.isClosedImmersion_pullbackLift_inf {X Y S : Scheme.{u}} (V W : Y.Opens)
    (p : V.toScheme ⟶ X) [UniversallyClosed p] (f : X ⟶ S) (g : Y ⟶ S) [IsSeparated g]
    (hp : p ≫ f = V.ι ≫ g) :
    IsClosedImmersion (pullback.lift (f := f) (g := W.ι ≫ g)
      (Y.homOfLE (inf_le_left : V ⊓ W ≤ V) ≫ p) (Y.homOfLE inf_le_right)
      (by simp [hp])) := by
  let e := (isPullback_opens_inf V W).isoPullback
  let baseChange := pullback.lift (f := f) (g := W.ι ≫ g)
    (pullback.fst (V.ι ≫ g) (W.ι ≫ g) ≫ p) (pullback.snd _ _) (by simp [hp, pullback.condition])
  have : UniversallyClosed baseChange :=
    MorphismProperty.pullbackLift_fst_snd (W.ι ≫ g) hp.symm ‹UniversallyClosed p›
  let graph := pullback.lift (f := f) (g := W.ι ≫ g)
    (Y.homOfLE (inf_le_left : V ⊓ W ≤ V) ≫ p) (Y.homOfLE inf_le_right) (by simp [hp])
  -- Pass first from the product over Y to the product over S, then base change p.
  have hgraph : graph = e.hom ≫ pullback.mapDesc V.ι W.ι g ≫ baseChange := by
    apply pullback.hom_ext <;> simp [graph, baseChange, e]
  have : UniversallyClosed graph := by
    rw [hgraph]
    infer_instance
  have : IsImmersion (graph ≫ pullback.snd f (W.ι ≫ g)) := by
    rw [pullback.lift_snd (f := f)]
    infer_instance
  have := IsImmersion.of_comp graph (pullback.snd f (W.ι ≫ g))
  exact IsClosedImmersion.of_isPreimmersion graph graph.isClosedMap.isClosed_range

/-- A section of any morphism is an immersion. -/
theorem Scheme.Hom.isImmersion_of_comp_eq_id (s : S ⟶ X) {f : X ⟶ S} (hs : s ≫ f = 𝟙 S) :
    IsImmersion s :=
  have : IsImmersion (s ≫ f) := hs ▸ inferInstance
  .of_comp s f

/-- A section of a separated morphism is a closed immersion. -/
theorem Scheme.Hom.isClosedImmersion_of_comp_eq_id (s : S ⟶ X) {f : X ⟶ S} [IsSeparated f]
    (hs : s ≫ f = 𝟙 S) : IsClosedImmersion s :=
  have : IsClosedImmersion (s ≫ f) := hs ▸ inferInstance
  .of_comp s f

/-- The equalizer of two morphisms `u v : Y ⟶ X` that agree after a separated morphism
`f : X ⟶ S` is a closed subscheme of `Y`: it is the base change of the diagonal of `f`. Mathlib's
`AlgebraicGeometry.isClosedImmersion_equalizer_ι_left` is the same statement for the equalizer in
the category of `S`-schemes; here the equalizer is taken in schemes. -/
@[stacks 01KM]
theorem isClosedImmersion_equalizer_ι {Y : Scheme.{u}} {u v : Y ⟶ X} (f : X ⟶ S) [IsSeparated f]
    (h : u ≫ f = v ≫ f) : IsClosedImmersion (equalizer.ι u v) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal f h).flip inferInstance

/-- A section of a separated morphism with dense range is surjective: it is a closed immersion,
so its range is closed as well as dense. -/
theorem surjective_of_isDominant_of_comp_eq_id {Y : Scheme.{u}} {s : X ⟶ Y} {r : Y ⟶ X}
    [IsSeparated r] [IsDominant s] (hsr : s ≫ r = 𝟙 X) : Surjective s := by
  have := s.isClosedImmersion_of_comp_eq_id hsr
  exact surjective_of_isDominant_of_isClosed_range s s.isClosedEmbedding.isClosed_range

/-- A separated morphism `r` with reduced source and a section `s` with dense range is an
isomorphism with inverse `s`. -/
theorem isIso_of_isDominant_of_comp_eq_id {Y : Scheme.{u}} {s : X ⟶ Y} {r : Y ⟶ X}
    [IsReduced Y] [IsSeparated r] [IsDominant s] (hsr : s ≫ r = 𝟙 X) : IsIso r :=
  ⟨s, ext_of_isDominant_of_isSeparated r (by simp [hsr]) s (by simp [reassoc_of% hsr]), hsr⟩

/-- Morphisms `f g : X ⟶ Y` agreeing over a separated `s : Y ⟶ Z` and after a dominant
`ι : W ⟶ X` agree on the points of `X`. Unlike `AlgebraicGeometry.ext_of_isDominant_of_isSeparated`,
`X` need not be reduced: the equalizer of `f` and `g` is a closed subscheme containing the dense
range of `ι`, so it is surjective. -/
theorem apply_eq_apply_of_isDominant_of_isSeparated {Y Z W : Scheme.{u}} {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s) (ι : W ⟶ X) [IsDominant ι]
    (hU : ι ≫ f = ι ≫ g) (x : X) : f x = g x := by
  have := isClosedImmersion_equalizer_ι s h
  have : IsDominant (equalizer.lift ι hU ≫ equalizer.ι f g) := by rwa [equalizer.lift_ι]
  have := IsDominant.of_comp (equalizer.lift ι hU) (equalizer.ι f g)
  obtain ⟨e, rfl⟩ := (surjective_of_isDominant_of_isClosed_range (equalizer.ι f g)
    (equalizer.ι f g).isClosedEmbedding.isClosed_range).surj x
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.condition]

/-- If `f ≫ g` and `g` are affine, then so is `f`, because affine morphisms are separated. -/
instance isAffineHom_hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty @IsAffineHom @IsAffineHom :=
  .of_le _ @IsSeparated fun _ _ _ _ ↦ inferInstance

/-- A universally injective morphism is separated, since it is injective on points
(`AlgebraicGeometry.isSeparated_of_injective`). -/
instance (priority := 900) isSeparated_of_universallyInjective (f : X ⟶ S)
    [UniversallyInjective f] : IsSeparated f :=
  isSeparated_of_injective f f.injective

section Rigidity

variable {Y Z : Scheme.{u}}

/-- **Morphisms agreeing on a dense family of points are equal.** Let `X` be reduced and let
`f g : X ⟶ Y` agree over some separated `s : Y ⟶ Z`. If `γ i ≫ f = γ i ≫ g` for a family of
morphisms `γ i : T i ⟶ X` whose images together are dense, then `f = g`.

This generalizes `AlgebraicGeometry.ext_of_fromSpecResidueField_eq`, which tests on the canonical
residue-field points: here the test points may be arbitrary, for instance rational points
`Spec k ⟶ X` of a scheme over a field `k`. The proof adapts that of
`AlgebraicGeometry.ext_of_fromSpecResidueField_eq` in Mathlib. -/
theorem ext_of_dense_iUnion_range_of_isSeparated [IsReduced X] {f g : X ⟶ Y} (s : Y ⟶ Z)
    [IsSeparated s] (h : f ≫ s = g ≫ s) {ι : Type*} {T : ι → Scheme.{u}} (γ : ∀ i, T i ⟶ X)
    (hγ : Dense (⋃ i, Set.range (γ i))) (hfg : ∀ i, γ i ≫ f = γ i ≫ g) : f = g := by
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated s h (equalizer.ι f g) (equalizer.condition _ _)
  refine ⟨hγ.mono ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
  exact ⟨equalizer.lift (γ i) (hfg i) t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩

/-- Morphisms `u, v : Spec R ⟶ X` agreeing over a separated `f : X ⟶ Y` are equal if they agree
after a jointly injective family of ring homomorphisms `g i : R ⟶ S i`. -/
theorem ext_of_isSeparated_of_jointly_injective (f : X ⟶ Y) [IsSeparated f]
    {R : CommRingCat.{u}} {u v : Spec R ⟶ X} (h : u ≫ f = v ≫ f) {ι : Type*}
    {S : ι → CommRingCat.{u}} (g : ∀ i, R ⟶ S i) (hg : ∀ r : R, (∀ i, g i r = 0) → r = 0)
    (huv : ∀ i, Spec.map (g i) ≫ u = Spec.map (g i) ≫ v) : u = v := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (isClosedImmersion_equalizer_ι f h)
  have hI : I = ⊥ := by
    refine le_bot_iff.mp fun r hr ↦ hg r fun i ↦ ?_
    let k := equalizer.lift (Spec.map (g i)) (huv i) ≫ e.hom
    have hk : k ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = Spec.map (g i) := by
      rw [Category.assoc, ← he, equalizer.lift_ι]
    have hpre : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage k = g i :=
      Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, hk])
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hr] using (congrArg (fun φ : R ⟶ S i ↦ φ r) hpre).symm
  subst hI
  have hmk : CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R)) =
      (RingEquiv.quotientBot R).toCommRingCatIso.inv := by
    ext r
    simp [RingEquiv.quotientBot_symm_mk]
  have : IsIso (equalizer.ι u v) := by rw [he, hmk]; infer_instance
  rw [← cancel_epi (equalizer.ι u v), equalizer.condition]

/-- **Rigidity under a finite set of morphisms.** Let `X` be reduced and irreducible, `W` a finite
set of morphisms `X ⟶ Y` agreeing with `f` over some separated `s : Y ⟶ Z`, and `γ i : T i ⟶ X` a
family of morphisms whose images together are dense. If `f` agrees with some member of `W` on each
`γ i`, then `f` is a member of `W`.

The member may depend on `i`; the conclusion is that one member works everywhere. Typically `X`
is an algebraic torus over a field `k`, the `γ i` are a Zariski-dense set of `k`-points, and `W` a
finite group of automorphisms (KMPS22, Lemma 2.2.11). Reducedness is needed: on
`Spec k[ε]/(ε²)`, `ε ↦ 2ε` fixes the unique point. So is separatedness: on the affine line with
doubled origin, exchanging the origins fixes the dense punctured line. -/
theorem exists_mem_eq_of_dense_iUnion_range_of_isSeparated [IsReduced X] [IrreducibleSpace X]
    (s : Y ⟶ Z) [IsSeparated s] (f : X ⟶ Y) {W : Set (X ⟶ Y)} (hW : W.Finite)
    (hWs : ∀ w ∈ W, w ≫ s = f ≫ s) {ι : Type*} {T : ι → Scheme.{u}} (γ : ∀ i, T i ⟶ X)
    (hγ : Dense (⋃ i, Set.range (γ i))) (hfγ : ∀ i, ∃ w ∈ W, γ i ≫ f = γ i ≫ w) :
    ∃ w ∈ W, f = w := by
  classical
  -- The points of the family on which `f` agrees with `w`.
  let A (w : X ⟶ Y) : Set X := ⋃ i : {i // γ i ≫ f = γ i ≫ w}, Set.range (γ i)
  have hcover : (Set.univ : Set X) ⊆ ⋃₀ ↑(hW.toFinset.image fun w ↦ closure (A w)) := by
    rw [← hγ.closure_eq, Finset.coe_image, Set.sUnion_image, Set.Finite.coe_toFinset,
      ← hW.closure_biUnion]
    refine closure_mono (Set.iUnion_subset fun i ↦ ?_)
    obtain ⟨w, hw, hiw⟩ := hfγ i
    exact (Set.subset_iUnion_of_subset ⟨i, hiw⟩ subset_rfl).trans
      (Set.subset_biUnion_of_mem (u := A) hw)
  obtain ⟨_, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X) _ (by simp) hcover
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  rw [Set.Finite.mem_toFinset] at hw
  exact ⟨w, hw, ext_of_dense_iUnion_range_of_isSeparated s (hWs w hw).symm
    (fun i : {i // γ i ≫ f = γ i ≫ w} ↦ γ i) (fun x ↦ hsub (Set.mem_univ x)) fun i ↦ i.property⟩

variable (S) in
/-- **Rigidity under a finite set of `S`-morphisms.** Let `X` be a reduced, irreducible
`S`-scheme and `Y` a separated `S`-scheme, for instance over `S = Spec k` for a field `k`. If an
`S`-morphism `f : X ⟶ Y` agrees, on each member of a family of morphisms `γ i : T i ⟶ X` with
dense images, with some member of a finite set `W` of `S`-morphisms, then `f` is a member of `W`.
See `exists_mem_eq_of_dense_iUnion_range_of_isSeparated`. -/
theorem exists_mem_eq_of_dense_iUnion_range_of_isSeparated' [X.Over S] [Y.Over S] [IsReduced X]
    [IrreducibleSpace X] [IsSeparated (Y ↘ S)] (f : X ⟶ Y) [f.IsOver S] {W : Set (X ⟶ Y)}
    (hW : W.Finite) (hWS : ∀ w ∈ W, w.IsOver S) {ι : Type*} {T : ι → Scheme.{u}}
    (γ : ∀ i, T i ⟶ X) (hγ : Dense (⋃ i, Set.range (γ i)))
    (hfγ : ∀ i, ∃ w ∈ W, γ i ≫ f = γ i ≫ w) : ∃ w ∈ W, f = w :=
  exists_mem_eq_of_dense_iUnion_range_of_isSeparated (Y ↘ S) f hW
    (fun w hw ↦ by have := hWS w hw; simp) γ hγ hfγ

end Rigidity

/-- For two `A`-valued points of `X` agreeing after a separated morphism `s : X ⟶ S`, there is an
ideal `I` of `A` such that the points agree after `f : A ⟶ B` iff `I ≤ RingHom.ker f.hom`. -/
theorem Scheme.Hom.exists_ideal_le_ker_iff_points_eq_of_isSeparated {X S : Scheme} (s : X ⟶ S)
    [IsSeparated s] {A : CommRingCat} (x y : Spec A ⟶ X) (h : x ≫ s = y ≫ s) :
    ∃ I : Ideal A, ∀ (B : CommRingCat) (f : A ⟶ B),
      Spec.map f ≫ x = Spec.map f ≫ y ↔ I ≤ RingHom.ker f.hom := by
  obtain ⟨I, -, hI⟩ :=
    Scheme.Hom.exists_ideal_le_ker_iff_factors (pullback.diagonal s) (pullback.lift x y h)
  refine ⟨I, fun B f ↦ Iff.trans ⟨?_, ?_⟩ (hI f.hom).symm⟩
  · intro hxy
    exact ⟨Spec.map f ≫ x, by apply pullback.hom_ext <;> simp [hxy]⟩
  · rintro ⟨l, hl⟩
    have h1 := congrArg (· ≫ pullback.fst s s) hl
    have h2 := congrArg (· ≫ pullback.snd s s) hl
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id] at h1 h2
    exact h1.symm.trans h2

/-- For two `A`-valued points of a separated scheme `X`, there is an ideal `I` of `A` such that
the points agree after `f : A ⟶ B` iff `I ≤ RingHom.ker f.hom`. -/
theorem Scheme.Hom.exists_ideal_le_ker_iff_points_eq {X : Scheme} [X.IsSeparated]
    {A : CommRingCat} (x y : Spec A ⟶ X) :
    ∃ I : Ideal A, ∀ (B : CommRingCat) (f : A ⟶ B),
      Spec.map f ≫ x = Spec.map f ≫ y ↔ I ≤ RingHom.ker f.hom :=
  exists_ideal_le_ker_iff_points_eq_of_isSeparated (terminal.from X) x y (terminal.hom_ext _ _)

/-! ### Preimage of an open under a separated extension -/

namespace Scheme

section PreimageInterior

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S) [IsSeparated sX']

/-- If `φExt : V' ⟶ X` extends `φ : U' ⟶ U` along `U' ≤ V'`, then `V'.ι⁻¹(U') ≤ φExt⁻¹(U)`. -/
theorem le_preimage_of_homOfLE_comp_eq {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    V'.ι ⁻¹ᵁ U' ≤ φExt ⁻¹ᵁ U := by
  rw [← Scheme.opensRange_homOfLE hU'V']
  intro x hx
  obtain ⟨u, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hext, Scheme.Hom.comp_apply]
  exact (Opens.range_ι U).le (Set.mem_range_self (φ u))

/-- Inclusion from `U'` into `φExt⁻¹(U)` induced by the extension `φExt`. -/
private noncomputable def liftToPreimage {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    U'.toScheme ⟶ (φExt ⁻¹ᵁ U).toScheme :=
  IsOpenImmersion.lift (φExt ⁻¹ᵁ U).ι (X'.homOfLE hU'V') (by
    rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE, Opens.range_ι]
    exact le_preimage_of_homOfLE_comp_eq hU'V' hext)

@[reassoc]
private theorem liftToPreimage_comp_ι {U' V' : X'.Opens} (hU'V' : U' ≤ V') {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    liftToPreimage hU'V' hext ≫ (φExt ⁻¹ᵁ U).ι = X'.homOfLE hU'V' :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc]
private theorem liftToPreimage_comp_morphismRestrict {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    {U : X.Opens} {φ : U'.toScheme ⟶ U.toScheme} {φExt : V'.toScheme ⟶ X}
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    liftToPreimage hU'V' hext ≫ (φExt ∣_ U) = φ := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
    liftToPreimage_comp_ι_assoc, hext]

/-- The lift `U' ⟶ φExt⁻¹(U)` is dominant when `U'` is dense in `V'`. -/
private theorem isDominant_liftToPreimage {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens} {φ : U'.toScheme ⟶ U.toScheme}
    {φExt : V'.toScheme ⟶ X} (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    IsDominant (liftToPreimage hU'V' hext) := by
  have : IsDominant (liftToPreimage hU'V' hext ≫ (φExt ⁻¹ᵁ U).ι) := by
    rwa [liftToPreimage_comp_ι]
  exact IsDominant.of_comp_of_isOpenImmersion _ (φExt ⁻¹ᵁ U).ι

omit [IsSeparated sX'] in
/-- The two morphisms `φExt⁻¹(U) ⟶ X'` induced by the extension and the inclusion agree over `S`
and after the lift of `U'`. -/
private theorem morphismRestrict_comp_eq_ι_aux {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    {U : X.Opens} {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ X'}
    (hψ : ψ ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = U'.ι)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    ((φExt ∣_ U) ≫ ψ) ≫ sX' = ((φExt ⁻¹ᵁ U).ι ≫ V'.ι) ≫ sX' ∧
      liftToPreimage hU'V' hext ≫ (φExt ∣_ U) ≫ ψ =
        liftToPreimage hU'V' hext ≫ (φExt ⁻¹ᵁ U).ι ≫ V'.ι := by
  constructor
  · rw [Category.assoc, hψ, ← Category.assoc (φExt ∣_ U), morphismRestrict_ι,
      Category.assoc, hφExt, Category.assoc]
  · rw [liftToPreimage_comp_morphismRestrict_assoc, hφψ,
      liftToPreimage_comp_ι_assoc, Scheme.homOfLE_ι]

/-- If `U' ≤ V'` is dense in `V'` and `X'` is separated over `S`, an `S`-extension `φExt` of
`φ : U' ⟶ U` with an `S`-left inverse `ψ : U ⟶ U'` satisfies `φExt⁻¹(U) = V'.ι⁻¹(U')`. -/
theorem preimage_eq_of_comp_eq_id {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    φExt ⁻¹ᵁ U = V'.ι ⁻¹ᵁ U' := by
  refine le_antisymm (fun w hw ↦ ?_) (le_preimage_of_homOfLE_comp_eq hU'V' hext)
  let w' : (φExt ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have := isDominant_liftToPreimage hU'V' hU' hext
  have h := morphismRestrict_comp_eq_ι_aux sX' sX hU'V' hψ
    (by rw [← Category.assoc, hφψ, Category.id_comp]) hφExt hext
  have hpt := apply_eq_apply_of_isDominant_of_isSeparated sX' h.1 _ h.2 w'
  have hmem : V'.ι ((φExt ⁻¹ᵁ U).ι w') ∈ (U' : Set X') := by
    rw [← Scheme.Hom.comp_apply, ← hpt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (ψ ((φExt ∣_ U) w')).property
  simpa only [Scheme.Hom.mem_preimage, Opens.ι_apply (φExt ⁻¹ᵁ U) w', w', SetLike.mem_coe]
    using hmem

/-- The canonical isomorphism `U' ≅ φExt⁻¹(U)` induced by `preimage_eq_of_comp_eq_id`. -/
noncomputable def isoPreimageOfCompEqId {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    U'.toScheme ≅ (φExt ⁻¹ᵁ U).toScheme :=
  IsOpenImmersion.isoOfRangeEq (X'.homOfLE hU'V') (φExt ⁻¹ᵁ U).ι (by
    rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE, Opens.range_ι,
      preimage_eq_of_comp_eq_id sX' sX hU'V' hU' hψ hφψ hφExt hext])

/-- The canonical preimage isomorphism lifts the inclusion `U' ⟶ V'`. -/
@[reassoc (attr := simp)]
theorem isoPreimageOfCompEqId_hom_comp_ι {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} {ψ : U.toScheme ⟶ U'.toScheme}
    (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX) (hφψ : φ ≫ ψ = 𝟙 U'.toScheme)
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    (isoPreimageOfCompEqId sX' sX hU'V' hU' hψ hφψ hφExt hext).hom ≫ (φExt ⁻¹ᵁ U).ι =
      X'.homOfLE hU'V' :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The canonical preimage isomorphism identifies the restricted extension with `φ`. -/
@[reassoc (attr := simp)]
theorem isoPreimageOfCompEqId_hom_comp_morphismRestrict {U' V' : X'.Opens}
    (hU'V' : U' ≤ V') (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme}
    {ψ : U.toScheme ⟶ U'.toScheme} (hψ : ψ ≫ U'.ι ≫ sX' = U.ι ≫ sX)
    (hφψ : φ ≫ ψ = 𝟙 U'.toScheme) {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    (isoPreimageOfCompEqId sX' sX hU'V' hU' hψ hφψ hφExt hext).hom ≫ (φExt ∣_ U) = φ := by
  have hhom : (isoPreimageOfCompEqId sX' sX hU'V' hU' hψ hφψ hφExt hext).hom =
      liftToPreimage hU'V' hext := by
    rw [← cancel_mono (φExt ⁻¹ᵁ U).ι, isoPreimageOfCompEqId_hom_comp_ι, liftToPreimage_comp_ι]
  rw [hhom, liftToPreimage_comp_morphismRestrict]

/-- An `S`-extension `φExt` of an isomorphism `φ : U' ⟶ U` from an open dense in `V'`
restricts to an isomorphism `φExt⁻¹(U) ⟶ U` when `X'` is separated over `S`. -/
theorem isIso_morphismRestrict_of_extends_isIso {U' V' : X'.Opens} (hU'V' : U' ≤ V')
    (hU' : IsDominant (X'.homOfLE hU'V')) {U : X.Opens}
    {φ : U'.toScheme ⟶ U.toScheme} [IsIso φ]
    {φExt : V'.toScheme ⟶ X} (hφExt : φExt ≫ sX = V'.ι ≫ sX')
    (hext : X'.homOfLE hU'V' ≫ φExt = φ ≫ U.ι) :
    IsIso (φExt ∣_ U) := by
  have hψ : inv φ ≫ U'.ι ≫ sX' = U.ι ≫ sX := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← hext, Category.assoc, hφExt, Scheme.homOfLE_ι_assoc]
  let e := isoPreimageOfCompEqId sX' sX hU'V' hU' hψ (IsIso.hom_inv_id φ) hφExt hext
  have h : φExt ∣_ U = e.inv ≫ φ := by
    rw [← isoPreimageOfCompEqId_hom_comp_morphismRestrict sX' sX hU'V' hU' hψ
      (IsIso.hom_inv_id φ) hφExt hext, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

end PreimageInterior

end Scheme

/-- If the second morphism has affine diagonal, affineness of the composite implies
affineness of the first morphism. -/
theorem IsAffineHom.of_comp_of_affine_diagonal {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsAffineHom (f ≫ g)] [IsAffineHom (pullback.diagonal g)] : IsAffineHom f := by
  let P : MorphismProperty Scheme.{u} := @IsAffineHom
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal (P := P)).2 le_rfl
  have hg : P.diagonal g := ‹IsAffineHom (pullback.diagonal g)›
  have hfg : P (f ≫ g) := ‹IsAffineHom (f ≫ g)›
  exact P.of_postcomp f g hg hfg

/-- An affine diagonal remains affine after base change. -/
theorem IsAffineHom.diagonal_of_isPullback {X X' S S' : Scheme.{u}}
    {f : X ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ S}
    [IsAffineHom (pullback.diagonal f)] (H : IsPullback g' f' f g) :
    IsAffineHom (pullback.diagonal f') := by
  let P : MorphismProperty Scheme.{u} := @IsAffineHom
  have := MorphismProperty.IsStableUnderBaseChange.diagonal (P := P)
  exact MorphismProperty.of_isPullback (P := P.diagonal) H
    (inferInstanceAs (IsAffineHom (pullback.diagonal f)))

/-- Two relatively affine opens of a morphism with affine diagonal have relatively affine
intersection. -/
theorem IsAffineHom.inf_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)] (V W : X.Opens)
    [IsAffineHom (V.ι ≫ f)] [IsAffineHom (W.ι ≫ f)] : IsAffineHom ((V ⊓ W).ι ≫ f) := by
  have : IsAffineHom W.ι := IsAffineHom.of_comp_of_affine_diagonal W.ι f
  have : IsAffineHom (X.homOfLE (inf_le_left : V ⊓ W ≤ V)) :=
    MorphismProperty.of_isPullback (isPullback_opens_inf V W).flip inferInstance
  rw [← X.homOfLE_ι (inf_le_left : V ⊓ W ≤ V), Category.assoc]
  infer_instance

/-- A nonempty finite intersection of relatively affine opens of a morphism with affine diagonal is
relatively affine. -/
theorem IsAffineHom.finset_inf_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom (pullback.diagonal f)]
    {β : Type*} (V : β → X.Opens) (hV : ∀ j, IsAffineHom ((V j).ι ≫ f))
    (s : Finset β) (hs : s.Nonempty) : IsAffineHom ((s.inf V).ι ≫ f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    rw [Finset.inf_singleton]
    exact hV j
  | cons j s hj _ ih =>
    have := hV j
    rw [Finset.inf_cons]
    exact IsAffineHom.inf_comp f (V j) (s.inf V)

end AlgebraicGeometry
