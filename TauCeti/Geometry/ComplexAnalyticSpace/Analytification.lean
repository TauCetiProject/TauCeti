/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Gluing
public import TauCeti.Geometry.RingedSpace.OpenImmersion
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic

/-!
# Analytifications glue along open covers

Let `S` be a locally ringed space over `ℂ`, for instance a complex scheme. An *analytification* of
`S` is a complex analytic space `B` with a morphism `φ : B ⟶ S` over `ℂ` through which every
morphism from a complex analytic space to `S` factors uniquely; in other words, `B` represents the
functor `T ↦ Hom_ℂ(T, S)` on complex analytic spaces. This file shows that having an
analytification is a local property of `S`: it passes to open subspaces, and `S` has an
analytification as soon as it is covered by open subspaces which have one. This is the step which
reduces the analytification of schemes locally of finite type over `ℂ` to that of affine schemes.

The local statement is phrased inside `S`. For an open subset `W` of `S`, the predicate
`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn φ W` says that `φ : B ⟶ S` has image in `W` and
that every morphism from a complex analytic space to `S` with image in `W` factors uniquely
through `φ`. If `φ i : U i ⟶ S` are analytifications of open subsets `W i`, then the part of
`U i` over `W j` and the part of `U j` over `W i` are both analytifications of `W i ⊓ W j`, so they
are canonically isomorphic over `S`. Uniqueness gives the cocycle condition, and the glued space is
an analytification of `⨆ i, W i`. No finiteness, separatedness or noetherian hypothesis is needed.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn φ W`: the morphism `φ : B ⟶ S` over `ℂ`
  exhibits the complex analytic space `B` as the analytification of the open subset `W` of `S`.
* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.representableBy`: an analytification of all of
  `S` represents `T ↦ Hom_ℂ(T, S)`.
* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.uniqueUpToIso`: the canonical isomorphism
  over `S` between two analytifications of the same open subset.

## Main results

* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.restrict`: if `B` is the analytification of `W`
  and `W' ≤ W`, then the open subspace of `B` over `W'` is the analytification of `W'`.
* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.isOpenImmersion_of_comp_eq` and
  `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.range_eq_preimage_of_comp_eq`: if `B` and `C`
  are the analytifications of `W` and `W'`, then a morphism `C ⟶ B` over `S` is an open immersion
  onto the preimage of `W'`.
* `TauCeti.ComplexAnalyticSpace.exists_isAnalytificationOn_iSup`: if every `W i` has an
  analytification, then so does `⨆ i, W i`.
* `TauCeti.ComplexAnalyticSpace.rightAdjointObjIsDefined_of_isOpenImmersion`: an open subspace of a
  space which has an analytification has one.
* `TauCeti.ComplexAnalyticSpace.rightAdjointObjIsDefined_iff_forall_exists_isOpenImmersion`:
  having an analytification is local on `S`.

The last two are stated with Mathlib's `CategoryTheory.Functor.rightAdjointObjIsDefined` for the
inclusion of complex analytic spaces into locally ringed spaces over `ℂ`, so that
`CategoryTheory.Functor.partialRightAdjoint` provides the analytification functor on the full
subcategory of those `S` which have an analytification.

## References

* Alexander Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1.
-/

public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti

namespace ComplexAnalyticSpace

variable {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}
  {B : ComplexAnalyticSpace.{u}}

/-- The morphism `φ : B ⟶ S` over `ℂ` exhibits the complex analytic space `B` as the
**analytification of the open subset `W`** of `S`: its image lies in `W`, and every morphism over
`ℂ` from a complex analytic space to `S` with image in `W` factors uniquely through `φ`. For
`W = ⊤` this says that `B` is the analytification of `S`
(`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.representableBy`). -/
structure IsAnalytificationOn (φ : B.obj ⟶ S) (W : Opens S.left) : Prop where
  /-- The image of `φ` lies in `W`. -/
  range_subset : Set.range φ.left.base ⊆ (W : Set S.left)
  /-- A morphism to `B` is determined by its composite with `φ`. -/
  hom_ext : ∀ ⦃T : ComplexAnalyticSpace.{u}⦄ (a b : T ⟶ B), a.hom ≫ φ = b.hom ≫ φ → a = b
  /-- A morphism to `S` with image in `W` factors through `φ`. -/
  exists_hom : ∀ ⦃T : ComplexAnalyticSpace.{u}⦄ (f : T.obj ⟶ S),
    Set.range f.left.base ⊆ (W : Set S.left) → ∃ l : T ⟶ B, l.hom ≫ φ = f

namespace IsAnalytificationOn

variable {φ : B.obj ⟶ S} {W W' : Opens S.left} {C : ComplexAnalyticSpace.{u}} {ψ : C.obj ⟶ S}

/-- **Analytifications restrict to open subsets.** If `φ : B ⟶ S` is the analytification of `W`,
then the open subspace of `B` over a smaller open subset `W'` is the analytification of `W'`. -/
theorem restrict (h : IsAnalytificationOn φ W) (hW : W' ≤ W) :
    IsAnalytificationOn ((B.ofRestrict ((Opens.map φ.left.base).obj W')).hom ≫ φ) W' where
  range_subset := range_ofRestrict_comp_subset φ W'
  hom_ext T a b hab := by
    have e : a ≫ B.ofRestrict ((Opens.map φ.left.base).obj W') =
        b ≫ B.ofRestrict ((Opens.map φ.left.base).obj W') :=
      h.hom_ext _ _ (by simpa using hab)
    have hr : Set.range (a ≫ B.ofRestrict ((Opens.map φ.left.base).obj W')).hom.left.base ⊆
        φ.left.base ⁻¹' (W' : Set S.left) := by
      rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left]
      exact (LocallyRingedSpace.range_comp_base_subset _ _).trans
        (range_ofRestrict_hom_left_base B _).le
    exact (eq_restrictLift _ hr a rfl).trans (eq_restrictLift _ hr b e.symm).symm
  exists_hom T f hf := by
    obtain ⟨l, rfl⟩ := h.exists_hom f (hf.trans hW)
    have hl : Set.range l.hom.left.base ⊆ φ.left.base ⁻¹' (W' : Set S.left) := by
      rwa [LocallyRingedSpace.range_base_subset_preimage_iff, ← Over.comp_left]
    obtain ⟨m, rfl⟩ : ∃ m, m ≫ B.ofRestrict ((Opens.map φ.left.base).obj W') = l :=
      ⟨restrictLift l hl, restrictLift_comp_ofRestrict l hl⟩
    exact ⟨m, (Category.assoc _ _ _).symm⟩

/-- **Uniqueness of analytifications.** Two analytifications of the same open subset of `S` are
canonically isomorphic; the isomorphism lies over `S` (`uniqueUpToIso_hom_comp`,
`uniqueUpToIso_inv_comp`). -/
def uniqueUpToIso (h : IsAnalytificationOn φ W) (h' : IsAnalytificationOn ψ W) : B ≅ C where
  hom := (h'.exists_hom φ h.range_subset).choose
  inv := (h.exists_hom ψ h'.range_subset).choose
  hom_inv_id := h.hom_ext _ _ <| by
    simp [(h.exists_hom ψ h'.range_subset).choose_spec,
      (h'.exists_hom φ h.range_subset).choose_spec]
  inv_hom_id := h'.hom_ext _ _ <| by
    simp [(h.exists_hom ψ h'.range_subset).choose_spec,
      (h'.exists_hom φ h.range_subset).choose_spec]

/-- The isomorphism between two analytifications of `W` commutes with the morphisms to `S`. -/
@[reassoc (attr := simp)]
theorem uniqueUpToIso_hom_comp (h : IsAnalytificationOn φ W) (h' : IsAnalytificationOn ψ W) :
    (h.uniqueUpToIso h').hom.hom ≫ ψ = φ :=
  (h'.exists_hom φ h.range_subset).choose_spec

/-- The inverse of the isomorphism between two analytifications of `W` commutes with the morphisms
to `S`. -/
@[reassoc (attr := simp)]
theorem uniqueUpToIso_inv_comp (h : IsAnalytificationOn φ W) (h' : IsAnalytificationOn ψ W) :
    (h.uniqueUpToIso h').inv.hom ≫ φ = ψ :=
  (h.exists_hom ψ h'.range_subset).choose_spec

/-- If `B` is the analytification of `W` and `C` that of a smaller open subset `W'`, then a
morphism `l : C ⟶ B` over `S` is the identification of `C` with the open subspace of `B` over `W'`,
followed by the inclusion. -/
theorem uniqueUpToIso_restrict_hom_comp_ofRestrict (h : IsAnalytificationOn φ W)
    (h' : IsAnalytificationOn ψ W') (hW : W' ≤ W) (l : C ⟶ B) (hl : l.hom ≫ φ = ψ) :
    (h'.uniqueUpToIso (h.restrict hW)).hom ≫ B.ofRestrict ((Opens.map φ.left.base).obj W') = l :=
  h.hom_ext _ _ <| by
    rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, uniqueUpToIso_hom_comp, hl]

/-- An analytification `ψ : C ⟶ S` of `W'` whose image lies in `W` is also the analytification of
`W ⊓ W'`. -/
theorem inf_of_range_subset (h' : IsAnalytificationOn ψ W')
    (hr : Set.range ψ.left.base ⊆ (W : Set S.left)) : IsAnalytificationOn ψ (W ⊓ W') where
  range_subset := Set.subset_inter hr h'.range_subset
  hom_ext := h'.hom_ext
  exists_hom _ f hf := h'.exists_hom f (hf.trans Set.inter_subset_right)

/-- If `l : C ⟶ B` is a morphism over `S` between the analytifications of `W'` and `W`, then `C` is
also the analytification of `W ⊓ W'`. -/
private theorem inf_of_comp_eq (h : IsAnalytificationOn φ W) (h' : IsAnalytificationOn ψ W')
    (l : C ⟶ B) (hl : l.hom ≫ φ = ψ) : IsAnalytificationOn ψ (W ⊓ W') :=
  h'.inf_of_range_subset <| by
    rw [← hl, Over.comp_left]
    exact (LocallyRingedSpace.range_comp_base_subset _ _).trans h.range_subset

/-- A morphism `C ⟶ B` over `S` between the analytifications of open subsets `W'` and `W` of `S` is
an open immersion. Its image is the preimage of `W'` (`range_eq_preimage_of_comp_eq`). -/
theorem isOpenImmersion_of_comp_eq (h : IsAnalytificationOn φ W)
    (h' : IsAnalytificationOn ψ W') (l : C ⟶ B) (hl : l.hom ≫ φ = ψ) :
    LocallyRingedSpace.IsOpenImmersion l.hom.left := by
  rw [← h.uniqueUpToIso_restrict_hom_comp_ofRestrict (h.inf_of_comp_eq h' l hl) inf_le_left l hl,
    ObjectProperty.FullSubcategory.comp_hom, Over.comp_left]
  infer_instance

/-- The image of a morphism `C ⟶ B` over `S` between the analytifications of open subsets `W'` and
`W` of `S` is the preimage of `W'` in `B`. -/
theorem range_eq_preimage_of_comp_eq (h : IsAnalytificationOn φ W)
    (h' : IsAnalytificationOn ψ W') (l : C ⟶ B) (hl : l.hom ≫ φ = ψ) :
    Set.range l.hom.left.base = φ.left.base ⁻¹' (W' : Set S.left) := by
  have h'' := h.inf_of_comp_eq h' l hl
  have hW : φ.left.base ⁻¹' ((W ⊓ W' : Opens S.left) : Set S.left) =
      φ.left.base ⁻¹' (W' : Set S.left) :=
    Set.ext fun x ↦ and_iff_right (h.range_subset ⟨x, rfl⟩)
  rw [← h.uniqueUpToIso_restrict_hom_comp_ofRestrict h'' inf_le_left l hl,
    ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, ← hW]
  -- The isomorphism of underlying locally ringed spaces, with inverse the left factor.
  let e := (IsComplexAnalyticSpace.ι ⋙ Over.forget _).mapIso
    (h''.uniqueUpToIso (h.restrict inf_le_left)).symm
  have he : (h''.uniqueUpToIso (h.restrict inf_le_left)).hom.hom.left = e.inv := by
    rw [Functor.mapIso_inv, Iso.symm_inv, Functor.comp_map, ObjectProperty.ι_map, Over.forget_map]
  rw [he, LocallyRingedSpace.range_iso_inv_comp, range_ofRestrict_hom_left_base, Opens.map_coe]

/-- A morphism of locally ringed spaces which factors through the analytification of `W` has image
in `W`. -/
private theorem range_comp_subset (h : IsAnalytificationOn φ W) {Q : LocallyRingedSpace.{u}}
    (o : Q ⟶ B.obj.left) : Set.range (o ≫ φ.left).base ⊆ (W : Set S.left) :=
  (LocallyRingedSpace.range_comp_base_subset _ _).trans h.range_subset

/-- Uniqueness of lifts for morphisms of locally ringed spaces out of an open subspace `Q` of a
complex analytic space. Here `Q` is not bundled as a complex analytic space, as is convenient for
the overlaps in glue data. -/
private theorem left_ext_aux (h : ∀ ⦃T : ComplexAnalyticSpace.{u}⦄ (a b : T ⟶ B),
    a.hom ≫ φ = b.hom ≫ φ → a = b) {T : ComplexAnalyticSpace.{u}}
    {Q : LocallyRingedSpace.{u}} (o : Q ⟶ T.obj.left) [LocallyRingedSpace.IsOpenImmersion o]
    {a b : Q ⟶ B.obj.left} (hab : a ≫ φ.left = b ≫ φ.left)
    (ho : o ≫ T.obj.hom = a ≫ B.obj.hom) : a = b := by
  have hb : b ≫ B.obj.hom = o ≫ T.obj.hom := by
    rw [ho, ← Over.w φ, reassoc_of% hab]
  let a' : ofOpenImmersion o ⟶ B := ObjectProperty.homMk (Over.homMk a ho.symm)
  let b' : ofOpenImmersion o ⟶ B := ObjectProperty.homMk (Over.homMk b hb)
  exact congrArg (fun k ↦ k.hom.left) (h a' b' (Over.OverMorphism.ext hab))

/-- Existence of lifts for morphisms of locally ringed spaces out of an open subspace `Q` of a
complex analytic space. -/
private theorem exists_left (h : IsAnalytificationOn φ W) {T : ComplexAnalyticSpace.{u}}
    {Q : LocallyRingedSpace.{u}} (o : Q ⟶ T.obj.left) [LocallyRingedSpace.IsOpenImmersion o]
    (f : Q ⟶ S.left) (hf : Set.range f.base ⊆ (W : Set S.left))
    (ho : o ≫ T.obj.hom = f ≫ S.hom) : ∃ l : Q ⟶ B.obj.left, l ≫ φ.left = f := by
  obtain ⟨l, hl⟩ := h.exists_hom (T := ofOpenImmersion o) (Over.homMk f ho.symm) hf
  exact ⟨l.hom.left, congrArg (fun k ↦ k.left) hl⟩

end IsAnalytificationOn

/-! ### Gluing analytifications of open subsets -/

section Glue

variable {ι : Type u} {U : ι → ComplexAnalyticSpace.{u}} {φ : ∀ i, (U i).obj ⟶ S}
  {W : ι → Opens S.left} (h : ∀ i, IsAnalytificationOn (φ i) (W i))

/-- The overlap of `U i` with `U j`: the open subspace of `U i` over `W j`. -/
private abbrev overlap (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j : ι) :
    LocallyRingedSpace.{u} :=
  (U i).obj.left.restrict ((Opens.map (φ i).left.base).obj (W j)).isOpenEmbedding

/-- The inclusion of the overlap of `U i` with `U j` into `U i`. -/
private abbrev overlapι (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j : ι) :
    overlap φ W i j ⟶ (U i).obj.left :=
  (U i).obj.left.ofRestrict ((Opens.map (φ i).left.base).obj (W j)).isOpenEmbedding

private theorem range_overlapι (i j : ι) :
    Set.range (overlapι φ W i j).base =
      (φ i).left.base ⁻¹' (W j : Set S.left) :=
  Subtype.range_coe

include h in
/-- The key construction: an open part of `U i` lying over `W j` maps to `U j` over `S`. -/
private theorem exists_map {Q : LocallyRingedSpace.{u}} {i : ι} (j : ι) (o : Q ⟶ (U i).obj.left)
    [LocallyRingedSpace.IsOpenImmersion o]
    (ho : Set.range o.base ⊆ (φ i).left.base ⁻¹' (W j : Set S.left)) :
    ∃ l : Q ⟶ (U j).obj.left, l ≫ (φ j).left = o ≫ (φ i).left :=
  (h j).exists_left o _ (LocallyRingedSpace.range_base_subset_preimage_iff.mp ho)
    (by rw [Category.assoc, Over.w])

include h in
/-- The transition morphism between the overlaps. -/
private theorem exists_trans (i j : ι) : ∃ t : overlap φ W i j ⟶ overlap φ W j i,
    t ≫ overlapι φ W j i ≫ (φ j).left = overlapι φ W i j ≫ (φ i).left := by
  obtain ⟨n, hn⟩ := exists_map h j (overlapι φ W i j) (range_overlapι i j).le
  have hr : Set.range n.base ⊆ Set.range (overlapι φ W j i).base := by
    rw [range_overlapι, LocallyRingedSpace.range_base_subset_preimage_iff, hn]
    exact (h i).range_comp_subset _
  exact ⟨LocallyRingedSpace.IsOpenImmersion.lift _ n hr, by
    rw [LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc, hn]⟩

/-- The transition morphism from the overlap of `U i` with `U j` to that of `U j` with `U i`. -/
private def trans (i j : ι) : overlap φ W i j ⟶ overlap φ W j i :=
  (exists_trans h i j).choose

private theorem trans_comp (i j : ι) :
    trans h i j ≫ overlapι φ W j i ≫ (φ j).left = overlapι φ W i j ≫ (φ i).left :=
  (exists_trans h i j).choose_spec

/-- The transition morphisms lie over `ℂ`. -/
private theorem trans_comp_hom (i j : ι) :
    trans h i j ≫ overlapι φ W j i ≫ (U j).obj.hom = overlapι φ W i j ≫ (U i).obj.hom := by
  rw [← Over.w (φ i), ← Over.w (φ j), reassoc_of% trans_comp h i j]

/-- The triple overlap, as a fibre product of overlaps over `U i`. -/
private abbrev triple (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j k : ι) :
    LocallyRingedSpace.{u} :=
  pullback (overlapι φ W i j) (overlapι φ W i k)

/-- The inclusion of the triple overlap into `U i`. -/
private abbrev tripleι (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j k : ι) :
    triple φ W i j k ⟶ (U i).obj.left :=
  pullback.fst (overlapι φ W i j) (overlapι φ W i k) ≫ overlapι φ W i j

private instance isOpenImmersion_tripleι (i j k : ι) :
    LocallyRingedSpace.IsOpenImmersion (tripleι φ W i j k) :=
  inferInstance

include h in
/-- Two maps from an open part of `U i` to `U j` over `S` agree. -/
private theorem map_ext {Q : LocallyRingedSpace.{u}} {i j : ι} (o : Q ⟶ (U i).obj.left)
    [LocallyRingedSpace.IsOpenImmersion o] {a b : Q ⟶ (U j).obj.left}
    (ha : a ≫ (φ j).left = o ≫ (φ i).left) (hb : b ≫ (φ j).left = o ≫ (φ i).left) : a = b :=
  IsAnalytificationOn.left_ext_aux (h j).hom_ext o (ha.trans hb.symm) (by
    rw [← Over.w (φ i), ← Over.w (φ j), ← Category.assoc, ← Category.assoc, ha])

include h in
/-- The transition morphism between the triple overlaps. -/
private theorem exists_tripleTrans (i j k : ι) :
    ∃ t : triple φ W i j k ⟶ triple φ W j k i,
      t ≫ tripleι φ W j k i ≫ (φ j).left = tripleι φ W i j k ≫ (φ i).left := by
  have hi : Set.range (tripleι φ W i j k).base ⊆
      (φ i).left.base ⁻¹' (W j : Set S.left) := by
    rw [← range_overlapι]
    exact LocallyRingedSpace.range_comp_base_subset _ _
  have hk : Set.range (tripleι φ W i j k).base ⊆
      (φ i).left.base ⁻¹' (W k : Set S.left) := by
    rw [← range_overlapι,
      show tripleι φ W i j k = pullback.snd _ _ ≫ overlapι φ W i k from pullback.condition]
    exact LocallyRingedSpace.range_comp_base_subset _ _
  obtain ⟨n, hn⟩ := exists_map h j (tripleι φ W i j k) hi
  have h₁ : Set.range n.base ⊆ Set.range (overlapι φ W j k).base := by
    rwa [range_overlapι, LocallyRingedSpace.range_base_subset_preimage_iff, hn,
      ← LocallyRingedSpace.range_base_subset_preimage_iff]
  have h₂ : Set.range n.base ⊆ Set.range (overlapι φ W j i).base := by
    rw [range_overlapι, LocallyRingedSpace.range_base_subset_preimage_iff, hn]
    exact (h i).range_comp_subset _
  refine ⟨pullback.lift (LocallyRingedSpace.IsOpenImmersion.lift _ n h₁)
    (LocallyRingedSpace.IsOpenImmersion.lift _ n h₂) ?_, ?_⟩
  · rw [LocallyRingedSpace.IsOpenImmersion.lift_fac, LocallyRingedSpace.IsOpenImmersion.lift_fac]
  · rw [Category.assoc, pullback.lift_fst_assoc,
      LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc, hn]

/-- The analytifications `U i` of the `W i` and the transition morphisms over `S` between their
overlaps, as glue data of locally ringed spaces. -/
private def lrsGlueData : LocallyRingedSpace.GlueData.{u} where
  J := ι
  U i := (U i).obj.left
  V p := overlap φ W p.1 p.2
  f i j := overlapι φ W i j
  f_open _ _ := inferInstance
  f_id i := by
    have : Epi (overlapι φ W i i).base := by
      rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ, range_overlapι]
      exact Set.eq_univ_of_forall fun x ↦ (h i).range_subset ⟨x, rfl⟩
    exact LocallyRingedSpace.IsOpenImmersion.to_iso _
  t i j := trans h i j
  t_id i := (cancel_mono (overlapι φ W i i)).mp <|
    map_ext h (overlapι φ W i i) ((Category.assoc _ _ _).trans (trans_comp h i i))
      (congrArg (· ≫ (φ i).left) (Category.id_comp _))
  t' i j k := (exists_tripleTrans h i j k).choose
  t_fac i j k := (cancel_mono (overlapι φ W j i)).mp <|
    map_ext h (tripleι φ W i j k) (by
      simpa only [Category.assoc, pullback.condition_assoc] using
        (exists_tripleTrans h i j k).choose_spec) (by
      simp only [Category.assoc, trans_comp h i j])
  cocycle i j k := (cancel_mono (tripleι φ W i j k)).mp <|
    map_ext h (tripleι φ W i j k) (by
      have h₁ := (exists_tripleTrans h i j k).choose_spec
      have h₂ := (exists_tripleTrans h j k i).choose_spec
      have h₃ := (exists_tripleTrans h k i j).choose_spec
      simp only [Category.assoc] at h₁ h₂ h₃ ⊢
      simp only [h₃, h₂, h₁])
      (congrArg (· ≫ (φ i).left) (Category.id_comp _))

/-- The glue data `lrsGlueData h` as glue data of complex analytic spaces. -/
private def glueData : GlueData.{u} where
  toGlueData := (lrsGlueData h).toGlueData
  f_open := (lrsGlueData h).f_open
  toSpec i := (U i).obj.hom
  -- `Over.mk (U i).obj.hom` is `(U i).obj`, by the eta rule for structures.
  isComplexAnalyticSpace i := (U i).property
  -- The fields `t` and `f` of `lrsGlueData h` are `trans h` and `overlapι φ W` by definition.
  t_comp_toSpec i j := trans_comp_hom h i j

include h in
/-- The glued space `G` maps to `S`, and `U i` is identified with its open part over `W i`. -/
private theorem exists_glued :
    ∃ (G : ComplexAnalyticSpace.{u}) (Φ : G.obj ⟶ S) (c : ∀ i, U i ⟶ G),
      (∀ i, LocallyRingedSpace.IsOpenImmersion (c i).hom.left) ∧ (∀ i, (c i).hom ≫ Φ = φ i) ∧
      (∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base) ∧
      ∀ i, Φ.left.base ⁻¹' (W i : Set S.left) ⊆
        Set.range (c i).hom.left.base := by
  let D := glueData h
  -- The fields `t` and `f` of `glueData h` are `trans h` and `overlapι φ W` by definition.
  have hp (i j : D.J) : D.t i j ≫ D.f j i ≫ (φ j).left = D.f i j ≫ (φ i).left := trans_comp h i j
  have hf (i j : D.J) : Set.range (D.f j i).base =
      (φ j).left.base ⁻¹' (W i : Set S.left) := range_overlapι j i
  let Φ : D.glued.obj ⟶ S := D.descOver (fun i ↦ (φ i).left) (fun i ↦ Over.w (φ i)) hp
  -- `D.piece i` is `⟨Over.mk (U i).obj.hom, _⟩`, which is `U i` by the eta rule for the
  -- `Over` and full-subcategory structures. So `D.ι i` is a morphism from `U i`, and it is used as
  -- one from here on.
  have hc (i : ι) : (D.ι i).hom ≫ Φ = φ i :=
    Over.OverMorphism.ext (congrArg (fun k ↦ k.left) (D.ι_hom_descOver _ _ hp i))
  refine ⟨D.glued, Φ, D.ι, D.isOpenImmersion_ι_hom_left, hc, D.ι_jointly_surjective,
    fun i x hx ↦ ?_⟩
  -- A point of `U j` over `W i` lies in the overlap, so it is in the image of `U i`.
  obtain ⟨j, y, rfl⟩ := D.ι_jointly_surjective x
  have hcj : (D.ι j).hom.left ≫ Φ.left = (φ j).left := congrArg (fun k ↦ k.left) (hc j)
  obtain ⟨z, rfl⟩ := (hf i j).ge
    (Opens.mem_map.mpr ((LocallyRingedSpace.base_mem_iff_of_comp_eq hcj).mp hx))
  exact D.ι_base_f_base_mem_range i j z

/-- A space over `S` covered by analytifications of the `W i` maps into the union of the `W i`. -/
private theorem exists_base_mem {G : ComplexAnalyticSpace.{u}} {Φ : G.obj ⟶ S} (c : ∀ i, U i ⟶ G)
    (hc : ∀ i, (c i).hom ≫ Φ = φ i)
    (hs : ∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base)
    (h : ∀ i, IsAnalytificationOn (φ i) (W i)) (x : G.obj.left) : ∃ i, Φ.left.base x ∈ W i := by
  obtain ⟨i, y, rfl⟩ := hs x
  have hci : (c i).hom.left ≫ Φ.left = (φ i).left := by rw [← Over.comp_left, hc]
  exact ⟨i, (LocallyRingedSpace.base_mem_iff_of_comp_eq hci).mpr ((h i).range_subset ⟨y, rfl⟩)⟩

/-- Uniqueness of lifts to a space `G` over `S` covered by the `U i`. -/
private theorem glued_hom_ext {G : ComplexAnalyticSpace.{u}} {Φ : G.obj ⟶ S} (c : ∀ i, U i ⟶ G)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (c i).hom.left] (hc : ∀ i, (c i).hom ≫ Φ = φ i)
    (hs : ∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base)
    (hr : ∀ i, Φ.left.base ⁻¹' (W i : Set S.left) ⊆ Set.range (c i).hom.left.base)
    (h : ∀ i, IsAnalytificationOn (φ i) (W i))
    ⦃T : ComplexAnalyticSpace.{u}⦄ (a b : T ⟶ G) (hab : a.hom ≫ Φ = b.hom ≫ Φ) : a = b := by
  refine hom_ext_of_ofRestrict (fun i ↦ (Opens.map (a.hom ≫ Φ).left.base).obj (W i))
    (Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)) fun i ↦ ?_
  · obtain ⟨i, hi⟩ := exists_base_mem c hc hs h (a.hom.left.base x)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · let o := T.ofRestrict ((Opens.map (a.hom ≫ Φ).left.base).obj (W i))
    have key (d : T ⟶ G) (hd : d.hom ≫ Φ = a.hom ≫ Φ) :
        ∃ l, l ≫ (c i).hom.left = (o ≫ d).hom.left ∧
          l ≫ (φ i).left = o.hom.left ≫ (a.hom ≫ Φ).left := by
      have hd' : Set.range (o ≫ d).hom.left.base ⊆ Set.range (c i).hom.left.base := by
        refine subset_trans ?_ (hr i)
        rw [LocallyRingedSpace.range_base_subset_preimage_iff, ← Over.comp_left,
          ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd]
        exact range_ofRestrict_comp_subset _ _
      refine ⟨LocallyRingedSpace.IsOpenImmersion.lift _ _ hd',
        LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hd', ?_⟩
      rw [← hc i, Over.comp_left (c i).hom Φ, LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc]
      exact (Category.assoc _ _ _).trans
        (congrArg (o.hom.left ≫ ·) (congrArg (fun k ↦ k.left) hd))
    obtain ⟨l, hl, hl'⟩ := key a rfl
    obtain ⟨m, hm, hm'⟩ := key b hab.symm
    have : l = m := IsAnalytificationOn.left_ext_aux (h i).hom_ext o.hom.left
      (hl'.trans hm'.symm) (by
        rw [← Over.w (φ i), reassoc_of% hl']
        exact congrArg (o.hom.left ≫ ·) (Over.w (a.hom ≫ Φ)).symm)
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hl.symm.trans (this ▸ hm)))

include h in
/-- Analytifications of a family of open subsets indexed by a type in the universe of `S`, as the
glue data require, glue. -/
private theorem exists_isAnalytificationOn_iSup_aux :
    ∃ (G : ComplexAnalyticSpace.{u}) (Φ : G.obj ⟶ S), IsAnalytificationOn Φ (⨆ i, W i) := by
  obtain ⟨G, Φ, c, hco, hc, hs, hr⟩ := exists_glued h
  have hext := glued_hom_ext c hc hs hr h
  refine ⟨G, Φ, ?_, hext, fun T f hf ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Opens.mem_iSup.mpr (exists_base_mem c hc hs h x)
  · let V i := (Opens.map f.left.base).obj (W i)
    have hV : ⨆ i, V i = ⊤ := Opens.ext <| Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hf ⟨x, rfl⟩)
      exact Opens.mem_iSup.mpr ⟨i, Opens.mem_map.mpr hi⟩
    choose l hl using fun i ↦
      (h i).exists_hom ((T.ofRestrict (V i)).hom ≫ f) (range_ofRestrict_comp_subset f (W i))
    have hg (i) : (l i ≫ c i).hom ≫ Φ = (T.ofRestrict (V i)).hom ≫ f := by
      rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hc, hl]
    have hg' (i) : (l i ≫ c i).hom.left ≫ Φ.left =
        T.obj.left.ofRestrict (V i).isOpenEmbedding ≫ f.left := by
      rw [← ofRestrict_hom_left]
      exact congrArg (fun k ↦ k.left) (hg i)
    have hk {V' : Opens T.obj.left} (i) (hle : V' ≤ V i) :
        (T.obj.left.restrictHomOfLE hle ≫ (l i ≫ c i).hom.left) ≫ Φ.left =
          T.obj.left.ofRestrict V'.isOpenEmbedding ≫ f.left :=
      (Category.assoc _ _ _).trans <| (congrArg (T.obj.left.restrictHomOfLE hle ≫ ·) (hg' i)).trans
        (LocallyRingedSpace.restrictHomOfLE_ofRestrict_assoc _ hle _)
    have hglue (i j) : T.obj.left.restrictHomOfLE (inf_le_left : V i ⊓ V j ≤ V i) ≫
        (l i ≫ c i).hom.left =
          T.obj.left.restrictHomOfLE inf_le_right ≫ (l j ≫ c j).hom.left := by
      refine IsAnalytificationOn.left_ext_aux hext
        (T.obj.left.ofRestrict (V i ⊓ V j).isOpenEmbedding)
        ((hk i inf_le_left).trans (hk j inf_le_right).symm) ?_
      rw [← Over.w Φ, reassoc_of% hk i inf_le_left, Over.w]
    refine ⟨glueMorphisms V hV (fun i ↦ l i ≫ c i) hglue,
      Over.OverMorphism.ext (LocallyRingedSpace.hom_ext_of_ofRestrict V hV fun i ↦ ?_)⟩
    have hi : (T.ofRestrict (V i)).hom ≫
        (glueMorphisms V hV (fun i ↦ l i ≫ c i) hglue).hom ≫ Φ =
          (T.ofRestrict (V i)).hom ≫ f := by
      rw [← ObjectProperty.FullSubcategory.comp_hom_assoc, ofRestrict_glueMorphisms, hg]
    rw [← ofRestrict_hom_left]
    exact congrArg (fun k : (T.restrict (V i)).obj ⟶ S ↦ k.left) hi

end Glue

/-- **Analytifications glue.** If each member of a family `W i` of open subsets of `S` has an
analytification, then so does the union `⨆ i, W i`. -/
theorem exists_isAnalytificationOn_iSup {ι : Type*} {U : ι → ComplexAnalyticSpace.{u}}
    {φ : ∀ i, (U i).obj ⟶ S} {W : ι → Opens S.left}
    (h : ∀ i, IsAnalytificationOn (φ i) (W i)) :
    ∃ (G : ComplexAnalyticSpace.{u}) (Φ : G.obj ⟶ S), IsAnalytificationOn Φ (⨆ i, W i) := by
  -- Index the family by its range, a type in the universe of `S`.
  obtain ⟨G, Φ, hΦ⟩ := exists_isAnalytificationOn_iSup_aux
    fun w : Set.range W ↦ h (Set.rangeSplitting W w)
  simp only [Set.apply_rangeSplitting, ← sSup_eq_iSup', sSup_range] at hΦ
  exact ⟨G, Φ, hΦ⟩

/-! ### Representability -/

/-- An analytification `φ : B ⟶ S` of all of `S` represents the functor `T ↦ Hom_ℂ(T, S)` on
complex analytic spaces, by composition with `φ`. -/
def IsAnalytificationOn.representableBy {φ : B.obj ⟶ S} (h : IsAnalytificationOn φ ⊤) :
    (IsComplexAnalyticSpace.ι.op ⋙ yoneda.obj S).RepresentableBy B where
  homEquiv := Equiv.ofBijective (fun l ↦ l.hom ≫ φ)
    ⟨fun _ _ hab ↦ h.hom_ext _ _ hab, fun f ↦ h.exists_hom f (Set.subset_univ _)⟩
  -- `T ↦ Hom_ℂ(T, S)` acts on `f` by composition with `f.hom`, by definition of the functor.
  homEquiv_comp f g := Category.assoc f.hom g.hom φ

/-- The bijection of `IsAnalytificationOn.representableBy` is composition with `φ`. Its type is
written as `(T ⟶ B) ≃ (T.obj ⟶ S)`, the form to which `simp` brings the value of the functor
`T ↦ Hom_ℂ(T, S)`, so that `simp` can use this lemma. -/
@[simp]
theorem IsAnalytificationOn.representableBy_homEquiv_apply {φ : B.obj ⟶ S}
    (h : IsAnalytificationOn φ ⊤) {T : ComplexAnalyticSpace.{u}} (l : T ⟶ B) :
    DFunLike.coe (F := (T ⟶ B) ≃ (T.obj ⟶ S)) h.representableBy.homEquiv l = l.hom ≫ φ :=
  (rfl)

/-- A representation of `T ↦ Hom_ℂ(T, S)` by `B` is composition with the morphism `B ⟶ S`
corresponding to the identity. -/
private theorem representableBy_homEquiv_eq_comp
    (r : (IsComplexAnalyticSpace.ι.op ⋙ yoneda.obj S).RepresentableBy B)
    {T : ComplexAnalyticSpace.{u}} (l : T ⟶ B) :
    r.homEquiv l = l.hom ≫ (r.homEquiv (𝟙 B) : B.obj ⟶ S) := by
  simpa using r.homEquiv_eq l

/-- If `B` represents `T ↦ Hom_ℂ(T, S)`, then the morphism `B ⟶ S` corresponding to the identity
exhibits `B` as the analytification of `S`. -/
theorem isAnalytificationOn_top_of_representableBy
    (r : (IsComplexAnalyticSpace.ι.op ⋙ yoneda.obj S).RepresentableBy B) :
    IsAnalytificationOn (B := B) (r.homEquiv (𝟙 B)) ⊤ where
  range_subset := Set.subset_univ _
  hom_ext _ a b hab := r.homEquiv.injective <| by
    rwa [representableBy_homEquiv_eq_comp r a, representableBy_homEquiv_eq_comp r b]
  exists_hom _ f _ := ⟨r.homEquiv.symm f, by
    rw [← representableBy_homEquiv_eq_comp, Equiv.apply_symm_apply]⟩

/-! ### Open immersions and locality -/

section OpenImmersion

open LocallyRingedSpace.IsOpenImmersion
  (opensRange coe_opensRange mem_opensRange liftOver liftOver_fac)

variable {S' : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace} (j : S' ⟶ S)
  [LocallyRingedSpace.IsOpenImmersion j.left]

/-- An analytification of `S'`, followed by an open immersion `j : S' ⟶ S`, is an analytification
of the image of `j`. -/
theorem IsAnalytificationOn.comp_isOpenImmersion {ψ : B.obj ⟶ S'} (h : IsAnalytificationOn ψ ⊤) :
    IsAnalytificationOn (ψ ≫ j) (opensRange j.left) where
  range_subset := by
    rw [coe_opensRange, Over.comp_left]
    exact LocallyRingedSpace.range_comp_base_subset _ _
  hom_ext _ a b hab := h.hom_ext a b <| Over.OverMorphism.ext <| (cancel_mono j.left).mp <|
    congrArg (fun k ↦ k.left) <|
      (Category.assoc a.hom ψ j).trans (hab.trans (Category.assoc b.hom ψ j).symm)
  exists_hom _ f hf := by
    rw [coe_opensRange] at hf
    obtain ⟨l, hl⟩ := h.exists_hom (liftOver j f hf) (Set.subset_univ _)
    exact ⟨l, by rw [reassoc_of% hl, liftOver_fac]⟩

/-- If `φ : B ⟶ S` is an analytification of the image of an open immersion `j : S' ⟶ S`, then
`φ = ψ ≫ j` for some `ψ : B ⟶ S'` exhibiting `B` as the analytification of `S'`. -/
theorem IsAnalytificationOn.exists_comp_eq {φ : B.obj ⟶ S}
    (h : IsAnalytificationOn φ (opensRange j.left)) :
    ∃ ψ : B.obj ⟶ S', ψ ≫ j = φ ∧ IsAnalytificationOn ψ ⊤ := by
  have hr : Set.range φ.left.base ⊆ Set.range j.left.base :=
    h.range_subset.trans_eq (coe_opensRange j.left)
  have hψ : liftOver j φ hr ≫ j = φ := liftOver_fac j φ hr
  refine ⟨liftOver j φ hr, hψ, Set.subset_univ _, fun T a b hab ↦ h.hom_ext a b ?_, fun T f _ ↦ ?_⟩
  · rw [← hψ, reassoc_of% hab]
  · obtain ⟨l, hl⟩ := h.exists_hom (f ≫ j) (by
      rw [coe_opensRange, Over.comp_left]
      exact LocallyRingedSpace.range_comp_base_subset _ _)
    have hl' : (l.hom ≫ liftOver j φ hr) ≫ j = f ≫ j := by rw [Category.assoc, hψ, hl]
    exact ⟨l, Over.OverMorphism.ext <| (cancel_mono j.left).mp <|
      congrArg (fun k : T.obj ⟶ S ↦ k.left) hl'⟩

/-- The functor `T ↦ Hom_ℂ(T, S)` on complex analytic spaces is representable exactly when `S` has
an analytification. -/
theorem rightAdjointObjIsDefined_iff_exists_isAnalytificationOn :
    IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S ↔
      ∃ (B : ComplexAnalyticSpace.{u}) (φ : B.obj ⟶ S), IsAnalytificationOn φ ⊤ :=
  ⟨fun ⟨B, ⟨r⟩⟩ ↦ ⟨B, _, isAnalytificationOn_top_of_representableBy r⟩,
    fun ⟨B, _, h⟩ ↦ ⟨B, ⟨h.representableBy⟩⟩⟩

include j in
/-- **Open subspaces of analytifiable spaces are analytifiable.** If `S' ⟶ S` is an open immersion
over `ℂ` and `S` has an analytification, then so does `S'`. -/
theorem rightAdjointObjIsDefined_of_isOpenImmersion
    (h : IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S) :
    IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S' := by
  obtain ⟨B, φ, hφ⟩ := rightAdjointObjIsDefined_iff_exists_isAnalytificationOn.mp h
  obtain ⟨ψ, -, hψ⟩ := (hφ.restrict (le_top (a := opensRange j.left))).exists_comp_eq j
  exact rightAdjointObjIsDefined_iff_exists_isAnalytificationOn.mpr ⟨_, ψ, hψ⟩

/-- **Having an analytification is a local property.** A locally ringed space `S` over `ℂ` has an
analytification if and only if every point of `S` lies in the image of an open immersion `S' ⟶ S`
over `ℂ` from a space which has one. -/
theorem rightAdjointObjIsDefined_iff_forall_exists_isOpenImmersion :
    IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S ↔
      ∀ x : S.left, ∃ (S' : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace)
        (j : S' ⟶ S), LocallyRingedSpace.IsOpenImmersion j.left ∧ x ∈ Set.range j.left.base ∧
          IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S' := by
  refine ⟨fun h x ↦ ⟨S, 𝟙 S, inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝟙 S.left)),
    ⟨x, rfl⟩, h⟩, fun h ↦ ?_⟩
  choose S' j hj hx hS' using h
  choose B ψ hψ using fun x ↦ rightAdjointObjIsDefined_iff_exists_isAnalytificationOn.mp (hS' x)
  obtain ⟨G, Φ, hΦ⟩ := exists_isAnalytificationOn_iSup (W := fun x ↦ opensRange (j x).left)
    fun x ↦ (hψ x).comp_isOpenImmersion (j x)
  have hW : ⨆ x, opensRange (j x).left = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x ↦ Opens.mem_iSup.mpr ⟨x, mem_opensRange.mpr (hx x)⟩)
  exact rightAdjointObjIsDefined_iff_exists_isAnalytificationOn.mpr ⟨G, Φ, hW ▸ hΦ⟩

end OpenImmersion

end ComplexAnalyticSpace
end TauCeti
