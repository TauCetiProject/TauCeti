/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Gluing
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.OpenImmersion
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
* `TauCeti.ComplexAnalyticSpace.preimageOpens φ W`: the open subset of `B` over `W`.
* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.representableBy`: an analytification of all of
  `S` represents `T ↦ Hom_ℂ(T, S)`.

## Main results

* `TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.restrict`: if `B` is the analytification of `W`
  and `W' ≤ W`, then the open subspace of `B` over `W'` is the analytification of `W'`.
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

/-- The open subset of points of `B` lying over an open subset `W` of `S`. -/
def preimageOpens (φ : B.obj ⟶ S) (W : Opens S.left) : Opens B.obj.left :=
  (Opens.map φ.left.base).obj W

/-- A point lies in `preimageOpens φ W` exactly when its image under `φ` lies in `W`. -/
@[simp]
theorem mem_preimageOpens {φ : B.obj ⟶ S} {W : Opens S.left} {x : B.obj.left} :
    x ∈ preimageOpens φ W ↔ φ.left.base x ∈ W := Iff.rfl

/-- The underlying set of `preimageOpens φ W` is the preimage of `W` under `φ`. -/
@[simp]
theorem coe_preimageOpens (φ : B.obj ⟶ S) (W : Opens S.left) :
    (preimageOpens φ W : Set B.obj.left) = φ.left.base ⁻¹' (W : Set S.left) :=
  (rfl)

/-- `preimageOpens φ W` is the pullback of `W` along the continuous map underlying `φ`. -/
theorem preimageOpens_eq (φ : B.obj ⟶ S) (W : Opens S.left) :
    preimageOpens φ W = (Opens.map φ.left.base).obj W :=
  (rfl)

/-- A morphism `n` to `B` has image in `preimageOpens φ W` exactly when `n ≫ φ` has image in
`W`. -/
theorem range_subset_preimageOpens_iff {Q : LocallyRingedSpace.{u}} {n : Q ⟶ B.obj.left}
    {φ : B.obj ⟶ S} {W : Opens S.left} :
    Set.range n.base ⊆ (preimageOpens φ W : Set B.obj.left) ↔
      Set.range (n ≫ φ.left).base ⊆ (W : Set S.left) := by
  rw [LocallyRingedSpace.range_comp_base, coe_preimageOpens, Set.image_subset_iff]

/-- If `a ≫ φ = b`, then `φ` sends the image of a point under `a` into `W` exactly when `b` sends
the point into `W`. -/
private theorem base_mem_iff_of_comp_eq {X Y Z : LocallyRingedSpace.{u}} {a : X ⟶ Y} {φ : Y ⟶ Z}
    {b : X ⟶ Z} (e : a ≫ φ = b) {W : Opens Z} {x : X} :
    φ.base (a.base x) ∈ W ↔ b.base x ∈ W := by
  rw [← e, LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply]

/-- The open subspace of `B` over `W` maps into `W`. -/
theorem range_ofRestrict_comp_subset (φ : B.obj ⟶ S) (W : Opens S.left) :
    Set.range ((B.ofRestrict (preimageOpens φ W)).hom ≫ φ).left.base ⊆ (W : Set S.left) := by
  rw [Over.comp_left, ← range_subset_preimageOpens_iff, range_ofRestrict_hom_left_base]

/-- The source of an open immersion `o` into a complex analytic space `T`, as a complex analytic
space over `ℂ` through `T`. -/
private abbrev openSource {T : ComplexAnalyticSpace.{u}} {Q : LocallyRingedSpace.{u}}
    (o : Q ⟶ T.obj.left) [LocallyRingedSpace.IsOpenImmersion o] : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (o ≫ T.obj.hom),
    have : LocallyRingedSpace.IsOpenImmersion
        (Over.homMk (U := Over.mk (o ≫ T.obj.hom)) (V := T.obj) o rfl).left :=
      inferInstanceAs (LocallyRingedSpace.IsOpenImmersion o)
    T.property.of_isOpenImmersion (Over.homMk o rfl)⟩

namespace IsAnalytificationOn

variable {φ : B.obj ⟶ S} {W : Opens S.left}

/-- **Analytifications restrict to open subsets.** If `φ : B ⟶ S` is the analytification of `W`,
then the open subspace of `B` over a smaller open subset `W'` is the analytification of `W'`. -/
theorem restrict (h : IsAnalytificationOn φ W) {W' : Opens S.left} (hW : W' ≤ W) :
    IsAnalytificationOn ((B.ofRestrict (preimageOpens φ W')).hom ≫ φ) W' where
  range_subset := range_ofRestrict_comp_subset φ W'
  hom_ext T a b hab := by
    have e : a ≫ B.ofRestrict (preimageOpens φ W') = b ≫ B.ofRestrict (preimageOpens φ W') :=
      h.hom_ext _ _ (by simpa using hab)
    have hr : Set.range (a ≫ B.ofRestrict (preimageOpens φ W')).hom.left.base ⊆
        (preimageOpens φ W' : Set B.obj.left) := by
      rw [← range_ofRestrict_hom_left_base B (preimageOpens φ W'),
        ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, LocallyRingedSpace.range_comp_base]
      exact Set.image_subset_range _ _
    exact (eq_restrictLift _ hr a rfl).trans (eq_restrictLift _ hr b e.symm).symm
  exists_hom T f hf := by
    obtain ⟨l, rfl⟩ := h.exists_hom f (hf.trans hW)
    have hl : Set.range l.hom.left.base ⊆ (preimageOpens φ W' : Set B.obj.left) := by
      rwa [range_subset_preimageOpens_iff, ← Over.comp_left]
    refine ⟨restrictLift l hl, ?_⟩
    rw [← ObjectProperty.FullSubcategory.comp_hom_assoc, restrictLift_comp_ofRestrict]

/-- A morphism of locally ringed spaces which factors through the analytification of `W` has image
in `W`. -/
private theorem range_comp_subset (h : IsAnalytificationOn φ W) {Q : LocallyRingedSpace.{u}}
    (o : Q ⟶ B.obj.left) : Set.range (o ≫ φ.left).base ⊆ (W : Set S.left) := by
  rw [LocallyRingedSpace.range_comp_base]
  exact (Set.image_subset_range _ _).trans h.range_subset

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
  let a' : openSource o ⟶ B := ObjectProperty.homMk (Over.homMk a ho.symm)
  let b' : openSource o ⟶ B := ObjectProperty.homMk (Over.homMk b hb)
  exact congrArg (fun k ↦ k.hom.left) (h a' b' (Over.OverMorphism.ext hab))

/-- Existence of lifts for morphisms of locally ringed spaces out of an open subspace `Q` of a
complex analytic space. -/
private theorem exists_left (h : IsAnalytificationOn φ W) {T : ComplexAnalyticSpace.{u}}
    {Q : LocallyRingedSpace.{u}} (o : Q ⟶ T.obj.left) [LocallyRingedSpace.IsOpenImmersion o]
    (f : Q ⟶ S.left) (hf : Set.range f.base ⊆ (W : Set S.left))
    (ho : o ≫ T.obj.hom = f ≫ S.hom) : ∃ l : Q ⟶ B.obj.left, l ≫ φ.left = f := by
  obtain ⟨l, hl⟩ := h.exists_hom (T := openSource o) (Over.homMk f ho.symm) hf
  exact ⟨l.hom.left, congrArg (fun k ↦ k.left) hl⟩

end IsAnalytificationOn

/-! ### Gluing analytifications of open subsets -/

section Glue

variable {ι : Type u} {U : ι → ComplexAnalyticSpace.{u}} {φ : ∀ i, (U i).obj ⟶ S}
  {W : ι → Opens S.left} (h : ∀ i, IsAnalytificationOn (φ i) (W i))

/-- The overlap of `U i` with `U j`: the open subspace of `U i` over `W j`. -/
private abbrev overlap (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j : ι) :
    LocallyRingedSpace.{u} :=
  (U i).obj.left.restrict (preimageOpens (φ i) (W j)).isOpenEmbedding

/-- The inclusion of the overlap of `U i` with `U j` into `U i`. -/
private abbrev overlapι (φ : ∀ i, (U i).obj ⟶ S) (W : ι → Opens S.left) (i j : ι) :
    overlap φ W i j ⟶ (U i).obj.left :=
  (U i).obj.left.ofRestrict (preimageOpens (φ i) (W j)).isOpenEmbedding

private theorem range_overlapι (i j : ι) :
    Set.range (overlapι φ W i j).base = (preimageOpens (φ i) (W j) : Set (U i).obj.left) :=
  Subtype.range_coe

include h in
/-- The key construction: an open part of `U i` lying over `W j` maps to `U j` over `S`. -/
private theorem exists_map {Q : LocallyRingedSpace.{u}} {i : ι} (j : ι) (o : Q ⟶ (U i).obj.left)
    [LocallyRingedSpace.IsOpenImmersion o]
    (ho : Set.range o.base ⊆ (preimageOpens (φ i) (W j) : Set (U i).obj.left)) :
    ∃ l : Q ⟶ (U j).obj.left, l ≫ (φ j).left = o ≫ (φ i).left :=
  (h j).exists_left o _ (range_subset_preimageOpens_iff.mp ho)
    (by rw [Category.assoc, Over.w])

include h in
/-- The transition morphism between the overlaps. -/
private theorem exists_trans (i j : ι) : ∃ t : overlap φ W i j ⟶ overlap φ W j i,
    t ≫ overlapι φ W j i ≫ (φ j).left = overlapι φ W i j ≫ (φ i).left := by
  obtain ⟨n, hn⟩ := exists_map h j (overlapι φ W i j) (range_overlapι i j).le
  have hr : Set.range n.base ⊆ Set.range (overlapι φ W j i).base := by
    rw [range_overlapι, range_subset_preimageOpens_iff, hn]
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
      (preimageOpens (φ i) (W j) : Set (U i).obj.left) := by
    rw [← range_overlapι, LocallyRingedSpace.range_comp_base]
    exact Set.image_subset_range _ _
  have hk : Set.range (tripleι φ W i j k).base ⊆
      (preimageOpens (φ i) (W k) : Set (U i).obj.left) := by
    rw [← range_overlapι,
      show tripleι φ W i j k = pullback.snd _ _ ≫ overlapι φ W i k from pullback.condition,
      LocallyRingedSpace.range_comp_base]
    exact Set.image_subset_range _ _
  obtain ⟨n, hn⟩ := exists_map h j (tripleι φ W i j k) hi
  have h₁ : Set.range n.base ⊆ Set.range (overlapι φ W j k).base := by
    rwa [range_overlapι, range_subset_preimageOpens_iff, hn, ← range_subset_preimageOpens_iff]
  have h₂ : Set.range n.base ⊆ Set.range (overlapι φ W j i).base := by
    rw [range_overlapι, range_subset_preimageOpens_iff, hn]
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
      refine Eq.trans ?_ (exists_tripleTrans h i j k).choose_spec
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (φ j).left) pullback.condition.symm))) (by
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
  isComplexAnalyticSpace i := (U i).property
  -- The fields `t` and `f` of `lrsGlueData h` are `trans h` and `overlapι φ W` by definition.
  t_comp_toSpec i j := trans_comp_hom h i j

/-- The inclusion of an overlap in `glueData h` is `overlapι φ W i j`. -/
private theorem glueData_f (i j : ι) : (glueData h).f i j = overlapι φ W i j := rfl

/-- The transition morphism of `glueData h` is `trans h i j`. -/
private theorem glueData_t (i j : ι) : (glueData h).t i j = trans h i j := rfl

/-- The morphisms `φ i` agree on the overlaps of `glueData h`. -/
private theorem glueData_comp (i j : ι) :
    (glueData h).f i j ≫ (φ i).left =
      ((glueData h).t i j ≫ (glueData h).f j i) ≫ (φ j).left := by
  rw [glueData_f, glueData_f, glueData_t, Category.assoc, trans_comp]

include h in
/-- The glued space `G` maps to `S`, and `U i` is identified with its open part over `W i`. -/
private theorem exists_glued :
    ∃ (G : ComplexAnalyticSpace.{u}) (Φ : G.obj ⟶ S) (c : ∀ i, U i ⟶ G),
      (∀ i, LocallyRingedSpace.IsOpenImmersion (c i).hom.left) ∧ (∀ i, (c i).hom ≫ Φ = φ i) ∧
      (∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base) ∧
      ∀ i, (preimageOpens Φ (W i) : Set G.obj.left) ⊆ Set.range (c i).hom.left.base := by
  let D := glueData h
  let Ψ : D.toLocallyRingedSpaceGlueData.toGlueData.glued ⟶ S.left :=
    Multicoequalizer.desc D.toLocallyRingedSpaceGlueData.toGlueData.diagram _
      (fun i ↦ (φ i).left) fun ⟨i, j⟩ ↦ by
        rw [GlueData.diagram_fst, GlueData.diagram_snd]
        exact glueData_comp h i j
  have hΨ (i) : D.toLocallyRingedSpaceGlueData.toGlueData.ι i ≫ Ψ = (φ i).left :=
    Multicoequalizer.π_desc _ _ _ _ _
  let Φ : D.glued.obj ⟶ S := Over.homMk Ψ <| Multicoequalizer.hom_ext _ _ _ fun i ↦
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.hom) (hΨ i))).trans
      ((Over.w (φ i)).trans (D.ι_gluedToSpec i).symm)
  have hs (x : D.glued.obj.left) : ∃ i, x ∈ Set.range (D.ι i).hom.left.base :=
    D.ι_jointly_surjective x
  have hc (i) : (D.ι i).hom.left ≫ Ψ = (φ i).left := by
    rw [D.ι_hom_left]
    exact hΨ i
  refine ⟨D.glued, Φ, D.ι, D.isOpenImmersion_ι_hom_left, fun i ↦ Over.OverMorphism.ext (hc i), hs,
    fun i x hx ↦ ?_⟩
  -- A point of `U j` over `W i` lies in the overlap, so the glueing condition puts it in `U i`.
  obtain ⟨j, y, rfl⟩ := hs x
  obtain ⟨z, rfl⟩ : y ∈ Set.range (D.f j i).base := by
    rw [glueData_f, range_overlapι]
    exact mem_preimageOpens.mpr ((base_mem_iff_of_comp_eq (hc j)).mp hx)
  have hz : (D.t j i ≫ D.f i j ≫ (D.ι i).hom.left).base z =
      (D.f j i ≫ (D.ι j).hom.left).base z := by
    rw [D.ι_hom_left, D.ι_hom_left, GlueData.glue_condition]
  simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply] at hz
  exact ⟨_, hz⟩

/-- A space over `S` covered by analytifications of the `W i` maps into the union of the `W i`. -/
private theorem exists_base_mem {G : ComplexAnalyticSpace.{u}} {Φ : G.obj ⟶ S} (c : ∀ i, U i ⟶ G)
    (hc : ∀ i, (c i).hom ≫ Φ = φ i)
    (hs : ∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base)
    (h : ∀ i, IsAnalytificationOn (φ i) (W i)) (x : G.obj.left) : ∃ i, Φ.left.base x ∈ W i := by
  obtain ⟨i, y, rfl⟩ := hs x
  have hci : (c i).hom.left ≫ Φ.left = (φ i).left := by rw [← Over.comp_left, hc]
  exact ⟨i, (base_mem_iff_of_comp_eq hci).mpr ((h i).range_subset ⟨y, rfl⟩)⟩

/-- Uniqueness of lifts to a space `G` over `S` covered by the `U i`. -/
private theorem glued_hom_ext {G : ComplexAnalyticSpace.{u}} {Φ : G.obj ⟶ S} (c : ∀ i, U i ⟶ G)
    [∀ i, LocallyRingedSpace.IsOpenImmersion (c i).hom.left] (hc : ∀ i, (c i).hom ≫ Φ = φ i)
    (hs : ∀ x : G.obj.left, ∃ i, x ∈ Set.range (c i).hom.left.base)
    (hr : ∀ i, (preimageOpens Φ (W i) : Set G.obj.left) ⊆ Set.range (c i).hom.left.base)
    (h : ∀ i, IsAnalytificationOn (φ i) (W i))
    ⦃T : ComplexAnalyticSpace.{u}⦄ (a b : T ⟶ G) (hab : a.hom ≫ Φ = b.hom ≫ Φ) : a = b := by
  refine hom_ext_of_ofRestrict (fun i ↦ preimageOpens (a.hom ≫ Φ) (W i))
    (Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)) fun i ↦ ?_
  · obtain ⟨i, hi⟩ := exists_base_mem c hc hs h (a.hom.left.base x)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · let o := T.ofRestrict (preimageOpens (a.hom ≫ Φ) (W i))
    have key (d : T ⟶ G) (hd : d.hom ≫ Φ = a.hom ≫ Φ) :
        ∃ l, l ≫ (c i).hom.left = (o ≫ d).hom.left ∧
          l ≫ (φ i).left = o.hom.left ≫ (a.hom ≫ Φ).left := by
      have hd' : Set.range (o ≫ d).hom.left.base ⊆ Set.range (c i).hom.left.base := by
        refine subset_trans ?_ (hr i)
        rw [range_subset_preimageOpens_iff, ← Over.comp_left,
          ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd]
        exact range_ofRestrict_comp_subset _ _
      refine ⟨LocallyRingedSpace.IsOpenImmersion.lift _ _ hd',
        LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hd', ?_⟩
      rw [← hc i, Over.comp_left, LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc]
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
  · let V i := preimageOpens f (W i)
    have hV : ⨆ i, V i = ⊤ := Opens.ext <| Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hf ⟨x, rfl⟩)
      exact Opens.mem_iSup.mpr ⟨i, mem_preimageOpens.mpr hi⟩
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
  homEquiv_comp f g := by simp

/-- The bijection of `IsAnalytificationOn.representableBy` is composition with `φ`. -/
@[simp]
theorem IsAnalytificationOn.representableBy_homEquiv_apply {φ : B.obj ⟶ S}
    (h : IsAnalytificationOn φ ⊤) {T : ComplexAnalyticSpace.{u}} (l : T ⟶ B) :
    h.representableBy.homEquiv l = l.hom ≫ φ :=
  (rfl)

/-- A representation of `T ↦ Hom_ℂ(T, S)` by `B` is composition with the morphism `B ⟶ S`
corresponding to the identity. -/
private theorem representableBy_homEquiv_eq_comp
    (r : (IsComplexAnalyticSpace.ι.op ⋙ yoneda.obj S).RepresentableBy B)
    {T : ComplexAnalyticSpace.{u}} (l : T ⟶ B) :
    r.homEquiv l = l.hom ≫ (show B.obj ⟶ S from r.homEquiv (𝟙 B)) := by
  simpa using r.homEquiv_eq l

/-- If `B` represents `T ↦ Hom_ℂ(T, S)`, then the morphism `B ⟶ S` corresponding to the identity
exhibits `B` as the analytification of `S`. -/
theorem isAnalytificationOn_top_of_representableBy
    (r : (IsComplexAnalyticSpace.ι.op ⋙ yoneda.obj S).RepresentableBy B) :
    IsAnalytificationOn (B := B) (r.homEquiv (𝟙 B)) ⊤ where
  range_subset := Set.subset_univ _
  hom_ext _ a b hab := r.homEquiv.injective <| by
    rwa [representableBy_homEquiv_eq_comp, representableBy_homEquiv_eq_comp]
  exists_hom _ f _ := ⟨r.homEquiv.symm f, by
    rw [← representableBy_homEquiv_eq_comp, Equiv.apply_symm_apply]⟩

/-! ### Open immersions and locality -/

section OpenImmersion

open LocallyRingedSpace.IsOpenImmersion (opensRange coe_opensRange mem_opensRange)

variable {S' : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace} (j : S' ⟶ S)
  [LocallyRingedSpace.IsOpenImmersion j.left]

/-- An analytification of `S'`, followed by an open immersion `j : S' ⟶ S`, is an analytification
of the image of `j`. -/
theorem IsAnalytificationOn.comp_isOpenImmersion {ψ : B.obj ⟶ S'} (h : IsAnalytificationOn ψ ⊤) :
    IsAnalytificationOn (ψ ≫ j) (opensRange j.left) where
  range_subset := by
    rw [coe_opensRange, Over.comp_left, LocallyRingedSpace.range_comp_base]
    exact Set.image_subset_range _ _
  hom_ext _ a b hab := h.hom_ext a b <| Over.OverMorphism.ext <| (cancel_mono j.left).mp <|
    congrArg (fun k ↦ k.left) <|
      (Category.assoc a.hom ψ j).trans (hab.trans (Category.assoc b.hom ψ j).symm)
  exists_hom _ f hf := by
    rw [coe_opensRange] at hf
    obtain ⟨l, hl⟩ := h.exists_hom
      (Over.homMk (LocallyRingedSpace.IsOpenImmersion.lift j.left f.left hf) (by
        rw [← Over.w j, LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc, Over.w]))
      (Set.subset_univ _)
    refine ⟨l, ?_⟩
    rw [← Category.assoc, hl]
    exact Over.OverMorphism.ext (LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hf)

/-- If `φ : B ⟶ S` is an analytification of the image of an open immersion `j : S' ⟶ S`, then
`φ = ψ ≫ j` for some `ψ : B ⟶ S'` exhibiting `B` as the analytification of `S'`. -/
theorem IsAnalytificationOn.exists_comp_eq {φ : B.obj ⟶ S}
    (h : IsAnalytificationOn φ (opensRange j.left)) :
    ∃ ψ : B.obj ⟶ S', ψ ≫ j = φ ∧ IsAnalytificationOn ψ ⊤ := by
  have hr : Set.range φ.left.base ⊆ Set.range j.left.base := h.range_subset
  let ψ : B.obj ⟶ S' := Over.homMk (LocallyRingedSpace.IsOpenImmersion.lift j.left φ.left hr) (by
    rw [← Over.w j, LocallyRingedSpace.IsOpenImmersion.lift_fac_assoc, Over.w])
  have hψ : ψ ≫ j = φ := Over.OverMorphism.ext (LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hr)
  refine ⟨ψ, hψ, Set.subset_univ _, fun T a b hab ↦ h.hom_ext a b ?_, fun T f _ ↦ ?_⟩
  · rw [← hψ, reassoc_of% hab]
  · obtain ⟨l, hl⟩ := h.exists_hom (f ≫ j) (by
      rw [coe_opensRange, Over.comp_left, LocallyRingedSpace.range_comp_base]
      exact Set.image_subset_range _ _)
    have hl' : (l.hom ≫ ψ) ≫ j = f ≫ j := by rw [Category.assoc, hψ, hl]
    exact ⟨l, Over.OverMorphism.ext <| (cancel_mono j.left).mp <|
      congrArg (fun k : T.obj ⟶ S ↦ k.left) hl'⟩

/-- The functor `T ↦ Hom_ℂ(T, S)` on complex analytic spaces is representable exactly when `S` has
an analytification. -/
theorem rightAdjointObjIsDefined_iff_exists_isAnalytificationOn :
    IsComplexAnalyticSpace.ι.rightAdjointObjIsDefined S ↔
      ∃ (B : ComplexAnalyticSpace.{u}) (φ : B.obj ⟶ S), IsAnalytificationOn φ ⊤ :=
  ⟨fun ⟨B, ⟨r⟩⟩ ↦ ⟨B, _, isAnalytificationOn_top_of_representableBy r⟩,
    fun ⟨B, _, h⟩ ↦ ⟨B, ⟨h.representableBy⟩⟩⟩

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
