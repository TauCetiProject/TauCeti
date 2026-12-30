/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.RelativeDimension
public import TauCeti.Data.ENat.EInt
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FiberDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

/-!
# Dimension of an algebraic stack

Let `X` be an algebraic stack with a smooth atlas `a : h_U ⟶ X` by a locally Noetherian scheme, for
instance a stack locally of finite type over a field. The *dimension* of `X` at a point `p ∈ |X|` is
`dim_u U - reldim_u a` for any `u : U` over `p`, where `reldim_u a` is the relative dimension of `a`
at `u` (`SchPseudofunctor.relDimAt`). The dimension of `X` is the supremum of its dimensions at
points (Stacks, Definitions 100.12.2 (0AFN) and 100.12.3 (0AFP)). It may be negative, so it takes
values in the extended integers `EInt`, with `-∞` for the empty stack.

The difference does not depend on the atlas (Stacks, Lemma 100.12.1 (0AFM)). If `a : h_U ⟶ X` and
`b : h_V ⟶ X` are smooth and `u` and `v` have the same image in `|X|`, some étale chart `W` of
`U ×_X V` has a point `w` over both. As `W` is smooth over `U` and over `V`, its dimension at `w` is
both `dim_u U + reldim_v b` and `dim_v V + reldim_u a`. The definitions and results are stated for
pseudofunctors on schemes, and an atlas is assumed only where it is needed.

## Main declarations

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt`: the dimension at a point.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt_add_relDimAt`: its computation on any smooth
  morphism from a locally Noetherian scheme, with `dimAt_eq_sub` and `dimAt_eq_top` the cases of
  finite and infinite dimension.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt_eq_add_relDimAt`: the dimension along a smooth
  morphism.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt_ne_top`: finiteness for stacks locally of finite
  type over a field.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt_eq_of_isEtaleSpace`: étale morphisms preserve
  the dimension at a point.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim`: the dimension.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dimAt_ofScheme`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim_ofScheme`: agreement with schemes, with
  `dimAt_of_smoothOfRelativeDimension` the case of a smooth scheme over a field.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim_eq_add_of_relDimAt_eq`: the dimension of the
  source of a smooth morphism of constant relative dimension `g` which is surjective on points, with
  `topologicalKrullDim_eq_dim_add_of_smoothAtlas` the case of a smooth atlas and
  `dim_eq_neg_of_smoothAtlas` that of an atlas `Spec K ⟶ X`, where the dimension is `-g`.
* `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim_eq_of_isEtaleSpace_of_surjective`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim_eq_of_isEquivalence`,
  `TauCeti.AlgebraicGeometry.SchPseudofunctor.dim_le_of_isEtaleSpace`: étale morphisms surjective on
  points, in particular equivalences, preserve dimension, and étale morphisms do not increase it.

## References

* [Stacks Project, Lemma 100.12.1](https://stacks.math.columbia.edu/tag/0AFM)
* [Stacks Project, Definition 100.12.2](https://stacks.math.columbia.edu/tag/0AFN)
* [Stacks Project, Definition 100.12.3](https://stacks.math.columbia.edu/tag/0AFP)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry TauCeti.Stack ENat.WithBot
open StackInGroupoids hiding twoFiberProduct

universe u

variable {X Y : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- The value `d` is the dimension of `U` at `u` minus the relative dimension of `a` at `u`, for
some smooth morphism `a : h_U ⟶ X` from a locally Noetherian scheme and some `u : U` over `p`. -/
private def IsDimAt (p : X.pointSet) (d : WithTop ℤ) : Prop :=
  ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X) (u : U),
    RepresentableProperty Spaces.SmoothSpace a ∧ IsLocallyNoetherian U ∧ pointSetOfHom a u = p ∧
      toEInt (topologicalKrullDimAt U u) =
        ((d + ((relDimAt a (schemeEquivPointSet U u) : ℤ) : WithTop ℤ) : WithTop ℤ) : EInt)

/-- The local dimension of a scheme is an extended natural number, so subtracting an integer from it
makes sense in `ℤ ∪ {∞}`. -/
private theorem exists_eq_add (u : U) (n : ℕ) : ∃ d : WithTop ℤ,
    toEInt (topologicalKrullDimAt U u) = ((d + ((n : ℤ) : WithTop ℤ) : WithTop ℤ) : EInt) := by
  have h := topologicalKrullDimAt_nonneg u
  generalize topologicalKrullDimAt U u = e at h
  induction e using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact ⟨⊤, by rw [WithBot.coe_top, toEInt_top, top_add, WithBot.coe_top]⟩
    | coe m =>
      refine ⟨((m - n : ℤ) : WithTop ℤ), ?_⟩
      rw [← WithTop.coe_add, sub_add_cancel, ← toEInt_natCast_eq_coe_coe]
      norm_cast

/-- **Independence of the smooth chart** (Stacks, Lemma 100.12.1 (0AFM)): on an étale chart `W` of
`U ×_X V`, both corrected dimensions become the dimension of `W` minus the sum of the two relative
dimensions. -/
private theorem IsDimAt.unique {p : X.pointSet} {d d' : WithTop ℤ} (hd : IsDimAt p d)
    (hd' : IsDimAt p d') : d = d' := by
  obtain ⟨U, a, u, ha, _, rfl, hu⟩ := hd
  obtain ⟨V, b, v, hb, _, hab, hv⟩ := hd'
  have ha' := ha.locallyOfFiniteTypeSpace_of_smoothSpace
  have hb' := hb.locallyOfFiniteTypeSpace_of_smoothSpace
  obtain ⟨W, ψ, s, t, hψ, hs, ht, hW⟩ :=
    hb.isRepresentableBySpaces.exists_chart_twoFiberProduct_ofScheme a
  obtain ⟨w, hsw, htw⟩ := hW u v hab.symm
  let σ := twoFiberProduct.swap.{u + 1, u} a b
  have hσ : RepresentableProperty Spaces.IsEtaleSpace (ψ ≫ σ) := hψ.comp_of_isEquivalence σ
  have ht' : (ψ ≫ σ) ≫ twoFiberProduct.fst.{u + 1, u} b a =
      ofSheafMap (Scheme.fppfTopology.yoneda.map t) := by
    rw [← ht]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (α_ _ _ _ ≪≫ whiskerLeftIso ψ (twoFiberProduct.swapCompFst.{u + 1, u} a b))
  have : Smooth s := Spaces.SmoothSpace.yoneda_map_iff.1
    (hb.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.smoothSpace) hψ hs)
  have : Smooth t := Spaces.SmoothSpace.yoneda_map_iff.1
    (ha.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.smoothSpace) hσ ht')
  have h₁ := s.topologicalKrullDimAt_eq_add_fiberDimAt w
  rw [fiberDimAt_eq_relDimAt hb' hψ hs, ht, pointSetOfHom_ofSheafMap_yoneda_map, htw, hsw] at h₁
  have h₂ := t.topologicalKrullDimAt_eq_add_fiberDimAt w
  rw [fiberDimAt_eq_relDimAt ha' hσ ht', pointSetOfHom_eq_of_iso (α_ _ _ _ ≪≫
    whiskerLeftIso ψ (twoFiberProduct.swapCompSnd.{u + 1, u} a b)), hs,
    pointSetOfHom_ofSheafMap_yoneda_map, hsw, htw] at h₂
  have h := congrArg toEInt (h₁.symm.trans h₂)
  rw [toEInt_add, toEInt_add, hu, hv, ← coe_add_intCast_natCast, ← coe_add_intCast_natCast,
    WithBot.coe_inj, add_right_comm] at h
  exact WithTop.add_right_cancel WithTop.coe_ne_top (WithTop.add_right_cancel WithTop.coe_ne_top h)

open Classical in
/-- The *dimension* `dim_p X ∈ ℤ ∪ {∞}` of `X` at a point `p ∈ |X|` (Stacks, Definition 100.12.2
(0AFN)): the dimension of `U` at `u` minus the relative dimension of `a` at `u`, for any smooth
morphism `a : h_U ⟶ X` from a locally Noetherian scheme and any `u : U` over `p`. It does not depend
on these choices (`dimAt_add_relDimAt`). If there is no such morphism, the value is `0`. -/
@[stacks 0AFN]
noncomputable def dimAt (X : SchPseudofunctor.{u}) (p : X.pointSet) : WithTop ℤ :=
  if h : ∃ d, IsDimAt p d then h.choose else 0

private theorem IsDimAt.dimAt_eq {p : X.pointSet} {d : WithTop ℤ} (h : IsDimAt p d) :
    dimAt X p = d := by
  have h' : ∃ d, IsDimAt p d := ⟨d, h⟩
  rw [dimAt, dite_eq_left h']
  exact h'.choose_spec.unique h

/-- **Computing the dimension on a smooth chart** (Stacks, Lemma 100.12.1 (0AFM)). For a smooth
morphism `a : h_U ⟶ X` representable by algebraic spaces, with `U` locally Noetherian, and `u : U`,
the dimension of `X` at the image of `u` plus the relative dimension of `a` at `u` is the dimension
of `U` at `u`. In particular this holds for the smooth atlases of `X` and does not depend on the
atlas. -/
@[stacks 0AFM]
theorem dimAt_add_relDimAt [IsLocallyNoetherian U]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : RepresentableProperty Spaces.SmoothSpace a)
    (u : U) :
    ((dimAt X (pointSetOfHom a u) + ((relDimAt a (schemeEquivPointSet U u) : ℤ) : WithTop ℤ) :
      WithTop ℤ) : EInt) = toEInt (topologicalKrullDimAt U u) := by
  obtain ⟨d, hd⟩ := exists_eq_add u (relDimAt a (schemeEquivPointSet U u))
  rw [IsDimAt.dimAt_eq ⟨U, a, u, ha, ‹_›, rfl, hd⟩, hd]

/-- If `U` has finite dimension `n` at `u`, the dimension of `X` at the image of `u` under a smooth
morphism `a : h_U ⟶ X` is the integer `n` minus the relative dimension of `a` at `u`. -/
theorem dimAt_eq_sub [IsLocallyNoetherian U] {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : RepresentableProperty Spaces.SmoothSpace a) {u : U} {n : ℕ}
    (hn : topologicalKrullDimAt U u = n) :
    dimAt X (pointSetOfHom a u) = ((n - relDimAt a (schemeEquivPointSet U u) : ℤ) : WithTop ℤ) :=
  IsDimAt.dimAt_eq ⟨U, a, u, ha, ‹_›, rfl, by
    rw [hn, ← WithTop.coe_add, sub_add_cancel, toEInt_natCast_eq_coe_coe]⟩

/-- If `U` has infinite dimension at `u`, then `X` has infinite dimension at the image of `u` under
a smooth morphism `h_U ⟶ X`. -/
theorem dimAt_eq_top [IsLocallyNoetherian U] {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : RepresentableProperty Spaces.SmoothSpace a) {u : U}
    (hu : topologicalKrullDimAt U u = ⊤) : dimAt X (pointSetOfHom a u) = ⊤ :=
  IsDimAt.dimAt_eq ⟨U, a, u, ha, ‹_›, rfl, by rw [hu, toEInt_top, top_add, WithBot.coe_top]⟩

/-- **Agreement with schemes.** The dimension at a point of the stack of a locally Noetherian scheme
is that of the scheme. -/
@[simp]
theorem dimAt_ofScheme [IsLocallyNoetherian U] (u : U) :
    (dimAt (ofScheme U).toSchPseudofunctor (schemeEquivPointSet U u) : EInt) =
      toEInt (topologicalKrullDimAt U u) := by
  have h : RepresentableProperty Spaces.IsEtaleSpace (𝟙 (ofScheme U).toSchPseudofunctor) :=
    representableProperty_isEtaleSpace_of_isEquivalence _
  rw [← dimAt_add_relDimAt (h.of_le fun _ _ _ h ↦ h.smoothSpace) u,
    relDimAt_eq_zero_of_isEtaleSpace h, pointSetOfHom_id, Nat.cast_zero, WithTop.coe_zero, add_zero]

/-- A scheme smooth of relative dimension `n` over a field has dimension `n` at every point of its
stack. -/
theorem dimAt_of_smoothOfRelativeDimension {K : Type u} [Field K] (n : ℕ) (h : U ⟶ Spec (.of K))
    [SmoothOfRelativeDimension n h] (u : U) :
    (dimAt (ofScheme U).toSchPseudofunctor (schemeEquivPointSet U u) : EInt) = (n : ℤ) := by
  have : Smooth h := SmoothOfRelativeDimension.smooth n h
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian h
  rw [dimAt_ofScheme, h.topologicalKrullDimAt_eq_add_fiberDimAt, topologicalKrullDimAt_spec_field,
    h.fiberDimAt_eq_of_smoothOfRelativeDimension n, zero_add, toEInt_natCast]

/-- **Dimension along a smooth morphism.** Let `f : X ⟶ Y` be smooth and representable by algebraic
spaces, let `b : h_V ⟶ Y` be smooth with `V` locally Noetherian, and let `v : V` and `p ∈ |X|` have
the same image in `|Y|`. Then the dimension of `X` at `p` is that of `Y` at the image of `p` plus
the relative dimension of `f` at `p`. For `b` a smooth atlas see `dimAt_eq_add_relDimAt`. -/
theorem dimAt_eq_add_relDimAt_of_pointSetOfHom_eq [IsLocallyNoetherian V]
    {b : (ofScheme V).toSchPseudofunctor ⟶ Y} (hb : RepresentableProperty Spaces.SmoothSpace b)
    {f : X ⟶ Y} (hf : RepresentableProperty Spaces.SmoothSpace f) {p : X.pointSet} {v : V}
    (hv : pointSetOfHom b v = pointSetMap f p) :
    dimAt X p = dimAt Y (pointSetMap f p) + ((relDimAt f p : ℤ) : WithTop ℤ) := by
  have hb' := hb.locallyOfFiniteTypeSpace_of_smoothSpace
  have hf' := hf.locallyOfFiniteTypeSpace_of_smoothSpace
  -- An étale chart `W` of `V ×_Y X` is smooth over `V` and over `X`.
  obtain ⟨W, ψ, h, hψ, hh, hW⟩ := hf.isRepresentableBySpaces.exists_chart_twoFiberProduct b
  obtain ⟨w, hhw, hw⟩ := hW v p hv
  have : Smooth h := Spaces.SmoothSpace.yoneda_map_iff.1
    (hf.prop_of_isEtaleSpace (fun _ _ _ h ↦ h.smoothSpace) hψ hh)
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian h
  have hc : RepresentableProperty Spaces.SmoothSpace
      (ψ ≫ twoFiberProduct.snd.{u + 1, u} b f) :=
    (hψ.of_le fun _ _ _ h ↦ h.smoothSpace).comp (hb.baseChange_snd f)
  have hrel : relDimAt (ψ ≫ twoFiberProduct.snd.{u + 1, u} b f) (schemeEquivPointSet W w) =
      relDimAt b (schemeEquivPointSet V v) := by
    rw [relDimAt_comp_of_isEtaleSpace hψ (hb'.baseChange_snd f), pointSetMap_schemeEquivPointSet,
      relDimAt_snd hb', pointSetMap_pointSetOfHom, hh, pointSetOfHom_ofSheafMap_yoneda_map, hhw]
  have h₁ := dimAt_add_relDimAt hc w
  rw [h.topologicalKrullDimAt_eq_add_fiberDimAt, hhw, toEInt_add, ← dimAt_add_relDimAt hb v, hv,
    fiberDimAt_eq_relDimAt hf' hψ hh, hrel, hw, ← coe_add_intCast_natCast, WithBot.coe_inj,
    add_right_comm] at h₁
  exact WithTop.add_right_cancel WithTop.coe_ne_top h₁

/-- **Dimension along a smooth morphism** to a stack with a smooth atlas by a locally Noetherian
scheme: the dimension of `X` at `p` is that of `Y` at the image of `p` plus the relative dimension
of `f` at `p`. -/
theorem dimAt_eq_add_relDimAt [IsLocallyNoetherian V]
    {b : (ofScheme V).toSchPseudofunctor ⟶ Y} (hb : SmoothAtlas b) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.SmoothSpace f) (p : X.pointSet) :
    dimAt X p = dimAt Y (pointSetMap f p) + ((relDimAt f p : ℤ) : WithTop ℤ) :=
  have ⟨_, hv⟩ := hb.pointSetOfHom_surjective (pointSetMap f p)
  dimAt_eq_add_relDimAt_of_pointSetOfHom_eq hb.smoothSpace hf hv

/-- Étale morphisms representable by algebraic spaces, for instance equivalences and open
immersions, preserve the dimension at a point. -/
theorem dimAt_eq_of_isEtaleSpace {f : X ⟶ Y} (hf : RepresentableProperty Spaces.IsEtaleSpace f)
    (p : X.pointSet) : dimAt X p = dimAt Y (pointSetMap f p) := by
  have hf' := hf.of_le fun _ _ _ h ↦ h.smoothSpace
  by_cases h : ∃ d, IsDimAt (pointSetMap f p) d
  · obtain ⟨_, V, b, v, hb, _, hv, -⟩ := h
    rw [dimAt_eq_add_relDimAt_of_pointSetOfHom_eq hb hf' hv, relDimAt_eq_zero_of_isEtaleSpace hf,
      Nat.cast_zero, WithTop.coe_zero, add_zero]
  · -- A smooth morphism from a scheme to `X` gives one to `Y`, so neither has one here.
    have h' : ¬ ∃ d, IsDimAt p d := by
      rintro ⟨_, U, a, u, ha, _, rfl, -⟩
      obtain ⟨d, hd⟩ := exists_eq_add u (relDimAt (a ≫ f) (schemeEquivPointSet U u))
      exact h ⟨d, U, a ≫ f, u, ha.comp hf', ‹_›, (pointSetMap_pointSetOfHom a f u).symm, hd⟩
    rw [dimAt, dimAt, dite_eq_right h, dite_eq_right h']

/-- Over a field `K`, a stack with a smooth morphism from a scheme locally of finite type over `K`
has finite dimension at every point of the image. -/
theorem dimAt_ne_top {K : Type u} [Field K] (g : U ⟶ Spec (.of K)) [LocallyOfFiniteType g]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : RepresentableProperty Spaces.SmoothSpace a)
    (u : U) : dimAt X (pointSetOfHom a u) ≠ ⊤ := by
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨n, hn⟩ := g.exists_fiberDimAt_eq_natCast u
  rw [g.fiberDimAt_eq_topologicalKrullDimAt_of_subsingleton] at hn
  rw [dimAt_eq_sub ha hn]
  exact WithTop.coe_ne_top

/-! ### The dimension -/

/-- The *dimension* `dim X ∈ {-∞} ∪ ℤ ∪ {∞}` of `X` (Stacks, Definition 100.12.3 (0AFP)): the
supremum of the dimensions at the points of `|X|`. -/
@[stacks 0AFP]
noncomputable def dim (X : SchPseudofunctor.{u}) : EInt :=
  ⨆ p : X.pointSet, (dimAt X p : EInt)

/-- Unfolds the dimension to the supremum of the dimensions at points. -/
theorem dim_def (X : SchPseudofunctor.{u}) : dim X = ⨆ p : X.pointSet, (dimAt X p : EInt) :=
  (rfl)

/-- The dimension at a point is at most the dimension. -/
theorem dimAt_le_dim (p : X.pointSet) : (dimAt X p : EInt) ≤ dim X :=
  le_iSup (fun p ↦ (dimAt X p : EInt)) p

/-- The dimension of `X` is `-∞` exactly when `X` has no points. -/
@[simp]
theorem dim_eq_bot_iff : dim X = ⊥ ↔ IsEmpty X.pointSet := by
  simp [dim_def, iSup_eq_bot, isEmpty_iff]

/-- The dimension of `X` is the supremum of the dimensions at the images of the points of a scheme
surjecting onto `|X|`, such as a smooth atlas. -/
theorem dim_eq_iSup_of_surjective {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : Function.Surjective (pointSetOfHom a)) :
    dim X = ⨆ u : U, (dimAt X (pointSetOfHom a u) : EInt) :=
  (ha.iSup_comp fun p ↦ (dimAt X p : EInt)).symm

/-- **Agreement with schemes.** The dimension of the stack of a locally Noetherian scheme is the
dimension of the scheme. -/
theorem dim_ofScheme (U : Scheme.{u}) [IsLocallyNoetherian U] :
    dim (ofScheme U).toSchPseudofunctor = toEInt (topologicalKrullDim U) := by
  rw [iSup_topologicalKrullDimAt, toEInt_iSup, dim_def, ← (schemeEquivPointSet U).iSup_comp]
  simp_rw [dimAt_ofScheme]

/-- **Agreement with schemes**, in simp normal form: `simp` rewrites the pseudofunctor of
`ofScheme U` to the discrete pseudofunctor of the presheaf represented by `U`. -/
@[simp]
theorem dim_ofPresheaf_yoneda_obj (U : Scheme.{u}) [IsLocallyNoetherian U] :
    dim (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) = toEInt (topologicalKrullDim U) := by
  rw [← ofScheme_toSchPseudofunctor, dim_ofScheme]

/-- **Dimension along a smooth morphism of constant relative dimension.** Let `Y` have a smooth
atlas by a locally Noetherian scheme, and let `f : X ⟶ Y` be smooth, representable by algebraic
spaces, surjective on points and of relative dimension `g` at every point. Then
`dim X = dim Y + g`. -/
theorem dim_eq_add_of_relDimAt_eq [IsLocallyNoetherian V]
    {b : (ofScheme V).toSchPseudofunctor ⟶ Y} (hb : SmoothAtlas b) {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.SmoothSpace f) (hs : Function.Surjective (pointSetMap f))
    {g : ℕ} (hg : ∀ p, relDimAt f p = g) : dim X = dim Y + ((g : ℤ) : EInt) := by
  rw [dim_def, dim_def, WithBotTop.iSup_add_intCast, ← hs.iSup_comp]
  simp_rw [dimAt_eq_add_relDimAt hb hf, hg, coe_add_intCast_natCast, toEInt_natCast]

/-- If a locally Noetherian scheme `U` is a smooth atlas of `X` of relative dimension `g` at every
point, then `dim U = dim X + g`. This applies to the atlas `U ⟶ [U/G]` for a smooth group `G` of
dimension `g`. -/
theorem topologicalKrullDim_eq_dim_add_of_smoothAtlas [IsLocallyNoetherian U]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) {g : ℕ}
    (hg : ∀ p, relDimAt a p = g) :
    toEInt (topologicalKrullDim U) = dim X + ((g : ℤ) : EInt) := by
  rw [← dim_ofScheme]
  exact dim_eq_add_of_relDimAt_eq ha ha.smoothSpace
    (pointSetOfHom_surjective_iff.1 ha.pointSetOfHom_surjective) hg

/-- A stack with a smooth atlas `Spec K ⟶ X` of relative dimension `g`, for a field `K`, has
dimension `-g`. This applies to the classifying stack of a smooth group of dimension `g` over
`K`. -/
theorem dim_eq_neg_of_smoothAtlas {K : Type u} [Field K]
    {a : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) {g : ℕ}
    (hg : ∀ p, relDimAt a p = g) : dim X = ((-g : ℤ) : EInt) := by
  have h := topologicalKrullDim_eq_dim_add_of_smoothAtlas ha hg
  rw [topologicalKrullDim_Spec, ringKrullDim_eq_zero_of_field, toEInt_zero] at h
  rw [← WithBotTop.add_intCast_neg_cancel_right (dim X) g, ← h, zero_add]

/-- An étale morphism which is surjective on points, for instance an étale atlas of a
Deligne-Mumford stack, preserves the dimension. -/
theorem dim_eq_of_isEtaleSpace_of_surjective {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.IsEtaleSpace f) (hs : Function.Surjective (pointSetMap f)) :
    dim X = dim Y := by
  rw [dim_def, dim_def, ← hs.iSup_comp]
  simp_rw [dimAt_eq_of_isEtaleSpace hf]

/-- **Invariance under equivalence.** Fibrewise equivalent stacks have the same dimension. -/
theorem dim_eq_of_isEquivalence (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : dim X = dim Y :=
  dim_eq_of_isEtaleSpace_of_surjective (representableProperty_isEtaleSpace_of_isEquivalence f)
    (pointSetMap_bijective_of_isEquivalence f).surjective

/-- An étale morphism does not increase dimension: for instance an open substack has dimension at
most that of the stack. -/
theorem dim_le_of_isEtaleSpace {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.IsEtaleSpace f) : dim X ≤ dim Y := by
  rw [dim_def]
  refine iSup_le fun p ↦ ?_
  rw [dimAt_eq_of_isEtaleSpace hf]
  exact dimAt_le_dim _

end TauCeti.AlgebraicGeometry.SchPseudofunctor
