/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Topology.Sets.Closeds
import TauCeti.CategoryTheory.Comma.Over.OverClass
import TauCeti.Topology.Sets.Closeds

/-!
# Opens of a scheme over a base

For a scheme `T` over `S`, an open `W` of `T` is a scheme over `S` through `W ⟶ T ⟶ S`, and its
inclusion is a morphism over `S`. This file packages these as the functor
`AlgebraicGeometry.Scheme.overOpensFunctor`, its values `AlgebraicGeometry.Scheme.overOpens` and
the inclusions `AlgebraicGeometry.Scheme.overOpensι`. A morphism `f : T' ⟶ T` over `S` with
`f⁻¹ Z ⊆ Z'` for closed subsets `Z ⊆ T` and `Z' ⊆ T'` restricts to the complements,
`AlgebraicGeometry.Scheme.overComplMap : T' ∖ Z' ⟶ T ∖ Z`.

## Main declarations

* `AlgebraicGeometry.Scheme.overOpensFunctor`: the opens of `T` as schemes over `S`;
* `AlgebraicGeometry.Scheme.overOpensFunctorTopIso`: `T` is the open `⊤` of `T`;
* `AlgebraicGeometry.Scheme.overOpens T W` and `AlgebraicGeometry.Scheme.overOpensι T W`: the open
  `W` of `T` as a scheme over `S`, with its inclusion into `T`;
* `AlgebraicGeometry.Scheme.overOpensMap`: the restriction `W' ⟶ W` of a morphism `f : T' ⟶ T` to
  opens with `W' ⊆ f⁻¹ W`;
* `AlgebraicGeometry.Scheme.overComplMap`: the restriction `T' ∖ Z' ⟶ T ∖ Z` of a morphism
  `f : T' ⟶ T` with `f⁻¹ Z ⊆ Z'`;
* `AlgebraicGeometry.Scheme.Hom.isOver_resLE`: for schemes with a chosen structure over `S`
  (`Scheme.Over`), the restriction of a morphism over `S` to opens is a morphism over `S`.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The restriction of a morphism over `S` to open subschemes of the source and the target is a
morphism over `S`. -/
instance Hom.isOver_resLE {X Y : Scheme.{u}} (S : Scheme.{u}) [X.Over S] [Y.Over S] (f : X ⟶ Y)
    [f.IsOver S] (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) : (f.resLE U V h).IsOver S :=
  homIsOver_of_comp_eq U.ι (f.resLE_comp_ι h)

variable {S : Scheme.{u}}

/-- The opens `U` of a scheme `X` over `S`, as schemes over `S` through the inclusion
`U ⟶ X`, with the inclusions of opens as morphisms: Mathlib's `Scheme.restrictFunctor` followed by
composition with the structure morphism of `X`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def overOpensFunctor (X : Over S) : X.left.Opens ⥤ Over S :=
  X.left.restrictFunctor ⋙ Over.map X.hom

/-- An open subscheme `W` of an `S`-scheme `T`, as an `S`-scheme through `W ⟶ T ⟶ S`: the value
of `overOpensFunctor T` at `W` (`overOpensFunctor_obj`). -/
abbrev overOpens (T : Over S) (W : T.left.Opens) : Over S :=
  Over.mk (W.ι ≫ T.hom)

/-- The inclusion of an open subscheme of an `S`-scheme, as a morphism of `S`-schemes. -/
abbrev overOpensι (T : Over S) (W : T.left.Opens) : overOpens T W ⟶ T :=
  Over.homMk W.ι

/-- The values of `overOpensFunctor T` are the open subschemes `overOpens T W`. -/
lemma overOpensFunctor_obj (T : Over S) (W : T.left.Opens) :
    (overOpensFunctor T).obj W = overOpens T W :=
  (rfl)

/-- Two morphisms into opens `U` and `V` of `X` that agree as morphisms into an open `W` containing
both factor through `U ⊓ V`, which is the pullback of `U` and `V` over `W`. -/
theorem exists_overOpensFunctor_inf {X Z : Over S} {U V W : X.left.Opens} (hU : U ≤ W)
    (hV : V ≤ W) (a : Z ⟶ (overOpensFunctor X).obj U) (b : Z ⟶ (overOpensFunctor X).obj V)
    (h : a ≫ (overOpensFunctor X).map (homOfLE hU) = b ≫ (overOpensFunctor X).map (homOfLE hV)) :
    ∃ k : Z ⟶ (overOpensFunctor X).obj (U ⊓ V),
      k ≫ (overOpensFunctor X).map (homOfLE inf_le_left) = a ∧
        k ≫ (overOpensFunctor X).map (homOfLE inf_le_right) = b := by
  have hpb := isPullback_opens_inf_le hU hV
  let l : Z.left ⟶ ((overOpensFunctor X).obj (U ⊓ V)).left :=
    hpb.lift a.left b.left (congrArg CommaMorphism.left h)
  have hl : l ≫ ((overOpensFunctor X).map (homOfLE inf_le_left)).left = a.left :=
    hpb.lift_fst _ _ _
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl, Over.OverMorphism.ext (hpb.lift_snd _ _ _)⟩
  rw [← Over.w ((overOpensFunctor X).map (homOfLE inf_le_left)), ← Category.assoc, hl]
  exact Over.w a

/-- `X` is the open `⊤` of `X`, as a scheme over `S`. -/
@[expose, simps! hom_left inv_left]
noncomputable def overOpensFunctorTopIso (X : Over S) : X ≅ (overOpensFunctor X).obj ⊤ :=
  Over.isoMk X.left.topIso.symm (Scheme.toIso_inv_ι_assoc X.left X.hom)

instance (T : Over S) (W : T.left.Opens) : IsOpenImmersion (overOpensι T W).left :=
  inferInstanceAs (IsOpenImmersion W.ι)

instance (T : Over S) (W : T.left.Opens) : Mono (overOpensι T W) :=
  (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono W.ι))

section opensMap

variable {T' T : Over S} (f : T' ⟶ T) {W' : T'.left.Opens} {W : T.left.Opens}
  (h : W' ≤ f.left ⁻¹ᵁ W)

/-- For a morphism `f : T' ⟶ T` of `S`-schemes and opens `W ⊆ T` and `W' ⊆ f⁻¹ W`, the restriction
`W' ⟶ W` of `f`. -/
noncomputable def overOpensMap : overOpens T' W' ⟶ overOpens T W :=
  Over.homMk (f.left.resLE W W' h) (by
    dsimp only [overOpens, Over.mk_hom]
    rw [Hom.resLE_comp_ι_assoc, Over.w])

@[simp]
lemma overOpensMap_left : (overOpensMap f h).left = f.left.resLE W W' h := (rfl)

@[reassoc (attr := simp)]
lemma overOpensMap_comp_overOpensι :
    overOpensMap f h ≫ overOpensι T W = overOpensι T' W' ≫ f := by
  ext1
  simp only [Over.comp_left, overOpensMap_left, overOpensι, Over.homMk_left]
  exact Hom.resLE_comp_ι _ _

@[simp]
lemma overOpensMap_id (h : W ≤ Over.Hom.left (𝟙 T) ⁻¹ᵁ W) : overOpensMap (𝟙 T) h = 𝟙 _ := by
  rw [← cancel_mono (overOpensι T W), overOpensMap_comp_overOpensι, Category.id_comp,
    Category.comp_id]

@[reassoc (attr := simp)]
lemma overOpensMap_comp_overOpensMap {T'' : Over S} (g : T'' ⟶ T') {W'' : T''.left.Opens}
    (h' : W'' ≤ g.left ⁻¹ᵁ W') :
    overOpensMap g h' ≫ overOpensMap f h =
      overOpensMap (g ≫ f) (h'.trans (g.left.preimage_mono h)) := by
  rw [← cancel_mono (overOpensι T W), Category.assoc, overOpensMap_comp_overOpensι,
    overOpensMap_comp_overOpensι_assoc, overOpensMap_comp_overOpensι]

end opensMap

section complMap

variable {T' T : Over S} (f : T' ⟶ T) {Z' : Closeds T'.left} {Z : Closeds T.left}
  (h : f.left ⁻¹' Z ⊆ Z')

/-- For a morphism `f : T' ⟶ T` of `S`-schemes and closed subsets `Z ⊆ T` and `Z' ⊆ T'` with
`f⁻¹ Z ⊆ Z'`, the restriction `T' ∖ Z' ⟶ T ∖ Z` of `f`. -/
noncomputable def overComplMap : overOpens T' Z'.compl ⟶ overOpens T Z.compl :=
  overOpensMap f
    -- `trans_eq rfl` restates the bound with the open `f ⁻¹ᵁ Z.compl` that `overOpensMap` expects,
    -- which is only definitionally `(Z.preimage _).compl`; without it, rewriting fails.
    ((Closeds.compl_anti (show Z.preimage f.left.continuous ≤ Z' from h)).trans_eq rfl)

@[reassoc (attr := simp)]
lemma overComplMap_comp_overOpensι :
    overComplMap f h ≫ overOpensι T Z.compl = overOpensι T' Z'.compl ≫ f :=
  overOpensMap_comp_overOpensι f _

@[simp]
lemma overComplMap_id (h : Over.Hom.left (𝟙 T) ⁻¹' Z ⊆ Z) : overComplMap (𝟙 T) h = 𝟙 _ :=
  overOpensMap_id _

@[reassoc (attr := simp)]
lemma overComplMap_comp_overComplMap {T'' : Over S} (g : T'' ⟶ T') {Z'' : Closeds T''.left}
    (h' : g.left ⁻¹' Z' ⊆ Z'') :
    overComplMap g h' ≫ overComplMap f h =
      overComplMap (g ≫ f) (by intro x hx; exact h' (h (by simpa using hx))) :=
  overOpensMap_comp_overOpensMap f _ g _

end complMap

/-- The inclusion of an open `V` of an `S`-scheme `T` pulls a closed subset `Z ⊆ T` back to its
trace `Z ∩ V` on `V`, the closed subset `Z.preimage V.ι.continuous` of `V`. -/
lemma preimage_overOpensι_subset {T : Over S} (Z : Closeds T.left) (V : T.left.Opens) :
    (overOpensι T V).left ⁻¹' Z ⊆ (Z.preimage V.ι.continuous : Set V) := by
  simp

/-- For closed subsets `Z' ⊆ Z` of an `S`-scheme `T`, the identity of `T` pulls `Z'` back into `Z`.
-/
lemma preimage_id_subset {T : Over S} {Z' Z : Closeds T.left} (hZ : (Z' : Set T.left) ⊆ Z) :
    Over.Hom.left (𝟙 T) ⁻¹' Z' ⊆ Z := by
  intro x hx
  exact hZ (by simpa using hx)

/-- Let `f : V ⟶ T` be a morphism of `S`-schemes and `Z ⊆ T` closed. A morphism to `V` whose
composite with `f` factors through `T ∖ Z` factors through `V ∖ f⁻¹ Z`. -/
lemma exists_comp_overOpensι_preimage_eq {T V : Over S} (f : V ⟶ T) {Z : Closeds T.left}
    {Y : Over S} (g₁ : Y ⟶ overOpens T Z.compl) (g₂ : Y ⟶ V)
    (hg : g₁ ≫ overOpensι T Z.compl = g₂ ≫ f) :
    ∃ c : Y ⟶ overOpens V (Z.preimage f.left.continuous).compl, c ≫ overOpensι _ _ = g₂ := by
  have hg' : g₁.left ≫ Scheme.Opens.ι Z.compl = g₂.left ≫ f.left := by
    simpa using congrArg CommaMorphism.left hg
  let l := (isPullback_morphismRestrict f.left Z.compl).lift g₁.left g₂.left hg'
  have hl : l ≫ (f.left ⁻¹ᵁ Z.compl).ι = g₂.left := IsPullback.lift_snd _ _ _ _
  exact ⟨Over.homMk l ((reassoc_of% hl) V.hom |>.trans (Over.w g₂)), Over.OverMorphism.ext hl⟩

/-- A morphism to an open `V ⊆ T` whose composite with `V ⟶ T` factors through `T ∖ Z` factors
through `V ∖ Z`. -/
lemma exists_comp_overOpensι_eq {T : Over S} {Z : Closeds T.left} (V : T.left.Opens)
    {Y : Over S} (g₁ : Y ⟶ overOpens T Z.compl)
    (g₂ : Y ⟶ overOpens T V) (hg : g₁ ≫ overOpensι T Z.compl = g₂ ≫ overOpensι T V) :
    ∃ c : Y ⟶ overOpens (overOpens T V) (Z.preimage V.ι.continuous).compl,
      c ≫ overOpensι _ _ = g₂ :=
  exists_comp_overOpensι_preimage_eq (overOpensι T V) g₁ g₂ hg

/-- For closed `Z' ⊆ Z ⊆ T`, the complement of the trace of `Z` on `T ∖ Z'` is `T ∖ Z`: the
restriction `(T ∖ Z') ∖ Z ⟶ T ∖ Z` of the inclusion of `T ∖ Z'` is an isomorphism. -/
lemma isIso_overComplMap_overOpensι {T : Over S} {Z' Z : Closeds T.left}
    (hZ : (Z' : Set T.left) ⊆ Z) :
    IsIso (overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl)) := by
  let e := overComplMap (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl)
  have he : e.left ≫ Scheme.Opens.ι Z.compl =
      Scheme.Opens.ι (Z.preimage (Scheme.Opens.ι Z'.compl).continuous).compl ≫
        Scheme.Opens.ι Z'.compl := by
    have := congrArg CommaMorphism.left
      (overComplMap_comp_overOpensι (overOpensι T Z'.compl) (preimage_overOpensι_subset Z Z'.compl))
    simpa only [Over.comp_left, overOpensι, Over.homMk_left] using this
  have : IsIso e.left := by
    rw [(cancel_mono (Scheme.Opens.ι Z.compl)).1 (he.trans
      (Scheme.Opens.isoOfLE_hom_ι (Closeds.compl_anti hZ)).symm)]
    exact (Scheme.Opens.isoOfLE (Closeds.compl_anti hZ)).isIso_hom
  have : IsIso ((Over.forget S).map e) := by
    rwa [Over.forget_map]
  exact isIso_of_reflects_iso e (Over.forget S)

end AlgebraicGeometry.Scheme
