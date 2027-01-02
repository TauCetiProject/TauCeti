/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Base change and geometric fibres of finite étale schemes

Finite étale morphisms are stable under base change, so pulling back along `f : T ⟶ S`
restricts Mathlib's `Over.pullback f` to a functor `FiniteEtaleScheme.pullback f` from finite
étale `S`-schemes to finite étale `T`-schemes. Base change along identities and composites is
identified with the identity and with composites of base changes by `pullbackId` and
`pullbackComp`, whose components are those of `Over.pullbackId` and `Over.pullbackComp`. These
identifications are coherent: `pullbackComp x (𝟙 S)` is the base change of `pullbackId`
(`pullbackComp_id_inv_app_comp_eqToHom`), and the two identifications of base change along a
triple composite agree (`pullbackComp_comp_inv_app_comp_eqToHom`), up to the equalities
`x ≫ 𝟙 S = x` and `x ≫ f ≫ g = (x ≫ f) ≫ g`. In particular, base change along a scheme
isomorphism is an equivalence of categories (`pullbackIsoEquiv`).

Lifts of `a : T ⟶ S` to a finite étale `S`-scheme `Y` are sections of the base change `a^* Y`
(`exists_comp_hom_eq_iff_nonempty_hom`). So if the functors `a^*` and `b^*` are isomorphic, then `a`
lifts to `Y` exactly when `b` does (`exists_comp_eq_iff_of_pullback_iso`).

For a geometric point `x : Spec Ω ⟶ S`, with `Ω` a separably closed field, the
*geometric fibre functor* `FiniteEtaleScheme.fiber x` sends a finite étale `S`-scheme `X` to the
finite set attached to `X ×_S Spec Ω` by the classification of finite étale schemes over a
separably closed field. Its automorphism group is the étale fundamental group `π₁(S, x)`
(`FiniteEtaleScheme.EtaleFundamentalGroup x`), and an étale path from `x` to a geometric point
`y : Spec Ω' ⟶ S` (`FiniteEtaleScheme.EtalePath x y`) is a natural isomorphism
`fiber x ≅ fiber y`. Paths are not required to stay in a connected component and no base points
are chosen, so the paths between all geometric points of `S` form a groupoid whose identity,
inverse and composition are `Iso.refl`, `Iso.symm` and `Iso.trans`.

Further structure on these is developed elsewhere. `TauCeti.CategoryTheory.Aut.Torsor` makes
`π₁(S, y)` act simply transitively on the paths from `x` to `y` by postcomposition, and
`π₁(S, x)ᵐᵒᵖ` by precomposition; a path `γ` from `x` to `y` identifies `π₁(S, x)` with
`π₁(S, y)` by conjugation, `Iso.conjAut γ`, which is a homeomorphism for the profinite topologies
(`CategoryTheory.Iso.continuousConjAut`, in `TauCeti.CategoryTheory.Galois.Topology`). Over a
connected base any two geometric points are joined by a path
(`TauCeti.FiniteEtaleScheme.nonempty_fiber_iso`, in
`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category`), so the paths from `x` to `y` form a
torsor under `π₁(S, y)`; over a disconnected base,
`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Component` describes which geometric points are
joined by paths.

A finite étale scheme has as many points in a geometric fibre as its rank at the underlying
base point (`FiniteEtaleScheme.natCard_fiber_obj`), so the count is locally constant.
The formula uses `AlgebraicGeometry.Scheme.Hom.natCard_eq_finrank_of_etale` over the
separably closed field and Mathlib's base-change theorem
`AlgebraicGeometry.Scheme.Hom.finrank_pullback_snd`. Over a connected base, a count of one
at a chosen geometric point characterizes isomorphisms by Mathlib's rank-one criterion
`AlgebraicGeometry.Scheme.Hom.isIso_iff_finrank_eq`.

The fibre functor is corepresented by the geometric point itself:
`FiniteEtaleScheme.fiberCompInclIso` identifies `fiber x` with the set of lifts of `x` to
`X`, that is, with morphisms `Over.mk x ⟶ X` in `Over S`. Its proof combines the adjunction
`Over.map x ⊣ Over.pullback x` with `equivOfIsSepClosedFunctorCompInclIso`, which identifies
the finite set attached to a finite étale `Spec Ω`-scheme with its set of sections; the lift
attached to a point is that section composed with the projection `X ×_S Spec Ω ⟶ X`
(`fiberCompInclIso_hom_app_left`), naturally in `X` (`fiberCompInclIso_hom_app_map`).
Changing the geometric point along a morphism of bases is `pullbackCompFiberIso`, compatibly with
identities and composites (`pullbackCompFiberIso_id_hom_app`, `pullbackCompFiberIso_comp_hom_app`).
On lifts, `pullbackCompFiberIso` composes a lift to `X ×_S T` with the projection to `X`
(`fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left`); for a morphism `i : Z ⟶ X ×_S T`,
the lift given by the image of a point under `i` is the lift given by the point, followed by `i`
and the projection (`fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_map_left`).
These compatibilities make the étale fundamental group functorial in the scheme.

## Main definitions

* `TauCeti.FiniteEtaleScheme.pullback`: base change of finite étale schemes, with the projection
  `TauCeti.FiniteEtaleScheme.pullbackFst` to the original scheme.
* `TauCeti.FiniteEtaleScheme.fiber`: the geometric fibre functor at a geometric point.
* `TauCeti.FiniteEtaleScheme.EtaleFundamentalGroup x`: the étale fundamental group `π₁(S, x)`.
* `TauCeti.FiniteEtaleScheme.EtalePath x y`: étale paths from `x` to `y`.

## Main results

* `TauCeti.FiniteEtaleScheme.existsUnique_comp_π_eq` and
  `TauCeti.FiniteEtaleScheme.existsUnique_ι_comp_eq`: limits of finite étale schemes which base
  change along a morphism of bases `f` preserves, and all colimits, have their universal properties
  also for morphisms over `f`.
* `TauCeti.FiniteEtaleScheme.isIso_of_forall_isIso_pullback_map`: isomorphisms are detected on test
  schemes which meet every nonempty open and closed subset of the base.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* H. W. Lenstra, *Galois theory for schemes*, Section 5.
* The Stacks Project, Section 58.5 (*Finite étale covers of schemes*) and Section 58.6
  (tag 0BND, *Fundamental groups of schemes*).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T U V : Scheme.{u}}

/-- Base change of finite étale schemes along `f : T ⟶ S`, sending `X` to `X ×_S T` over `T`.
On underlying objects over the bases it is Mathlib's `Over.pullback f`. -/
@[expose] noncomputable def pullback (f : T ⟶ S) : FiniteEtaleScheme S ⥤ FiniteEtaleScheme T :=
  (finiteEtaleSchemeProperty T).lift ((finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f)
    fun X ↦ (finiteEtaleSchemeProperty_iff _).mpr
      ⟨inferInstanceAs (IsFinite (Limits.pullback.snd X.obj.hom f)),
        inferInstanceAs (Etale (Limits.pullback.snd X.obj.hom f))⟩

/-- Forgetting finiteness and étaleness, base change is `Over.pullback`. -/
@[simp]
theorem pullback_comp_ι (f : T ⟶ S) :
    pullback f ⋙ (finiteEtaleSchemeProperty T).ι =
      (finiteEtaleSchemeProperty S).ι ⋙ Over.pullback f :=
  (rfl)

/-- The scheme over `T` underlying a base change is `Over.pullback f` of the original. -/
@[simp]
theorem pullback_obj_obj (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    ((pullback f).obj X).obj = (Over.pullback f).obj X.obj :=
  (rfl)

/-- On morphisms, base change is `Over.pullback f`. -/
@[simp]
theorem pullback_map_hom (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (g : X ⟶ Y) :
    ((pullback f).map g).hom = (Over.pullback f).map g.hom :=
  (rfl)

/-- The projection of the base change `X ×_S T` of a finite étale `S`-scheme `X` to `X`. -/
-- The scheme underlying `(pullback f).obj X` is `Limits.pullback X.obj.hom f` only by unfolding
-- `pullback` (see `pullback_obj_obj`). The projection is given a name, so that the unfolding is
-- confined to this definition and the next three statements.
noncomputable def pullbackFst (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    ((pullback f).obj X).obj.left ⟶ X.obj.left :=
  Limits.pullback.fst X.obj.hom f

/-- The projection `pullbackFst f X` is the first projection of the fibre product of schemes. -/
theorem pullbackFst_def (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    pullbackFst f X = Limits.pullback.fst X.obj.hom f :=
  (rfl)

/-- The base change of a finite étale scheme is a fibre product of schemes. -/
theorem isPullback_pullbackFst (f : T ⟶ S) (X : FiniteEtaleScheme S) :
    IsPullback (pullbackFst f X) ((pullback f).obj X).obj.hom X.obj.hom f :=
  .of_hasPullback X.obj.hom f

/-- The projections of base changes are natural. -/
@[reassoc]
theorem pullback_map_fst (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (α : X ⟶ Y) :
    ((pullback f).map α).hom.left ≫ pullbackFst f Y = pullbackFst f X ≫ α.hom.left :=
  -- By `pullback_map_hom` and `pullbackFst_def` this is the first component of `Over.pullback f`.
  Limits.pullback.lift_fst ..

/-- For a morphism `α : Z ⟶ X ×_S T` of finite étale `T`-schemes to a base change, the composite of
`α` with the projection to `X` lies over `f : T ⟶ S`. -/
@[reassoc]
theorem hom_left_pullbackFst_hom (f : T ⟶ S) {Z : FiniteEtaleScheme T} {X : FiniteEtaleScheme S}
    (α : Z ⟶ (pullback f).obj X) :
    α.hom.left ≫ pullbackFst f X ≫ X.obj.hom = Z.obj.hom ≫ f := by
  rw [(isPullback_pullbackFst f X).w, Over.w_assoc]

/-- A morphism of schemes `g : Z ⟶ X` from a finite étale `T`-scheme to a finite étale `S`-scheme
which lies over `f : T ⟶ S` is the same as a morphism of finite étale `T`-schemes from `Z` to the
base change of `X`. -/
theorem existsUnique_hom_left_comp_pullbackFst_eq (f : T ⟶ S) {Z : FiniteEtaleScheme T}
    {X : FiniteEtaleScheme S} (g : Z.obj.left ⟶ X.obj.left)
    (hg : g ≫ X.obj.hom = Z.obj.hom ≫ f) :
    ∃! α : Z ⟶ (pullback f).obj X, α.hom.left ≫ pullbackFst f X = g := by
  have h := isPullback_pullbackFst f X
  refine ⟨ObjectProperty.homMk (Over.homMk (h.lift g Z.obj.hom hg) (h.lift_snd ..)), h.lift_fst ..,
    fun α hα ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.hom_ext ?_ ?_))⟩
  · exact hα.trans (h.lift_fst ..).symm
  · exact (Over.w α.hom).trans (h.lift_snd ..).symm

section LimitsOver

variable {J : Type*} [Category* J]

/-- **Morphisms to a limit over a morphism of bases.** Let `c` be a limit of finite étale
`S`-schemes `K.obj j` which base change along `f : T ⟶ S` preserves. Morphisms over `f` from a
finite étale `T`-scheme `Z` to `c.pt` are the compatible families of morphisms over `f` from `Z` to
the `K.obj j`. -/
theorem existsUnique_comp_π_eq (f : T ⟶ S) {K : J ⥤ FiniteEtaleScheme S} {c : Cone K}
    (hc : IsLimit c) [PreservesLimit K (pullback f)] {Z : FiniteEtaleScheme T}
    (g : ∀ j, Z.obj.left ⟶ (K.obj j).obj.left)
    (hg : ∀ j, g j ≫ (K.obj j).obj.hom = Z.obj.hom ≫ f)
    (hK : ∀ ⦃i j⦄ (v : i ⟶ j), g i ≫ (K.map v).hom.left = g j) :
    ∃! l : Z.obj.left ⟶ c.pt.obj.left, l ≫ c.pt.obj.hom = Z.obj.hom ≫ f ∧
      ∀ j, l ≫ (c.π.app j).hom.left = g j := by
  choose α hα hα' using fun j ↦ existsUnique_hom_left_comp_pullbackFst_eq f (g j) (hg j)
  have hmap {W : FiniteEtaleScheme T} {X Y : FiniteEtaleScheme S} (β : W ⟶ (pullback f).obj X)
      (v : X ⟶ Y) : (β ≫ (pullback f).map v).hom.left ≫ pullbackFst f Y =
        (β.hom.left ≫ pullbackFst f X) ≫ v.hom.left := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc, pullback_map_fst,
      Category.assoc]
  have hc' := isLimitOfPreserves (pullback f) hc
  let s : Cone (K ⋙ pullback f) :=
    { pt := Z
      π := { app := α
             naturality i j v := (Category.id_comp _).trans
              (hα' j _ ((hmap (α i) (K.map v)).trans (by rw [hα, hK]))).symm } }
  have hs (j) : hc'.lift s ≫ (pullback f).map (c.π.app j) = α j := hc'.fac s j
  refine ⟨(hc'.lift s).hom.left ≫ pullbackFst f c.pt, ⟨?_, fun j ↦ ?_⟩, fun l ⟨hl, hlg⟩ ↦ ?_⟩
  · rw [Category.assoc, hom_left_pullbackFst_hom]
  · rw [← hmap, hs, hα]
  · obtain ⟨β, rfl, -⟩ := existsUnique_hom_left_comp_pullbackFst_eq f l hl
    have : β = hc'.lift s := hc'.hom_ext fun j ↦
      (hα' j _ ((hmap β _).trans (hlg j))).trans (hs j).symm
    rw [this]

/-- **Morphisms from a colimit over a morphism of bases.** Let `c` be a colimit of finite étale
`T`-schemes `K.obj j`, and let `f : T ⟶ S`. Morphisms over `f` from `c.pt` to a finite étale
`S`-scheme `X` are the compatible families of morphisms over `f` from the `K.obj j` to `X`. -/
theorem existsUnique_ι_comp_eq (f : T ⟶ S) {K : J ⥤ FiniteEtaleScheme T} {c : Cocone K}
    (hc : IsColimit c) {X : FiniteEtaleScheme S} (g : ∀ j, (K.obj j).obj.left ⟶ X.obj.left)
    (hg : ∀ j, g j ≫ X.obj.hom = (K.obj j).obj.hom ≫ f)
    (hK : ∀ ⦃i j⦄ (v : i ⟶ j), (K.map v).hom.left ≫ g j = g i) :
    ∃! l : c.pt.obj.left ⟶ X.obj.left, l ≫ X.obj.hom = c.pt.obj.hom ≫ f ∧
      ∀ j, (c.ι.app j).hom.left ≫ l = g j := by
  choose α hα hα' using fun j ↦ existsUnique_hom_left_comp_pullbackFst_eq f (g j) (hg j)
  have hcomp {W W' : FiniteEtaleScheme T} (v : W ⟶ W') (β : W' ⟶ (pullback f).obj X) :
      (v ≫ β).hom.left ≫ pullbackFst f X = v.hom.left ≫ β.hom.left ≫ pullbackFst f X := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc]
  let s : Cocone K :=
    { pt := (pullback f).obj X
      ι := { app := α
             naturality i j v := (hα' i _ ((hcomp (K.map v) (α j)).trans
              (by rw [hα, hK]))).trans (Category.comp_id _).symm } }
  have hs (j) : c.ι.app j ≫ hc.desc s = α j := hc.fac s j
  refine ⟨(hc.desc s).hom.left ≫ pullbackFst f X, ⟨?_, fun j ↦ ?_⟩, fun l ⟨hl, hlg⟩ ↦ ?_⟩
  · rw [Category.assoc, hom_left_pullbackFst_hom]
  · rw [← hcomp, hs, hα]
  · obtain ⟨β, rfl, -⟩ := existsUnique_hom_left_comp_pullbackFst_eq f l hl
    have : β = hc.desc s := hc.hom_ext fun j ↦
      (hα' j _ ((hcomp _ β).trans (hlg j))).trans (hs j).symm
    rw [this]

end LimitsOver

/-- Lifts of `a : T ⟶ S` to a finite étale `S`-scheme `Y` are sections of the base change of `Y`
along `a`: there is one exactly when there is a morphism from the terminal object. -/
theorem exists_comp_hom_eq_iff_nonempty_hom (a : T ⟶ S) (Y : FiniteEtaleScheme S) :
    (∃ l : T ⟶ Y.obj.left, l ≫ Y.obj.hom = a) ↔
      Nonempty (ofHom (𝟙 T) ⟶ (pullback a).obj Y) := by
  -- The objects over `T` underlying `ofHom (𝟙 T)` and `(pullback a).obj Y` are `Over.mk (𝟙 T)` and
  -- `(Over.pullback a).obj Y.obj` by definition (`ofHom_obj` and `pullback_obj_obj`), so a morphism
  -- between the latter is one between the former.
  constructor
  · rintro ⟨l, hl⟩
    let g : Over.mk (𝟙 T) ⟶ (Over.pullback a).obj Y.obj :=
      Over.homMk (Limits.pullback.lift l (𝟙 T) (by simpa using hl)) (Limits.pullback.lift_snd _ _ _)
    exact ⟨ObjectProperty.homMk g⟩
  · rintro ⟨g⟩
    exact ⟨g.hom.left ≫ pullbackFst a Y,
      (Category.assoc _ _ _).trans ((hom_left_pullbackFst_hom a g).trans (Category.id_comp a))⟩

/-- **Lifting to finite étale covers.** If base change of finite étale schemes along `a : T ⟶ S` and
along `b : T ⟶ S` are isomorphic, then for each finite étale morphism `f : Y ⟶ S`, the morphism `a`
lifts to `Y` exactly when `b` does. -/
theorem exists_comp_eq_iff_of_pullback_iso {a b : T ⟶ S} (θ : pullback a ≅ pullback b)
    {Y : Scheme.{u}} (f : Y ⟶ S) [IsFinite f] [Etale f] :
    (∃ l : T ⟶ Y, l ≫ f = a) ↔ ∃ l : T ⟶ Y, l ≫ f = b :=
  (exists_comp_hom_eq_iff_nonempty_hom _ (ofHom f)).trans <|
    ((θ.app (ofHom f)).homToEquiv.nonempty_congr).trans
      (exists_comp_hom_eq_iff_nonempty_hom _ (ofHom f)).symm

/-- A morphism `α : X ⟶ Y` of finite étale `S`-schemes becomes an isomorphism after base change
along `f : T ⟶ S` if some `T`-scheme `R` is the base change of `X`, and also that of `Y`, through
`α`. -/
theorem isIso_pullback_map_of_isPullback (f : T ⟶ S) {X Y : FiniteEtaleScheme S} (α : X ⟶ Y)
    {R : Scheme.{u}} {j : R ⟶ X.obj.left} {r : R ⟶ T} (hX : IsPullback j r X.obj.hom f)
    (hY : IsPullback (j ≫ α.hom.left) r Y.obj.hom f) : IsIso ((pullback f).map α) := by
  have : IsIso ((Over.forget T).map ((Over.pullback f).map α.hom)) := by
    refine IsIso.of_isIso_fac_left (f := hX.isoPullback.hom) (h := hY.isoPullback.hom) ?_
    apply pullback.hom_ext <;> simp [Over.pullback_map_left]
  -- By `pullback_map_hom` this is `(Over.pullback f).map α.hom`, and the types of the two morphisms
  -- agree by unfolding `pullback`.
  have : IsIso ((finiteEtaleSchemeProperty T).ι.map ((pullback f).map α)) :=
    isIso_of_reflects_iso ((Over.pullback f).map α.hom) (Over.forget T)
  exact isIso_of_reflects_iso _ (finiteEtaleSchemeProperty T).ι

/-- A morphism `α : X ⟶ Y` of finite étale `S`-schemes which becomes an isomorphism after base
change along `x : W ⟶ S` has rank one at the points of `Y` over the image of `x`. -/
theorem finrank_hom_left_eq_one_of_isIso_pullback_map {X Y : FiniteEtaleScheme S} (α : X ⟶ Y)
    {W : Scheme.{u}} (x : W ⟶ S) [IsIso ((pullback x).map α)] {t : Y.obj.left}
    (ht : Y.obj.hom t ∈ Set.range x) : α.hom.left.finrank t = 1 := by
  obtain ⟨w, hw⟩ := ht
  obtain ⟨r, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback t w hw.symm
  let β := (pullback x).map α
  have hβ : IsIso β.hom.left := inferInstance
  -- By definition `pullback x` is `Over.pullback x` on underlying schemes.
  have hα : IsPullback β.hom.left (pullback.fst _ _) (pullback.fst _ _) α.hom.left :=
    Over.isPullback_pullback_map_left x α.hom
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hα.flip r).symm.trans
    (congrFun ((Scheme.Hom.isIso_iff_finrank_eq β.hom.left).mp hβ) r)

/-- A morphism of finite étale `S`-schemes is an isomorphism if and only if it has rank one at every
point of the target. -/
theorem isIso_iff_finrank_hom_left_eq_one {X Y : FiniteEtaleScheme S} (α : X ⟶ Y) :
    IsIso α ↔ ∀ t, α.hom.left.finrank t = 1 := by
  rw [← ObjectProperty.isIso_hom_iff, ← isIso_iff_of_reflects_iso _ (Over.forget S),
    Over.forget_map, Scheme.Hom.isIso_iff_finrank_eq, funext_iff]
  simp only [Over.forget_obj, Pi.one_apply]

/-- The points of `S` over which a morphism of finite étale `S`-schemes is not an isomorphism form
an open and closed subset. -/
theorem isClopen_image_finrank_hom_left_ne_one {X Y : FiniteEtaleScheme S} (α : X ⟶ Y) :
    IsClopen (Y.obj.hom '' {t | α.hom.left.finrank t ≠ 1}) :=
  have hE : IsClopen {t | α.hom.left.finrank t ≠ 1} :=
    (α.hom.left.isLocallyConstant_finrank.isClopen_fiber 1).compl
  ⟨Y.obj.hom.isClosedMap _ hE.1, Y.obj.hom.isOpenMap _ hE.2⟩

/-- **Isomorphisms of finite étale schemes are detected on a family of test schemes** `W i ⟶ S`:
if a morphism `α` becomes an isomorphism on all `W i`, it is an isomorphism as soon as the `W i`
meet the set of points of `S` over which `α` is not an isomorphism, unless that set is empty. -/
theorem isIso_of_forall_isIso_pullback_map_of_nonempty_imp {X Y : FiniteEtaleScheme S} (α : X ⟶ Y)
    {ι : Type*} {W : ι → Scheme.{u}} (x : ∀ i, W i ⟶ S)
    (hx : (Y.obj.hom '' {t | α.hom.left.finrank t ≠ 1}).Nonempty →
      ∃ i w, x i w ∈ Y.obj.hom '' {t | α.hom.left.finrank t ≠ 1})
    (h : ∀ i, IsIso ((pullback (x i)).map α)) : IsIso α := by
  refine (isIso_iff_finrank_hom_left_eq_one α).mpr fun t ↦ by_contra fun ht ↦ ?_
  obtain ⟨i, w, t', ht', hw⟩ := hx ⟨_, t, ht, rfl⟩
  have := h i
  exact ht' (finrank_hom_left_eq_one_of_isIso_pullback_map α (x i) ⟨w, hw.symm⟩)

/-- Isomorphisms of finite étale schemes are detected on a family of test schemes `W i ⟶ S` which
meets every nonempty open and closed subset of `S`: for instance on all geometric points, or on one
geometric point if `S` is connected. -/
theorem isIso_of_forall_isIso_pullback_map {X Y : FiniteEtaleScheme S} (α : X ⟶ Y) {ι : Type*}
    {W : ι → Scheme.{u}} (x : ∀ i, W i ⟶ S)
    (hx : ∀ C : Set S, IsClopen C → C.Nonempty → ∃ i w, x i w ∈ C)
    (h : ∀ i, IsIso ((pullback (x i)).map α)) : IsIso α :=
  isIso_of_forall_isIso_pullback_map_of_nonempty_imp α x
    (hx _ (isClopen_image_finrank_hom_left_ne_one α)) h

/-- Base change along the identity is the identity, with components those of
`Over.pullbackId`. -/
noncomputable def pullbackId : pullback (𝟙 S) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Over.pullbackId.app X.obj))
    fun f ↦ ObjectProperty.hom_ext _ (Over.pullbackId.hom.naturality f.hom)

/-- The components of `pullbackId.hom` are those of `Over.pullbackId.hom`. -/
@[simp]
theorem pullbackId_hom_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.hom.app X).hom = Over.pullbackId.hom.app X.obj :=
  (rfl)

/-- The components of `pullbackId.inv` are those of `Over.pullbackId.inv`. -/
@[simp]
theorem pullbackId_inv_app_hom (X : FiniteEtaleScheme S) :
    (pullbackId.inv.app X).hom = Over.pullbackId.inv.app X.obj :=
  (rfl)

/-- Base change along a composite is the composite of the base changes, with components those
of `Over.pullbackComp`. -/
noncomputable def pullbackComp (f : T ⟶ S) (g : S ⟶ U) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ ((Over.pullbackComp f g).app X.obj))
    fun h ↦ ObjectProperty.hom_ext _ ((Over.pullbackComp f g).hom.naturality h.hom)

/-- The components of `(pullbackComp f g).hom` are those of `Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_hom_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).hom.app X).hom = (Over.pullbackComp f g).hom.app X.obj :=
  (rfl)

/-- The components of `(pullbackComp f g).inv` are those of `Over.pullbackComp`. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : T ⟶ S) (g : S ⟶ U) (X : FiniteEtaleScheme U) :
    ((pullbackComp f g).inv.app X).hom = (Over.pullbackComp f g).inv.app X.obj :=
  (rfl)

/-- Base change along `x : T ⟶ S` of the identification `pullbackId` of base change along the
identity is the composition isomorphism `pullbackComp x (𝟙 S)`, up to the equality
`x ≫ 𝟙 S = x`. -/
@[reassoc]
theorem pullbackComp_id_inv_app_comp_eqToHom (x : T ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackComp x (𝟙 S)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.comp_id x)) =
      (pullback x).map (pullbackId.hom.app X) :=
  -- Morphisms of finite étale schemes, and `eqToHom` between them, are those of `Over T`.
  ObjectProperty.hom_ext _ (Over.pullbackComp_id_inv_app_comp_eqToHom x X.obj)

/-- The two ways of identifying base change along `x ≫ f ≫ g` with the composite of the base
changes along `g`, `f` and `x` agree, up to the equality `x ≫ f ≫ g = (x ≫ f) ≫ g`. -/
@[reassoc]
theorem pullbackComp_comp_inv_app_comp_eqToHom (x : V ⟶ T) (f : T ⟶ S) (g : S ⟶ U)
    (X : FiniteEtaleScheme U) :
    (pullbackComp x (f ≫ g)).inv.app X ≫
        eqToHom (congrArg (fun x ↦ (pullback x).obj X) (Category.assoc x f g).symm) =
      (pullback x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackComp x f).inv.app ((pullback g).obj X) ≫ (pullbackComp (x ≫ f) g).inv.app X :=
  -- As above, the identity is checked in `Over V`. The component lemmas reduce it to the coherence
  -- of `Over.pullbackCompIsoOfEq`, whose objects agree with these by `pullback_obj_obj`.
  ObjectProperty.hom_ext _ (by
    have h := Over.pullbackCompIsoOfEq_hom_app_eq (a := f) (b := g) (x := x)
      rfl rfl rfl (Category.assoc x f g).symm X.obj
    simp only [Over.pullbackCompIsoOfEq_hom_app, Over.pullbackCompIsoOfEq_rfl, Iso.symm_hom,
      Iso.symm_inv] at h
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
      pullbackComp_inv_app_hom, pullbackComp_hom_app_hom, pullback_map_hom]
    exact h)

private lemma eqToIso_congrArg_pullback_hom_app_hom {f g : T ⟶ S} (h : f = g)
    (X : FiniteEtaleScheme S) :
    ((eqToIso (congrArg pullback h)).hom.app X).hom =
      eqToHom (congrArg (fun k ↦ (Over.pullback k).obj X.obj) h) := by
  subst h; rfl

/-- Base change of finite étale schemes along a scheme isomorphism is an equivalence, with unit and
counit given directly by `pullbackId` and `pullbackComp`. -/
noncomputable def pullbackIsoEquiv (e : T ≅ S) :
    FiniteEtaleScheme S ≌ FiniteEtaleScheme T where
  functor := pullback e.hom
  inverse := pullback e.inv
  unitIso := pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
    pullbackComp e.inv e.hom
  counitIso := (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
    pullbackId
  functor_unitIso_comp X := by
    apply ObjectProperty.hom_ext
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom, pullbackId_inv_app_hom,
      pullbackId_hom_app_hom, pullbackComp_hom_app_hom, pullbackComp_inv_app_hom,
      ObjectProperty.FullSubcategory.id_hom]
    rw [eqToIso_congrArg_pullback_hom_app_hom e.inv_hom_id.symm,
      eqToIso_congrArg_pullback_hom_app_hom e.hom_inv_id]
    exact Over.pullback_iso_triangle e X.obj

/-- The forward functor of `pullbackIsoEquiv e` is base change along `e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_functor (e : T ≅ S) :
    (pullbackIsoEquiv e).functor = pullback e.hom :=
  (rfl)

/-- The inverse functor of `pullbackIsoEquiv e` is base change along `e.inv`. -/
@[simp]
theorem pullbackIsoEquiv_inverse (e : T ≅ S) :
    (pullbackIsoEquiv e).inverse = pullback e.inv :=
  (rfl)

/-- The unit of `pullbackIsoEquiv e` is built from `pullbackId` and `pullbackComp e.inv e.hom`. -/
@[simp]
theorem pullbackIsoEquiv_unitIso (e : T ≅ S) :
    (pullbackIsoEquiv e).unitIso ≪≫ eqToIso (by
      rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) =
      pullbackId.symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
        pullbackComp e.inv e.hom := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.comp_id _

/-- The counit of `pullbackIsoEquiv e` is built from `pullbackComp e.hom e.inv` and `pullbackId`. -/
@[simp]
theorem pullbackIsoEquiv_counitIso (e : T ≅ S) :
    eqToIso (by rw [pullbackIsoEquiv_functor, pullbackIsoEquiv_inverse]) ≪≫
      (pullbackIsoEquiv e).counitIso =
      (pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫
        pullbackId := by
  apply Iso.ext; apply NatTrans.ext; funext X
  exact Category.id_comp _

/-- Base change of finite étale schemes along an isomorphism is an equivalence of categories. -/
instance isEquivalence_pullback (f : T ⟶ S) [IsIso f] : (pullback f).IsEquivalence := by
  rw [← asIso_hom f, ← pullbackIsoEquiv_functor]
  exact (pullbackIsoEquiv (asIso f)).isEquivalence_functor

/-- Faithfulness of `FiniteEtaleScheme.pullback` composes along any factorization `h ≫ f = g` of
base morphisms. -/
theorem faithful_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Faithful] [(pullback f).Faithful] : (pullback g).Faithful :=
  Functor.Faithful.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

/-- Fullness of `FiniteEtaleScheme.pullback` composes along any factorization `h ≫ f = g` of base
morphisms. -/
theorem full_pullback_of_fac (h : T ⟶ S) (f : S ⟶ U) (g : T ⟶ U) (hfac : h ≫ f = g)
    [(pullback h).Full] [(pullback f).Full] : (pullback g).Full :=
  Functor.Full.of_iso (eqToIso (congrArg pullback hfac.symm) ≪≫ pullbackComp h f).symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The geometric fibre functor at a geometric point `x : Spec Ω ⟶ S`, for `Ω` separably
closed: a finite étale `S`-scheme `X` goes to the finite set classifying `X ×_S Spec Ω`. -/
@[expose] noncomputable def fiber (x : Spec (.of Ω) ⟶ S) : FiniteEtaleScheme S ⥤ FintypeCat.{u} :=
  pullback x ⋙ (equivOfIsSepClosed Ω).functor

/-- The geometric fibre functor is base change to the geometric point followed by the
classification of finite étale schemes over a separably closed field. -/
theorem fiber_def (x : Spec (.of Ω) ⟶ S) :
    fiber x = pullback x ⋙ (equivOfIsSepClosed Ω).functor :=
  (rfl)

/-- The cardinality of a geometric fibre of a finite étale scheme is its rank at the
underlying point of the base. -/
@[simp]
theorem natCard_fiber_obj (Y : FiniteEtaleScheme S) (x : Spec (.of Ω) ⟶ S) :
    Nat.card ((fiber x).obj Y) = Y.obj.hom.finrank (x default) := by
  rw [fiber_def, Functor.comp_obj]
  let Z := (pullback x).obj Y
  let e : Z.obj ≅ Over.mk Z.obj.hom := Over.isoMk (Iso.refl _)
  calc
    Nat.card ((equivOfIsSepClosed Ω).functor.obj Z) = Nat.card (Over.mk (𝟙 _) ⟶ Z.obj) :=
      Nat.card_congr ((equivOfIsSepClosedFunctorCompInclIso Ω).app Z).toEquiv
    _ = Nat.card (Over.mk (𝟙 _) ⟶ Over.mk Z.obj.hom) :=
      Nat.card_congr (Iso.homCongr (Iso.refl _) e)
    _ = Z.obj.hom.finrank default := Z.obj.hom.natCard_eq_finrank_of_etale default
    _ = Y.obj.hom.finrank (x default) := by
      rw [pullback_obj_obj]
      exact (congrArg (fun g ↦ Scheme.Hom.finrank g (default : Spec (.of Ω)))
        (Over.pullback_obj_hom x Y.obj)).trans
        (Y.obj.hom.finrank_pullback_snd x default)

/-- The cardinality of the geometric fibre is locally constant along a family of geometric points
whose underlying points vary continuously. -/
theorem isLocallyConstant_natCard_fiber_obj_of_continuous (Y : FiniteEtaleScheme S)
    {T : Type*} [TopologicalSpace T] {K : T → Type u} [∀ t, Field (K t)] [∀ t, IsSepClosed (K t)]
    (x : ∀ t, Spec (.of (K t)) ⟶ S) (hx : Continuous fun t ↦ x t default) :
    IsLocallyConstant fun t ↦ Nat.card ((fiber (x t)).obj Y) := by
  simpa only [natCard_fiber_obj, Function.comp_def] using
    Y.obj.hom.isLocallyConstant_finrank.comp_continuous hx

/-- The cardinality of the fibre over the geometric point defined by an algebraic closure of the
residue field is locally constant as the underlying base point varies. -/
theorem isLocallyConstant_natCard_fiber_obj (Y : FiniteEtaleScheme S) :
    IsLocallyConstant fun s : S ↦ Nat.card ((fiber (S.fromSpecAlgebraicClosure s)).obj Y) := by
  apply Y.isLocallyConstant_natCard_fiber_obj_of_continuous
  simpa only [Scheme.fromSpecAlgebraicClosure_apply] using (continuous_id' (X := S))

/-- A finite étale scheme over a connected base maps isomorphically to the base exactly when
its fibre at one chosen geometric point has cardinality one. -/
theorem isIso_hom_iff_natCard_fiber_obj_eq_one [PreconnectedSpace S] (Y : FiniteEtaleScheme S)
    (x : Spec (.of Ω) ⟶ S) : IsIso Y.obj.hom ↔ Nat.card ((fiber x).obj Y) = 1 := by
  rw [natCard_fiber_obj, Y.obj.hom.isIso_iff_finrank_eq_one (x default)]

/-- The **étale fundamental group** `π₁(S, x)` of a scheme `S` at a geometric point
`x : Spec Ω ⟶ S`: the group of automorphisms of the geometric fibre functor at `x` on finite
étale `S`-schemes. Its profinite topology is Mathlib's topology on automorphism groups of
functors to finite sets, available by importing `Mathlib.CategoryTheory.Galois.Topology`. -/
abbrev EtaleFundamentalGroup (x : Spec (.of Ω) ⟶ S) :=
  Aut (fiber x)

/-- The **étale paths** from a geometric point `x` to a geometric point `y` of a scheme `S`: the
natural isomorphisms between their geometric fibre functors on finite étale `S`-schemes. -/
abbrev EtalePath (x : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ S) :=
  fiber x ≅ fiber y

/-- The geometric fibre functor at `x` is corepresented by `x`: the fibre of `X` is naturally
the set of lifts of `x` to `X`, that is, of morphisms `Over.mk x ⟶ X` over `S`. -/
noncomputable def fiberCompInclIso (x : Spec (.of Ω) ⟶ S) :
    fiber x ⋙ FintypeCat.incl ≅
      (finiteEtaleSchemeProperty S).ι ⋙ coyoneda.obj (op (Over.mk x)) :=
  Iso.symm <| Functor.isoWhiskerLeft _
      (coyoneda.mapIso (Over.isoMk (Iso.refl _) :
          (Over.map x).obj (Over.mk (𝟙 _)) ≅ Over.mk x).op ≪≫
        (Over.mapPullbackAdj x).compCoyonedaIso.app (op (Over.mk (𝟙 _)))) ≪≫
    Functor.isoWhiskerLeft (pullback x) (equivOfIsSepClosedFunctorCompInclIso Ω).symm

/-- A lift `g : Over.mk x ⟶ X` of the geometric point `x` gives the point of the fibre
corresponding, under `equivOfIsSepClosedFunctorCompInclIso`, to the section of `X ×_S Spec Ω`
adjoint to `g` under `Over.map x ⊣ Over.pullback x`. -/
theorem fiberCompInclIso_inv_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (g : Over.mk x ⟶ X.obj) :
    (fiberCompInclIso x).inv.app X g =
      (equivOfIsSepClosedFunctorCompInclIso Ω).inv.app ((pullback x).obj X)
        ((Over.mapPullbackAdj x).homEquiv _ _ (Over.homMk (𝟙 _) ≫ g)) :=
  (rfl)

/-- A point `y` of the fibre gives the lift of `x` adjoint, under `Over.map x ⊣ Over.pullback x`,
to the section of `X ×_S Spec Ω` corresponding to `y` under
`equivOfIsSepClosedFunctorCompInclIso`. -/
theorem fiberCompInclIso_hom_app_apply (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    (fiberCompInclIso x).hom.app X y =
      Over.homMk (𝟙 _) ≫ ((Over.mapPullbackAdj x).homEquiv _ _).symm
        ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y) :=
  (rfl)

/-- The lift of `x` given by a point `y` of the fibre is the section of `X ×_S Spec Ω`
corresponding to `y` under `equivOfIsSepClosedFunctorCompInclIso`, composed with the projection
`X ×_S Spec Ω ⟶ X`. -/
theorem fiberCompInclIso_hom_app_left (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S)
    (y : (fiber x).obj X) :
    ((fiberCompInclIso x).hom.app X y).left =
      ((equivOfIsSepClosedFunctorCompInclIso Ω).hom.app ((pullback x).obj X) y).left ≫
        Limits.pullback.fst _ _ := by
  rw [fiberCompInclIso_hom_app_apply]
  simp only [Over.comp_left, Over.homMk_left, Category.id_comp]
  -- `Over.mapPullbackAdj` has no projection lemma for its hom-equivalence; this is the
  -- computation rule in its definition.
  rfl

/-- Naturality of `fiberCompInclIso`: the lift of `x` given by the image of a point `z` of the
fibre under `g : Y ⟶ Y'` is the lift given by `z`, followed by `g`. -/
@[reassoc]
theorem fiberCompInclIso_hom_app_map {x : Spec (.of Ω) ⟶ S} {Y Y' : FiniteEtaleScheme S}
    (g : Y ⟶ Y') (z : (fiber x).obj Y) :
    (fiberCompInclIso x).hom.app Y' ((fiber x).map g z) =
      (fiberCompInclIso x).hom.app Y z ≫ g.hom := by
  simpa using NatTrans.naturality_apply (fiberCompInclIso x).hom g z

variable (Ω) in
/-- The geometric fibre functor of `Spec Ω` at its identity point is the classification of
finite étale schemes over the separably closed field `Ω` by finite sets. -/
noncomputable def fiberIdIso : fiber (𝟙 (Spec (.of Ω))) ≅ (equivOfIsSepClosed Ω).functor :=
  Functor.isoWhiskerRight pullbackId _ ≪≫ Functor.leftUnitor _

variable (Ω) in
/-- The components of `fiberIdIso` are the images of those of `pullbackId`. -/
@[simp]
theorem fiberIdIso_hom_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).hom.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.hom.app X) :=
  (rfl)

variable (Ω) in
/-- The components of `(fiberIdIso Ω).inv` are the images of those of `pullbackId.inv`. -/
@[simp]
theorem fiberIdIso_inv_app (X : FiniteEtaleScheme (Spec (.of Ω))) :
    (fiberIdIso Ω).inv.app X = (equivOfIsSepClosed Ω).functor.map (pullbackId.inv.app X) :=
  (rfl)

/-- Base change along `f : T ⟶ S` followed by the geometric fibre at `x : Spec Ω ⟶ T` is the
geometric fibre at the composite geometric point `x ≫ f`. -/
noncomputable def pullbackCompFiberIso (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T) :
    pullback f ⋙ fiber x ≅ fiber (x ≫ f) :=
  Functor.isoWhiskerRight (pullbackComp x f).symm _

/-- The components of `pullbackCompFiberIso` are the images of those of `pullbackComp`. -/
@[simp]
theorem pullbackCompFiberIso_hom_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).hom.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).inv.app X) :=
  (rfl)

/-- The components of `(pullbackCompFiberIso f x).inv` are the images of those of
`pullbackComp`. -/
@[simp]
theorem pullbackCompFiberIso_inv_app (f : T ⟶ S) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso f x).inv.app X =
      (equivOfIsSepClosed Ω).functor.map ((pullbackComp x f).hom.app X) :=
  (rfl)

/-- Changing the geometric point along the identity: `pullbackCompFiberIso (𝟙 S) x` is the
geometric fibre of `pullbackId`, up to the equality `x ≫ 𝟙 S = x`. -/
@[reassoc]
theorem pullbackCompFiberIso_id_hom_app (x : Spec (.of Ω) ⟶ S) (X : FiniteEtaleScheme S) :
    (pullbackCompFiberIso (𝟙 S) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.comp_id x)) =
      (fiber x).map (pullbackId.hom.app X) := by
  -- The geometric fibre is base change followed by `(equivOfIsSepClosed Ω).functor`
  -- (`fiber_def`), so this is the image of `pullbackComp_id_inv_app_comp_eqToHom` under it.
  have := congrArg (equivOfIsSepClosed Ω).functor.map (pullbackComp_id_inv_app_comp_eqToHom x X)
  rw [Functor.map_comp, eqToHom_map] at this
  exact this

/-- Changing the geometric point along a composite `f ≫ g` is changing it along `f` and then
along `g`, up to the equality `x ≫ f ≫ g = (x ≫ f) ≫ g`. -/
@[reassoc]
theorem pullbackCompFiberIso_comp_hom_app (f : T ⟶ S) (g : S ⟶ U) (x : Spec (.of Ω) ⟶ T)
    (X : FiniteEtaleScheme U) :
    (pullbackCompFiberIso (f ≫ g) x).hom.app X ≫
        eqToHom (congrArg (fun x ↦ (fiber x).obj X) (Category.assoc x f g).symm) =
      (fiber x).map ((pullbackComp f g).hom.app X) ≫
        (pullbackCompFiberIso f x).hom.app ((pullback g).obj X) ≫
          (pullbackCompFiberIso g (x ≫ f)).hom.app X := by
  -- As above, this is the image of `pullbackComp_comp_inv_app_comp_eqToHom` under
  -- `(equivOfIsSepClosed Ω).functor`.
  have := congrArg (equivOfIsSepClosed Ω).functor.map
    (pullbackComp_comp_inv_app_comp_eqToHom x f g X)
  rw [Functor.map_comp, eqToHom_map, Functor.map_comp, Functor.map_comp] at this
  exact this

/-- A point of the geometric fibre at `x` of the base change `X ×_S T` is a lift of `x` to
`X ×_S T`. Its image under `pullbackCompFiberIso`, a point of the geometric fibre of `X` at
`x ≫ f`, is the lift of `x ≫ f` obtained by composing with the projection `X ×_S T ⟶ X`. -/
theorem fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left (f : T ⟶ S)
    (x : Spec (.of Ω) ⟶ T) (X : FiniteEtaleScheme S) (z : (fiber x).obj ((pullback f).obj X)) :
    ((fiberCompInclIso (x ≫ f)).hom.app X ((pullbackCompFiberIso f x).hom.app X z)).left =
      ((fiberCompInclIso x).hom.app ((pullback f).obj X) z).left ≫
        Limits.pullback.fst _ _ := by
  have h := NatTrans.naturality_apply (equivOfIsSepClosedFunctorCompInclIso Ω).hom
    ((pullbackComp x f).inv.app X) z
  have key
      (s : Over.mk (𝟙 (Spec (.of Ω))) ⟶ (Over.pullback x).obj ((Over.pullback f).obj X.obj)) :
      (s ≫ (Over.pullbackComp x f).inv.app X.obj).left ≫ Limits.pullback.fst X.obj.hom (x ≫ f) =
        (s.left ≫ Limits.pullback.fst _ x) ≫ Limits.pullback.fst X.obj.hom f := by
    simp [Over.pullbackComp]
  rw [fiberCompInclIso_hom_app_left, fiberCompInclIso_hom_app_left, pullbackCompFiberIso_hom_app]
  -- `erw`: the naturality square is stated for the composite `equivOfIsSepClosed Ω ⋙ incl`.
  erw [h]
  -- The coyoneda functor acts on a section by postcomposition, and the components of
  -- `pullbackComp` are those of `Over.pullbackComp` (`pullbackComp_inv_app_hom`).
  exact key _

/-- For a morphism `i` from a finite étale `T`-scheme `Z` to the base change `Y ×_S T`, the lift of
`x ≫ f` to `Y` given by the image of a point `z` of the fibre of `Z` at `x` is the lift of `x` to
`Z` given by `z`, followed by `i` and the projection `Y ×_S T ⟶ Y`. -/
theorem fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_map_left {f : T ⟶ S}
    {x : Spec (.of Ω) ⟶ T} {Y : FiniteEtaleScheme S} {Z : FiniteEtaleScheme T}
    (i : Z ⟶ (pullback f).obj Y) (z : (fiber x).obj Z) :
    ((fiberCompInclIso (x ≫ f)).hom.app Y
      ((pullbackCompFiberIso f x).hom.app Y ((fiber x).map i z))).left =
        ((fiberCompInclIso x).hom.app Z z).left ≫ i.hom.left ≫
          Limits.pullback.fst Y.obj.hom f := by
  rw [fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left, fiberCompInclIso_hom_app_map]
  exact Category.assoc _ _ _

end TauCeti.FiniteEtaleScheme
