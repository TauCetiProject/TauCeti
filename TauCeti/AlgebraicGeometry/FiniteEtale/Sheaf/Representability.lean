/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Descent
public import TauCeti.AlgebraicGeometry.FiniteEtale.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant
public import Mathlib.AlgebraicGeometry.RelativeGluing
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-!
# Finite locally constant étale sheaves are representable

A sheaf of sets on the small étale site of a scheme `S` which is locally constant with finite
values is the sheaf of sections of a finite étale `S`-scheme
(`CategoryTheory.Sheaf.IsLocallyConstantIn.exists_toSheaf_iso`). This is the direction of
SGA 4 IX, Proposition 2.2 (Stacks, Tag 03RV) which constructs a finite étale cover from a finite
locally constant sheaf. Since `TauCeti.FiniteEtaleScheme.toSheaf` is
fully faithful, the representing finite étale scheme is unique up to unique isomorphism. This is
the step which turns finite locally constant sheaves into finite étale covers, and hence into
finite continuous sets under the étale fundamental group.

The proof has two steps.

* **Local representability.** Around every point of `S` there is an affine open `A` of an étale
  `S`-scheme over which `F` is constant with a finite value `M`, and `A` maps into an affine open of
  `S`. Its image `W` is then an open of `S` admitting the quasi-compact surjective étale morphism
  `A ⟶ W`, along which the restriction of `F` to `W` becomes the sheaf of sections of the trivial
  cover with fibre `M`. By effective descent along such morphisms
  (`AlgebraicGeometry.Scheme.Hom.exists_toSheaf_iso_of_smallEtalePullback_iso`), the restriction
  of `F` to `W` is the sheaf of sections of a finite étale `W`-scheme.
* **Zariski gluing.** Representability by a finite étale scheme is local on `S`
  (`TauCeti.FiniteEtaleScheme.exists_toSheaf_iso_of_iSup_eq_top`). The opens of `S` over which `F`
  is represented are stable under shrinking, so they form a locally directed open cover of `S`.
  For `V ≤ W` among them, the Yoneda lemma gives a morphism from the scheme representing `F` over
  `V` to the one over `W`, identifying the former with the part of the latter over `V`. These
  schemes therefore form a relative gluing datum
  (`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`), and their universal sections glue, by the
  sheaf property, to a section of `F` over the glued finite étale `S`-scheme, which represents
  `F`. This is the argument of
  `AlgebraicGeometry.Scheme.OpenCover.exists_hom_mem_nonempty_representableBy`, which applies to
  presheaves on all schemes over `S`; here `F` is only defined on étale `S`-schemes and the
  representing schemes are finite étale.

No hypothesis on `S` is needed: the cover need not be quasi-compact, which is why the local
descents are glued rather than performed along a single étale cover of `S`.

## Main results

* `CategoryTheory.Sheaf.IsLocallyConstantIn.exists_toSheaf_iso`: a finite locally constant étale
  sheaf of sets is the sheaf of sections of a finite étale scheme.
* `TauCeti.FiniteEtaleScheme.exists_toSheaf_iso_of_iSup_eq_top`: representability of an étale
  sheaf of sets by a finite étale scheme may be checked on an open cover.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, Proposition 2.2.
* The Stacks Project, [Tag 03RV](https://stacks.math.columbia.edu/tag/03RV),
  [Tag 01LH](https://stacks.math.columbia.edu/tag/01LH) (relative gluing) and
  [Tag 0245](https://stacks.math.columbia.edu/tag/0245) (descent of finite étale schemes).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

section Gluing

open Scheme

variable {S : Scheme.{u}} (F : Sheaf (smallEtaleTopology S) (Type u))

/-- `F` is represented over the open `V` of `S` by a finite étale `V`-scheme. -/
private def IsRepresentedOver (V : S.Opens) : Prop :=
  ∃ X : FiniteEtaleScheme V,
    Nonempty ((toSheaf V).obj X ≅ (V.ι.smallEtalePullback (Type u)).obj F)

variable {F}

/-- Representability of `F` over an open passes to smaller opens, by base change of the
representing scheme. -/
private theorem IsRepresentedOver.mono {V W : S.Opens} (hW : IsRepresentedOver F W)
    (h : V ≤ W) : IsRepresentedOver F V := by
  obtain ⟨X, ⟨e⟩⟩ := hW
  exact ⟨(pullback (S.homOfLE h)).obj X,
    ⟨((S.homOfLE h).toSheafCompSmallEtalePullbackIso.app X).symm ≪≫
      ((S.homOfLE h).smallEtalePullback (Type u)).mapIso e ≪≫
      ((S.homOfLE h).smallEtalePullbackComp W.ι (Type u)).symm.app F ≪≫
      (Hom.smallEtalePullbackCongr (S.homOfLE_ι h) (Type u)).app F⟩⟩

variable (F) in
/-- The opens of `S` over which `F` is represented by a finite étale scheme. -/
private abbrev ReprOpens := {V : S.Opens // IsRepresentedOver F V}

/-- The étale `S`-scheme given by the open `V`. -/
private noncomputable abbrev etaleOpen (V : S.Opens) : S.Etale := Scheme.Etale.mk V.ι

/-- An open of `S` is subterminal in the small étale site. -/
private theorem etaleOpen_hom_ext {V : S.Opens} {T : S.Etale} (f g : T ⟶ etaleOpen V) : f = g :=
  MorphismProperty.Over.Hom.ext ((cancel_mono V.ι).mp
    ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm))

/-- An étale `S`-scheme whose image lies in the open `U` maps to `U`. -/
private noncomputable def etaleOpenLift {U : S.Opens} {T : S.Etale}
    (hT : Set.range (T.hom : T.left ⟶ S) ⊆ (U : Set S)) : T ⟶ etaleOpen U :=
  have hT' : Set.range (T.hom : T.left ⟶ S) ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  -- The lift is elaborated before being compared with the étale-site object `etaleOpen U`, whose
  -- underlying scheme is `U` only up to unfolding, so that its open-immersion instance is found.
  let l : T.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (T.hom : T.left ⟶ S) hT'
  MorphismProperty.Over.homMk l (IsOpenImmersion.lift_fac U.ι (T.hom : T.left ⟶ S) hT')

/-- The inclusion of opens `V ≤ W` as a morphism of the small étale site. -/
private noncomputable abbrev etaleOpenHom {V W : S.Opens} (h : V ≤ W) :
    etaleOpen V ⟶ etaleOpen W :=
  MorphismProperty.Over.homMk (S.homOfLE h) (S.homOfLE_ι h)

/-- The finite étale scheme representing `F` over `V`, as an object of the slice of the small
étale site over `V`. -/
private noncomputable def repOver (V : ReprOpens F) : CategoryTheory.Over (etaleOpen V.val) :=
  (etaleOpen V.val).iteratedSliceEquiv.inverse.obj ((toEtale V.val).obj V.property.choose)

/-- The representation of `F` over `V` by `repOver V`. -/
private noncomputable def repRepresentableBy (V : ReprOpens F) :
    (F.over (etaleOpen V.val)).obj.RepresentableBy (repOver V) :=
  V.val.ι.representableByOver V.property.choose F V.property.choose_spec.some

/-- The étale `S`-scheme representing `F` over `V`. -/
private noncomputable abbrev repObj (V : ReprOpens F) : S.Etale := (repOver V).left

/-- The universal section of `F` over the scheme representing `F` over `V`. -/
private noncomputable def univ (V : ReprOpens F) : F.obj.obj (op (repObj V)) :=
  (repRepresentableBy V).homEquiv (𝟙 (repOver V))

/-- The representation of `F` over `V` pulls back the universal section. -/
private theorem repRepresentableBy_homEquiv (V : ReprOpens F)
    {Z : CategoryTheory.Over (etaleOpen V.val)} (a : Z ⟶ repOver V) :
    (repRepresentableBy V).homEquiv a = F.obj.map a.left.op (univ V) :=
  (repRepresentableBy V).homEquiv_eq a

/-- A section of `F` over an étale `S`-scheme lying over `V` is pulled back from the universal
section. -/
private theorem exists_map_univ {V : ReprOpens F} {T : S.Etale} (t : T ⟶ etaleOpen V.val)
    (ζ : F.obj.obj (op T)) :
    ∃ a : T ⟶ repObj V, F.obj.map a.op (univ V) = ζ :=
  ⟨((repRepresentableBy V).homEquiv (X := CategoryTheory.Over.mk t)).symm ζ |>.left,
    (repRepresentableBy_homEquiv V _).symm.trans
      (((repRepresentableBy V).homEquiv (X := CategoryTheory.Over.mk t)).apply_symm_apply ζ)⟩

/-- A section of `F` over an étale `S`-scheme whose image lies in `V` is pulled back from the
universal section over `V`. -/
private theorem exists_map_univ_of_range_subset {V : ReprOpens F} {T : S.Etale}
    (hT : Set.range (T.hom : T.left ⟶ S) ⊆ (V.val : Set S)) (ζ : F.obj.obj (op T)) :
    ∃ a : T ⟶ repObj V, F.obj.map a.op (univ V) = ζ :=
  exists_map_univ (etaleOpenLift hT) ζ

/-- Morphisms to the scheme representing `F` over `V` are determined by the pullback of the
universal section. -/
private theorem map_univ_injective {V : ReprOpens F} {T : S.Etale} {a b : T ⟶ repObj V}
    (h : F.obj.map a.op (univ V) = F.obj.map b.op (univ V)) : a = b := by
  let a' : CategoryTheory.Over.mk (a ≫ (repOver V).hom) ⟶ repOver V :=
    CategoryTheory.Over.homMk a
  let b' : CategoryTheory.Over.mk (a ≫ (repOver V).hom) ⟶ repOver V :=
    CategoryTheory.Over.homMk b (etaleOpen_hom_ext _ _)
  have : a' = b' := (repRepresentableBy V).homEquiv.injective (by
    rw [repRepresentableBy_homEquiv, repRepresentableBy_homEquiv]
    exact h)
  exact congrArg CommaMorphism.left this

/-- For `V ≤ W`, the scheme representing `F` over `V` maps to the one over `W` by the morphism
pulling back the universal section over `W` to the one over `V`. -/
private theorem exists_transition {V W : ReprOpens F} (h : V.val ≤ W.val) :
    ∃ a : repObj V ⟶ repObj W, F.obj.map a.op (univ W) = univ V :=
  exists_map_univ ((repOver V).hom ≫ etaleOpenHom h) (univ V)

/-- The transition morphism between the schemes representing `F` over `V ≤ W`. -/
private noncomputable def transition {V W : ReprOpens F} (h : V.val ≤ W.val) :
    repObj V ⟶ repObj W :=
  (exists_transition h).choose

/-- The transition morphism pulls back the universal section over `W` to the one over `V`. -/
private theorem map_transition_univ {V W : ReprOpens F} (h : V.val ≤ W.val) :
    F.obj.map (transition h).op (univ W) = univ V :=
  (exists_transition h).choose_spec

/-- The transition morphism of `V ≤ V` is the identity. -/
private theorem transition_refl (V : ReprOpens F) : transition (le_refl V.val) = 𝟙 _ :=
  map_univ_injective (by rw [map_transition_univ, op_id, F.obj.map_id_apply])

/-- Transition morphisms compose. -/
private theorem transition_trans {V W X : ReprOpens F} (h : V.val ≤ W.val)
    (h' : W.val ≤ X.val) :
    transition (h.trans h') = transition h ≫ transition h' :=
  map_univ_injective (by
    rw [map_transition_univ, op_comp, F.obj.map_comp_apply, map_transition_univ,
      map_transition_univ])

/-- The transition morphism lies over the inclusion of opens. -/
private theorem transition_left_comp {V W : ReprOpens F} (h : V.val ≤ W.val) :
    (transition h).left ≫ (repOver W).hom.left = (repOver V).hom.left ≫ S.homOfLE h :=
  congrArg (fun f ↦ f.left) (etaleOpen_hom_ext (transition h ≫ (repOver W).hom)
    ((repOver V).hom ≫ etaleOpenHom h))

/-- For `V ≤ W`, the scheme representing `F` over `V` is the part over `V` of the one over `W`. -/
private theorem isPullback_transition {V W : ReprOpens F} (h : V.val ≤ W.val) :
    IsPullback (transition h).left (repOver V).hom.left (repOver W).hom.left (S.homOfLE h) := by
  -- The part `P` of the scheme over `W` lying over `V` is étale over `S` and lies over `V`, so it
  -- maps to the scheme over `V`; this map is inverse to the comparison map to `P`.
  let g : (repObj W).left ⟶ W.val.toScheme := (repOver W).hom.left
  have hg : g ≫ W.val.ι = (repObj W).hom := MorphismProperty.Over.w (repOver W).hom
  let P : S.Etale := Scheme.Etale.mk (pullback.fst g (S.homOfLE h) ≫ (repObj W).hom)
  let fst : P ⟶ repObj W := MorphismProperty.Over.homMk (pullback.fst _ _)
  let snd : P ⟶ etaleOpen V.val := MorphismProperty.Over.homMk (pullback.snd g (S.homOfLE h))
    ((congrArg (pullback.snd g (S.homOfLE h) ≫ ·) (S.homOfLE_ι h).symm).trans
      ((pullback.condition_assoc _).symm.trans (congrArg (pullback.fst g (S.homOfLE h) ≫ ·) hg)))
  obtain ⟨m, hm⟩ := exists_map_univ snd (F.obj.map fst.op (univ W))
  let k : (repObj V).left ⟶ Limits.pullback g (S.homOfLE h) :=
    pullback.lift (transition h).left (repOver V).hom.left (transition_left_comp h)
  let kE : repObj V ⟶ P := MorphismProperty.Over.homMk k
    ((pullback.lift_fst_assoc (transition h).left (repOver V).hom.left _ (repObj W).hom).trans
      (MorphismProperty.Over.w (transition h)))
  have hkfst : kE ≫ fst = transition h :=
    MorphismProperty.Over.Hom.ext (pullback.lift_fst (transition h).left (repOver V).hom.left _)
  have hkm : kE ≫ m = 𝟙 _ := map_univ_injective (by
    rw [op_comp, F.obj.map_comp_apply, hm, ← F.obj.map_comp_apply, ← op_comp, hkfst,
      map_transition_univ, op_id, F.obj.map_id_apply])
  have hmt : m ≫ transition h = fst := map_univ_injective (by
    rw [op_comp, F.obj.map_comp_apply, map_transition_univ, hm])
  have hk₁ : k ≫ pullback.fst g (S.homOfLE h) = (transition h).left := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd g (S.homOfLE h) = (repOver V).hom.left := pullback.lift_snd _ _ _
  have hmk : m.left ≫ k = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hk₁]
      exact (congrArg (fun f ↦ f.left) hmt).trans (Category.id_comp _).symm
    · rw [Category.assoc, hk₂]
      exact (congrArg (fun f ↦ f.left) (etaleOpen_hom_ext (m ≫ (repOver V).hom) snd)).trans
        (Category.id_comp _).symm
  exact IsPullback.of_iso_pullback ⟨transition_left_comp h⟩
    ⟨k, m.left, congrArg (fun f ↦ f.left) hkm, hmk⟩ hk₁ hk₂

/-- The scheme representing `F` over `V` lies over `V`. -/
private theorem range_hom_subset {V : ReprOpens F} {T : S.Etale} (a : T ⟶ repObj V) :
    Set.range (T.hom : T.left ⟶ S) ⊆ (V.val : Set S) := by
  rintro _ ⟨z, rfl⟩
  rw [← MorphismProperty.Over.w a, ← MorphismProperty.Over.w (repOver V).hom]
  exact (Scheme.Opens.range_ι V.val).le ⟨(a.left ≫ (repOver V).hom.left) z, rfl⟩

section Cover

variable (hF : ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ ∃ X : FiniteEtaleScheme V,
  Nonempty ((toSheaf V).obj X ≅ (V.ι.smallEtalePullback (Type u)).obj F))

/-- The open cover of `S` by the opens over which `F` is represented. -/
private noncomputable def reprCover : S.OpenCover where
  I₀ := ReprOpens F
  X V := V.val
  f V := V.val.ι
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun s ↦ ?_, inferInstance⟩
    obtain ⟨V, hs, hV⟩ := hF s
    exact ⟨⟨V, hV⟩, by simpa using hs⟩

private instance : Preorder (reprCover hF).I₀ := inferInstanceAs (Preorder (ReprOpens F))

/-- The opens over which `F` is represented are stable under shrinking, so they form a basis of
the topology of `S`, and the cover by them is locally directed by inclusion. -/
private noncomputable instance : (reprCover hF).LocallyDirected :=
  .ofIsBasisOpensRange (fun {V W} ↦ by
      simp only [reprCover, Scheme.Opens.opensRange_ι]
      exact Iff.rfl) <| by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hxV, hV⟩ := hF x
    refine ⟨_, ⟨⟨U ⊓ V, IsRepresentedOver.mono hV inf_le_right⟩, rfl⟩, ?_, ?_⟩
    all_goals simp only [reprCover, Scheme.Opens.opensRange_ι]
    exacts [⟨hx, hxV⟩, inf_le_left]

/-- The transition morphisms of `reprCover` are the inclusions of opens. -/
private theorem reprCover_trans {V W : (reprCover hF).I₀} (f : V ⟶ W) :
    (reprCover hF).trans f = S.homOfLE (leOfHom f) :=
  (cancel_mono W.val.ι).mp (((reprCover hF).trans_map f).trans (S.homOfLE_ι _).symm)

/-- The schemes representing `F` over the opens of `reprCover`, with the transition morphisms. -/
private noncomputable def gluingFunctor : (reprCover hF).I₀ ⥤ Scheme.{u} where
  obj V := (repObj V).left
  map f := (transition (leOfHom f)).left
  map_id V := congrArg (fun f ↦ f.left) (transition_refl V)
  map_comp f g := congrArg (fun f ↦ f.left) (transition_trans (leOfHom f) (leOfHom g))

/-- The structure morphisms of the schemes representing `F` over the opens of `reprCover`. -/
private noncomputable def gluingNatTrans :
    gluingFunctor hF ⟶ (reprCover hF).functorOfLocallyDirected where
  app V := (repOver V).hom.left
  naturality V W f := by
    rw [Scheme.Cover.functorOfLocallyDirected_map, reprCover_trans]
    exact transition_left_comp (leOfHom f)

/-- The relative gluing datum of the schemes representing `F` over the opens of `reprCover`. -/
private noncomputable def gluingData : (reprCover hF).RelativeGluingData where
  functor := gluingFunctor hF
  natTrans := gluingNatTrans hF
  equifibered V W f := by
    rw [Scheme.Cover.functorOfLocallyDirected_map, reprCover_trans]
    exact isPullback_transition (leOfHom f)

/-- The glued scheme has every property local on the target which the schemes representing `F`
have over the opens of `reprCover`. -/
private theorem toBase_mem (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hP : ∀ V : ReprOpens F, P (repOver V).hom.left) : P (gluingData hF).toBase := by
  refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover (reprCover hF) fun V ↦ ?_
  have h := ((gluingData hF).isPullback_natTrans_ι_toBase V).flip
  have h' : h.isoPullback.hom ≫ pullback.snd (gluingData hF).toBase ((reprCover hF).f V) =
      (repOver V).hom.left := h.isoPullback_hom_snd
  exact (P.cancel_left_of_respectsIso h.isoPullback.hom _).mp (h' ▸ hP V)

/-- The finite étale `S`-scheme glued from the schemes representing `F` over the opens of
`reprCover`. -/
private noncomputable def glued : FiniteEtaleScheme S :=
  ⟨CategoryTheory.Over.mk (gluingData hF).toBase, (finiteEtaleSchemeProperty_iff _).mpr
    ⟨toBase_mem hF @IsFinite fun V ↦
        ((finiteEtaleSchemeProperty_iff _).mp V.property.choose.property).left,
      toBase_mem hF @Etale fun V ↦
        ((finiteEtaleSchemeProperty_iff _).mp V.property.choose.property).right⟩⟩

/-- The inclusion of the scheme representing `F` over `V` into the glued scheme. -/
private noncomputable def ιGlued (V : ReprOpens F) :
    repObj V ⟶ (toEtale S).obj (glued hF) :=
  MorphismProperty.Over.homMk (colimit.ι (gluingData hF).functor V)
    (((gluingData hF).ι_toBase V).trans (MorphismProperty.Over.w (repOver V).hom))

/-- The inclusions into the glued scheme are compatible with the transition morphisms. -/
private theorem transition_ιGlued {V W : ReprOpens F} (h : V.val ≤ W.val) :
    transition h ≫ ιGlued hF W = ιGlued hF V :=
  MorphismProperty.Over.Hom.ext (colimit.w (gluingData hF).functor (homOfLE h))

/-- The inclusions into the glued scheme are monomorphisms. -/
private theorem cancel_ιGlued {V : ReprOpens F} {T : S.Etale} {a b : T ⟶ repObj V}
    (h : a ≫ ιGlued hF V = b ≫ ιGlued hF V) : a = b := by
  have : IsOpenImmersion (ιGlued hF V).left := (gluingData hF).cover.map_prop V
  exact MorphismProperty.Over.Hom.ext ((cancel_mono (ιGlued hF V).left).mp
    (congrArg (fun f ↦ f.left) h))

/-- A morphism to the glued scheme from an étale `S`-scheme lying over `V` factors through the
scheme representing `F` over `V`. -/
private theorem exists_comp_ιGlued {V : ReprOpens F} {T : S.Etale} (t : T ⟶ etaleOpen V.val)
    (g : T ⟶ (toEtale S).obj (glued hF)) : ∃ b : T ⟶ repObj V, b ≫ ιGlued hF V = g := by
  have H := (gluingData hF).isPullback_natTrans_ι_toBase V
  have w : t.left ≫ V.val.ι = g.left ≫ (gluingData hF).toBase :=
    (MorphismProperty.Over.w t).trans (MorphismProperty.Over.w g).symm
  refine ⟨MorphismProperty.Over.homMk (H.lift t.left g.left w) ?_,
    MorphismProperty.Over.Hom.ext (H.lift_snd _ _ _)⟩
  rw [← MorphismProperty.Over.w (repOver V).hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (etaleOpen V.val).hom)
    (H.lift_fst _ _ _)).trans (MorphismProperty.Over.w t))

/-- Two morphisms to the schemes representing `F` over `V` and `W` which agree in the glued
scheme pull back the universal sections to the same section. -/
private theorem map_univ_eq_of_comp_ιGlued_eq {Z : S.Etale} {V W : ReprOpens F}
    {z₁ : Z ⟶ repObj V} {z₂ : Z ⟶ repObj W} (h : z₁ ≫ ιGlued hF V = z₂ ≫ ιGlued hF W) :
    F.obj.map z₁.op (univ V) = F.obj.map z₂.op (univ W) := by
  -- `Z` lies over `V ⊓ W`, over which both morphisms factor through the same morphism.
  let K : ReprOpens F := ⟨V.val ⊓ W.val, IsRepresentedOver.mono V.property inf_le_left⟩
  have hZ : Set.range (Z.hom : Z.left ⟶ S) ⊆ (K.val : Set S) :=
    Set.subset_inter (range_hom_subset z₁) (range_hom_subset z₂)
  have hKV : K.val ≤ V.val := inf_le_left
  have hKW : K.val ≤ W.val := inf_le_right
  obtain ⟨w₁, hw₁⟩ := exists_map_univ_of_range_subset hZ (F.obj.map z₁.op (univ V))
  obtain ⟨w₂, hw₂⟩ := exists_map_univ_of_range_subset hZ (F.obj.map z₂.op (univ W))
  have e₁ : w₁ ≫ transition hKV = z₁ := map_univ_injective (by
    rw [op_comp, F.obj.map_comp_apply, map_transition_univ, hw₁])
  have e₂ : w₂ ≫ transition hKW = z₂ := map_univ_injective (by
    rw [op_comp, F.obj.map_comp_apply, map_transition_univ, hw₂])
  have : w₁ = w₂ := cancel_ιGlued hF (by
    calc w₁ ≫ ιGlued hF K = (w₁ ≫ transition hKV) ≫ ιGlued hF V := by
          rw [Category.assoc, transition_ιGlued]
      _ = (w₂ ≫ transition hKW) ≫ ιGlued hF W := by rw [e₁, e₂, h]
      _ = w₂ ≫ ιGlued hF K := by rw [Category.assoc, transition_ιGlued])
  rw [← hw₁, ← hw₂, this]

/-- The universal sections over the schemes representing `F` over the opens of `reprCover` glue
to a section over the glued scheme. -/
private theorem exists_univGlued :
    ∃ ξ : F.obj.obj (op ((toEtale S).obj (glued hF))),
      ∀ V, F.obj.map (ιGlued hF V).op ξ = univ V := by
  have hmem : Sieve.ofArrows _ (ιGlued hF) ∈ smallEtaleTopology S _ :=
    (ofArrows_mem_smallEtaleTopology_iff _).mpr (gluingData hF).cover.iUnion_range
  have hS := (Presieve.isSheafFor_iff_generate _).mpr
    (((isSheaf_iff_isSheaf_of_type _ _).mp F.property) _ hmem)
  obtain ⟨ξ, hξ, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hS univ
    fun V W Z z₁ z₂ h ↦ map_univ_eq_of_comp_ιGlued_eq hF h
  exact ⟨ξ, hξ⟩

/-- The part of an étale `S`-scheme `T` lying over the open `V`. -/
private noncomputable abbrev piece (T : S.Etale) (V : ReprOpens F) : S.Etale :=
  Scheme.Etale.mk (pullback.fst (T.hom : T.left ⟶ S) V.val.ι ≫ T.hom)

/-- The inclusion of the part of `T` lying over `V`. -/
private noncomputable def pieceHom (T : S.Etale) (V : ReprOpens F) : piece T V ⟶ T :=
  MorphismProperty.Over.homMk (pullback.fst (T.hom : T.left ⟶ S) V.val.ι)

/-- The part of `T` lying over `V` lies over `V`. -/
private noncomputable def pieceOver (T : S.Etale) (V : ReprOpens F) :
    piece T V ⟶ etaleOpen V.val :=
  MorphismProperty.Over.homMk (pullback.snd (T.hom : T.left ⟶ S) V.val.ι)
    pullback.condition.symm

include hF in
/-- Sections of `F` over `T` are determined by their restrictions to the parts of `T` lying over
the opens of `reprCover`. -/
private theorem eq_of_forall_map_pieceHom {T : S.Etale} {ζ ζ' : F.obj.obj (op T)}
    (h : ∀ V : ReprOpens F, F.obj.map (pieceHom T V).op ζ = F.obj.map (pieceHom T V).op ζ') :
    ζ = ζ' := by
  have hmem : Sieve.ofArrows _ (pieceHom (F := F) T) ∈ smallEtaleTopology S T :=
    (ofArrows_mem_smallEtaleTopology_iff _).mpr
      (Scheme.Cover.iUnion_range ((reprCover hF).pullback₁ T.hom))
  have hS := (Presieve.isSheafFor_iff_generate _).mpr
    (((isSheaf_iff_isSheaf_of_type _ _).mp F.property) _ hmem)
  exact hS.isSeparatedFor.ext (by rintro _ _ ⟨V⟩; exact h V)

/-- Morphisms to the glued scheme are determined by the pullback of the glued section. -/
private theorem map_univGlued_injective {T : S.Etale} {g g' : T ⟶ (toEtale S).obj (glued hF)}
    (h : F.obj.map g.op (exists_univGlued hF).choose =
      F.obj.map g'.op (exists_univGlued hF).choose) : g = g' := by
  have key (V : ReprOpens F) : pieceHom T V ≫ g = pieceHom T V ≫ g' := by
    obtain ⟨b, hb⟩ := exists_comp_ιGlued hF (pieceOver T V) (pieceHom T V ≫ g)
    obtain ⟨b', hb'⟩ := exists_comp_ιGlued hF (pieceOver T V) (pieceHom T V ≫ g')
    have : b = b' := map_univ_injective (by
      rw [← (exists_univGlued hF).choose_spec V, ← F.obj.map_comp_apply,
        ← F.obj.map_comp_apply, ← op_comp, ← op_comp, hb, hb', op_comp, op_comp,
        F.obj.map_comp_apply, F.obj.map_comp_apply, h])
    rw [← hb, ← hb', this]
  exact MorphismProperty.Over.Hom.ext (Scheme.Cover.hom_ext ((reprCover hF).pullback₁ T.hom)
    _ _ fun V ↦ congrArg (fun f ↦ f.left) (key V))

/-- Restricting the morphisms given by the restrictions of a section `ζ` from the part of `T` over
`W` to the part over `V ≤ W` gives the morphism over `V`, followed by the transition morphism. -/
private theorem comp_eq_comp_transition {T : S.Etale} {ζ : F.obj.obj (op T)}
    {V W : ReprOpens F} (h : V.val ≤ W.val) {a : piece T V ⟶ repObj V} {b : piece T W ⟶ repObj W}
    (ha : F.obj.map a.op (univ V) = F.obj.map (pieceHom T V).op ζ)
    (hb : F.obj.map b.op (univ W) = F.obj.map (pieceHom T W).op ζ) {τ : piece T V ⟶ piece T W}
    (hτ : τ ≫ pieceHom T W = pieceHom T V) : τ ≫ b = a ≫ transition h :=
  map_univ_injective (by
    rw [op_comp, F.obj.map_comp_apply, hb, op_comp, F.obj.map_comp_apply, map_transition_univ,
      ha, ← F.obj.map_comp_apply, ← op_comp, hτ])

/-- Every section of `F` over `T` is the pullback of the glued section along a morphism to the
glued scheme: glue the morphisms to the schemes representing `F` over the opens of `reprCover`
given by the restrictions of the section. -/
private theorem exists_map_univGlued {T : S.Etale} (ζ : F.obj.obj (op T)) :
    ∃ g : T ⟶ (toEtale S).obj (glued hF),
      F.obj.map g.op (exists_univGlued hF).choose = ζ := by
  choose a ha using fun V : ReprOpens F ↦
    exists_map_univ (pieceOver T V) (F.obj.map (pieceHom T V).op ζ)
  let 𝒱 := (reprCover hF).pullback₁ T.hom
  have compat {V W : 𝒱.I₀} (f : V ⟶ W) :
      Scheme.Cover.trans 𝒱 f ≫ (a W ≫ ιGlued hF W).left = (a V ≫ ιGlued hF V).left := by
    have h𝒱 : Scheme.Cover.trans 𝒱 f ≫ pullback.fst (T.hom : T.left ⟶ S) W.val.ι =
        pullback.fst (T.hom : T.left ⟶ S) V.val.ι := Scheme.Cover.trans_map 𝒱 f
    let τ : piece T V ⟶ piece T W := MorphismProperty.Over.homMk (Scheme.Cover.trans 𝒱 f)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) h𝒱))
    have hτ : τ ≫ pieceHom T W = pieceHom T V := MorphismProperty.Over.Hom.ext h𝒱
    have : τ ≫ a W = a V ≫ transition (leOfHom f) :=
      comp_eq_comp_transition (leOfHom f) (ha V) (ha W) hτ
    exact congrArg (fun f ↦ f.left) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ιGlued hF W) this).trans ((Category.assoc _ _ _).trans
        (congrArg (a V ≫ ·) (transition_ιGlued hF (leOfHom f))))))
  let g₀ : T.left ⟶ (gluingData hF).glued :=
    Scheme.OpenCover.glueMorphismsOfLocallyDirected 𝒱 (fun V ↦ (a V ≫ ιGlued hF V).left) compat
  have hg₀ (V : ReprOpens F) : pullback.fst (T.hom : T.left ⟶ S) V.val.ι ≫ g₀ =
      (a V ≫ ιGlued hF V).left :=
    Scheme.OpenCover.map_glueMorphismsOfLocallyDirected 𝒱 _ compat V
  have hw (V : ReprOpens F) : (a V ≫ ιGlued hF V).left ≫ ((toEtale S).obj (glued hF)).hom =
      (piece T V).hom :=
    MorphismProperty.Over.w (a V ≫ ιGlued hF V : piece T V ⟶ (toEtale S).obj (glued hF))
  let g : T ⟶ (toEtale S).obj (glued hF) := MorphismProperty.Over.homMk g₀
    (Scheme.Cover.hom_ext 𝒱 _ _ fun V ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((toEtale S).obj (glued hF)).hom) (hg₀ V)).trans (hw V)))
  have hg (V : ReprOpens F) :
      (pieceHom T V ≫ g : piece T V ⟶ (toEtale S).obj (glued hF)) = a V ≫ ιGlued hF V :=
    MorphismProperty.Over.Hom.ext (hg₀ V)
  refine ⟨g, eq_of_forall_map_pieceHom hF fun V ↦ ?_⟩
  rw [← F.obj.map_comp_apply, ← op_comp, hg V, op_comp,
    F.obj.map_comp_apply, (exists_univGlued hF).choose_spec, ha V]

/-- The glued scheme represents `F`. -/
private noncomputable def representableByGlued :
    F.obj.RepresentableBy ((toEtale S).obj (glued hF)) where
  homEquiv := Equiv.ofBijective (fun g ↦ F.obj.map g.op (exists_univGlued hF).choose)
    ⟨fun _ _ h ↦ map_univGlued_injective hF h, fun ζ ↦ exists_map_univGlued hF ζ⟩
  homEquiv_comp f g := F.obj.map_comp_apply g.op f.op _

end Cover

end Gluing

/-- **Representability by a finite étale scheme is Zariski local.** Let `F` be an étale sheaf of
sets on `S` and `V i` opens covering `S`. If the restriction of `F` to each `V i` is the sheaf of
sections of a finite étale `V i`-scheme, then `F` is the sheaf of sections of a finite étale
`S`-scheme. -/
theorem exists_toSheaf_iso_of_iSup_eq_top {S : Scheme.{u}}
    {F : Sheaf (Scheme.smallEtaleTopology S) (Type u)} {ι : Type*} (V : ι → S.Opens)
    (hV : ⨆ i, V i = ⊤) (h : ∀ i, ∃ X : FiniteEtaleScheme (V i),
      Nonempty ((toSheaf (V i)).obj X ≅ ((V i).ι.smallEtalePullback (Type u)).obj F)) :
    ∃ X : FiniteEtaleScheme S, Nonempty ((toSheaf S).obj X ≅ F) := by
  have hF (s : S) : ∃ W : S.Opens, s ∈ W ∧ ∃ X : FiniteEtaleScheme W,
      Nonempty ((toSheaf W).obj X ≅ (W.ι.smallEtalePullback (Type u)).obj F) := by
    have hs : s ∈ ⨆ i, V i := by rw [hV]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hs
    exact ⟨V i, hi, h i⟩
  exact ⟨glued hF, ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
    (representableByGlued hF).toIso⟩⟩

section LocallyConstant

/-- A finite locally constant étale sheaf is, around every point, the sheaf of sections of a finite
étale scheme over an open neighbourhood. -/
private theorem exists_mem_toSheaf_iso_of_isLocallyConstantIn {S : Scheme.{u}}
    {F : Sheaf (Scheme.smallEtaleTopology S) (Type u)}
    (hF : F.IsLocallyConstantIn (Scheme.smallEtaleTopology S) (Finite : ObjectProperty (Type u)))
    (s : S) : ∃ W : S.Opens, s ∈ W ∧ ∃ X : FiniteEtaleScheme W,
      Nonempty ((toSheaf W).obj X ≅ (W.ι.smallEtalePullback (Type u)).obj F) := by
  obtain ⟨ι, U, u, _, hu, htriv⟩ := (F.isLocallyConstantIn_smallEtaleTopology_iff _).mp hF
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp (hu ▸ Set.mem_univ s)
  obtain ⟨M, hM, ⟨e⟩⟩ := htriv i
  have : Finite M := hM
  -- An affine open `A` of `U i` around `x`, mapping into an affine open `W₀` of `S`.
  obtain ⟨W₀, hW₀, hxW₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (u i x))
  obtain ⟨A, hA, hxA, hAW₀⟩ :=
    exists_isAffineOpen_mem_and_subset (U := u i ⁻¹ᵁ W₀) hxW₀
  let a : A.toScheme ⟶ S := A.ι ≫ u i
  -- The image `W` of `A` is an open of `S`; it is quasi-separated, being contained in `W₀`.
  let W : S.Opens := ⟨Set.range a, a.isOpenMap.isOpen_range⟩
  have hWW₀ : W ≤ W₀ := by
    rintro _ ⟨y, rfl⟩
    exact hAW₀ y.property
  have hW : Set.range a ⊆ Set.range W.ι := (Scheme.Opens.range_ι W).ge
  let q : A.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι a hW
  have hq : q ≫ W.ι = a := IsOpenImmersion.lift_fac _ _ _
  have : Etale (q ≫ W.ι) := hq ▸ inferInstance
  have : Etale q := Etale.of_comp q W.ι
  have : Surjective q := ⟨fun w ↦ by
    obtain ⟨y, hy⟩ := w.property
    refine ⟨y, W.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hq, hy]
    exact (Scheme.Opens.ι_apply _ w).symm⟩
  have : IsAffine A.toScheme := hA
  have : IsAffine W₀.toScheme := hW₀
  have : QuasiSeparatedSpace W.toScheme :=
    QuasiSeparatedSpace.of_isOpenEmbedding (S.homOfLE hWW₀).isOpenEmbedding
  -- Over `A`, the restriction of `F` is the constant sheaf, which `trivialCover A M` represents.
  refine ⟨W, ⟨⟨x, hxA⟩, rfl⟩, Scheme.Hom.exists_toSheaf_iso_of_smallEtalePullback_iso q
    (trivialCover A M) _ ?_⟩
  exact toSheafTrivialCoverIso A M ≪≫
    (A.ι.smallEtalePullbackConstantSheafIso (Type u) M).symm ≪≫
    (A.ι.smallEtalePullback (Type u)).mapIso e.symm ≪≫
    (A.ι.smallEtalePullbackComp (u i) (Type u)).symm.app F ≪≫
    (Scheme.Hom.smallEtalePullbackCongr hq.symm (Type u)).app F ≪≫
    (q.smallEtalePullbackComp W.ι (Type u)).app F

end LocallyConstant

end TauCeti.FiniteEtaleScheme

/-- **Finite locally constant étale sheaves are representable.** A sheaf of sets on the small étale
site of a scheme `S` which is locally constant with finite values is the sheaf of sections of a
finite étale `S`-scheme. -/
theorem CategoryTheory.Sheaf.IsLocallyConstantIn.exists_toSheaf_iso {S : Scheme.{u}}
    {F : Sheaf (Scheme.smallEtaleTopology S) (Type u)}
    (hF : F.IsLocallyConstantIn (Scheme.smallEtaleTopology S) (Finite : ObjectProperty (Type u))) :
    ∃ X : TauCeti.FiniteEtaleScheme S,
      Nonempty ((TauCeti.FiniteEtaleScheme.toSheaf S).obj X ≅ F) := by
  choose W hW h using TauCeti.FiniteEtaleScheme.exists_mem_toSheaf_iso_of_isLocallyConstantIn hF
  exact TauCeti.FiniteEtaleScheme.exists_toSheaf_iso_of_iSup_eq_top W
    (eq_top_iff.mpr fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hW s⟩) h
