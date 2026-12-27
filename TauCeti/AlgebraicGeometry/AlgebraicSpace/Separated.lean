/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.Descent.Etale
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
import TauCeti.CategoryTheory.MorphismProperty.Representable.Diagonal

/-!
# Separated morphisms of algebraic spaces

The diagonal `F ⟶ F ×_G F` of a morphism `f : F ⟶ G` of algebraic spaces is representable by
schemes. The morphism `f` is *separated* if its diagonal is a closed immersion, *quasi-separated* if
its diagonal is quasi-compact, and *locally separated* if its diagonal is an immersion (Stacks,
Definition 67.4.2 (03HL)). These are the properties `Spaces.IsSeparatedSpace`,
`Spaces.IsQuasiSeparatedSpace` and `Spaces.LocallySeparatedSpace`.

All three are stable under base change and composition, hold for monomorphisms, and hold for `f` if
they hold for `f ≫ g`. On morphisms of schemes, and on morphisms representable by schemes, they are
the notions for schemes; in particular a morphism representable by schemes is locally separated.

These properties can be read on charts of `F`, without the diagonal.

* A morphism `f : F ⟶ h_S` to a separated scheme is separated exactly when, for all morphisms
  `h_U ⟶ F` and `h_V ⟶ F` from affine schemes, `U ×_F V` is affine and `Γ(U) ⊗ Γ(V) ⟶ Γ(U ×_F V)`
  is surjective. A morphism `f : F ⟶ h_S` to a quasi-separated scheme is quasi-separated exactly
  when these `U ×_F V` are quasi-compact (Stacks, Lemmas 66.3.4 (0AHS) and 66.3.3 (0AHR)).
* For an étale atlas `h_U ⟶ F`, the morphism `f` is separated, quasi-separated or locally separated
  exactly when `U ×_F U ⟶ U ×_G U` is a closed immersion, quasi-compact or an immersion.

All three properties can also be tested after base change to an étale atlas of `G`, and the first
two after base change along any morphism `G' ⟶ G` representable by fpqc covers.

As for `Spaces.EtaleLocal`, the predicates are defined for all morphisms of presheaves on schemes,
and the results ask only for the parts of being an algebraic space that they use. The general
statements, for the diagonal being representable by morphisms with a property `P`, are in
`TauCeti.CategoryTheory.MorphismProperty.Representable.Diagonal`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace`,
  `TauCeti.AlgebraicGeometry.Spaces.IsQuasiSeparatedSpace` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallySeparatedSpace`: separated, quasi-separated and locally
  separated morphisms of algebraic spaces.
* The theorems `yoneda_map_iff` and `iff_presheaf` in the namespaces of the first two, and
  `TauCeti.AlgebraicGeometry.Spaces.LocallySeparatedSpace.of_relativelyRepresentable`: agreement
  with schemes and with morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace.iff_affine_charts` and
  `TauCeti.AlgebraicGeometry.Spaces.IsQuasiSeparatedSpace.iff_affine_charts`: the criteria on affine
  charts.
* The theorems `iff_of_etaleAtlas` and `iff_pullback_snd_of_etaleAtlas` in the three namespaces: the
  criteria on an étale atlas of the source and of the target.
* The theorems `iff_pullback_snd_of_isFpqcCover` in the namespaces of the first two: fpqc locality
  on the target.
* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace.isClosedImmersion_of_isPullback`,
  `TauCeti.AlgebraicGeometry.Spaces.IsQuasiSeparatedSpace.quasiCompact_of_isPullback` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallySeparatedSpace.isImmersion_of_isPullback`: the
  consequences for the morphisms `U ×_F V ⟶ U ×_G V`, for any charts `U` and `V`.
* The theorems `iff_diag` in the three namespaces: over a terminal object the conditions are about
  the diagonal `F ⟶ F ⨯ F`.

## References

* [Stacks Project, Definition 67.4.2](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Lemma 66.3.3](https://stacks.math.columbia.edu/tag/0AHR)
* [Stacks Project, Lemma 66.3.4](https://stacks.math.columbia.edu/tag/0AHS)
* [Stacks Project, Lemma 67.4.12](https://stacks.math.columbia.edu/tag/03KM)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-! ### Diagonals representable by morphisms with a property -/

section Diagonal

variable {P : MorphismProperty Scheme.{u}}

/-- For a morphism `f : F ⟶ h_S` to a scheme and morphisms `a : h_U ⟶ F` and `b : h_V ⟶ F` from
schemes, the canonical morphism `k : U ×_F V ⟶ U ×_S V` is a base change of the diagonal of `f`. -/
private theorem exists_isPullback_diagonal_charts (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    (f : F ⟶ yoneda.obj S) {U V : Scheme.{u}} (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F) :
    ∃ k : (hF.relativelyRepresentable a).pullback b ⟶
        pullback (yoneda.preimage (a ≫ f)) (yoneda.preimage (b ≫ f)),
      k ≫ pullback.fst _ _ = (hF.relativelyRepresentable a).fst' b ∧
      k ≫ pullback.snd _ _ = (hF.relativelyRepresentable a).snd b ∧
      ∃ (x : yoneda.obj _ ⟶ F) (l : yoneda.obj _ ⟶ pullback f f),
        l ≫ pullback.fst f f = yoneda.map (pullback.fst _ _) ≫ a ∧
        l ≫ pullback.snd f f = yoneda.map (pullback.snd _ _) ≫ b ∧
        IsPullback x (yoneda.map k) (pullback.diagonal f) l := by
  have hr := (hF.relativelyRepresentable a).isPullback' b
  have hS := (IsPullback.of_hasPullback (yoneda.preimage (a ≫ f)) (yoneda.preimage (b ≫ f))).map
    yoneda
  rw [Functor.map_preimage, Functor.map_preimage] at hS
  have hk : (hF.relativelyRepresentable a).fst' b ≫ yoneda.preimage (a ≫ f) =
      (hF.relativelyRepresentable a).snd b ≫ yoneda.preimage (b ≫ f) :=
    yoneda.map_injective (by simpa using hr.w =≫ f)
  exact ⟨pullback.lift _ _ hk, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, _, _,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    hr.diagonal_lift hS (by simp [← Functor.map_comp]) (by simp [← Functor.map_comp])⟩

/-- Let `P` be stable under base change and local on the target, let `F` have representable
diagonal, and let `f : F ⟶ h_S` be a morphism to a scheme. The diagonal of `f` is representable by
morphisms with `P` as soon as the morphisms `U ×_F V ⟶ U ×_S V` have `P`, for all morphisms
`a : h_U ⟶ F` and `b : h_V ⟶ F` from affine schemes. -/
private theorem presheaf_diagonal_of_forall_isAffine [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    {f : F ⟶ yoneda.obj S}
    (h : ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F)
      (b : yoneda.obj V ⟶ F) (k : (hF.relativelyRepresentable a).pullback b ⟶
        pullback (yoneda.preimage (a ≫ f)) (yoneda.preimage (b ≫ f))),
      k ≫ pullback.fst _ _ = (hF.relativelyRepresentable a).fst' b →
      k ≫ pullback.snd _ _ = (hF.relativelyRepresentable a).snd b → P k) :
    P.presheaf.diagonal f := by
  -- The base change of the diagonal of `f` along a morphism from an affine scheme.
  have key ⦃T E : Scheme.{u}⦄ [IsAffine T] (g : yoneda.obj T ⟶ pullback f f)
      (fst : yoneda.obj E ⟶ F) (snd : E ⟶ T)
      (sq : IsPullback fst (yoneda.map snd) (pullback.diagonal f) g) : P snd := by
    obtain ⟨k, hp, hq, x, l, h₁, h₂, sqk⟩ :=
      exists_isPullback_diagonal_charts hF f (g ≫ pullback.fst f f) (g ≫ pullback.snd f f)
    -- `g` is the composite of the diagonal `T ⟶ T ×_S T` and `l : T ×_S T ⟶ F ×_{h_S} F`.
    have hg : yoneda.map (pullback.lift (𝟙 T) (𝟙 T) (by simp [pullback.condition])) ≫ l = g := by
      ext1 <;> simp only [Category.assoc, h₁, h₂] <;> simp [← Functor.map_comp_assoc]
    exact of_isPullback_map sqk sq hg (h _ _ k hp hq)
  refine ⟨hF.pullback_diagonal f, fun T E g fst snd sq ↦
    IsZariskiLocalAtTarget.of_openCover T.affineCover fun i ↦ ?_⟩
  exact key (yoneda.map (T.affineCover.f i) ≫ g) _ _
    (((IsPullback.of_hasPullback snd (T.affineCover.f i)).map yoneda).paste_horiz sq)

/-- Let `F` have representable diagonal, and let the diagonal of `f : F ⟶ h_S` be representable by
morphisms with `P`. Then `U ×_F V ⟶ U ×_S V` has `P` for all morphisms `a : h_U ⟶ F` and
`b : h_V ⟶ F` from schemes. -/
private theorem exists_of_presheaf_diagonal (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    {f : F ⟶ yoneda.obj S} (hf : P.presheaf.diagonal f) {U V : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (b : yoneda.obj V ⟶ F) :
    ∃ k : (hF.relativelyRepresentable a).pullback b ⟶
        pullback (yoneda.preimage (a ≫ f)) (yoneda.preimage (b ≫ f)),
      k ≫ pullback.fst _ _ = (hF.relativelyRepresentable a).fst' b ∧
      k ≫ pullback.snd _ _ = (hF.relativelyRepresentable a).snd b ∧ P k := by
  obtain ⟨k, hp, hq, _, _, _, _, sq⟩ := exists_isPullback_diagonal_charts hF f a b
  exact ⟨k, hp, hq, relative.property hf _ _ _ sq⟩

/-- Let `P` be stable under base change and descend along étale surjections, let `F` have
representable diagonal, and let `a : h_U ⟶ F` be an étale atlas. If `R` and `S` are the fibre
products `U ×_F U` and `U ×_G U`, then the diagonal of `f : F ⟶ G` is representable by morphisms
with `P` exactly when `k : R ⟶ S` has `P`. -/
theorem EtaleAtlas.presheaf_diagonal_iff [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Etale)] (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {U R S : Scheme.{u}} {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) {p q : R ⟶ U} {p' q' : S ⟶ U}
    {k : R ⟶ S} (h : IsPullback (yoneda.map p) (yoneda.map q) a a)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (a ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : P.presheaf.diagonal f ↔ P k :=
  relative_diagonal_iff_of_isPullback (hF.pullback_diagonal f) ha.presheaf_surjective_inf_etale h h'
    hp hq

/-- Let `P` be stable under base change and descend along étale surjections, let `F` have
representable diagonal, and let `b : h_V ⟶ G` be an étale atlas. The diagonal of `f : F ⟶ G` is
representable by morphisms with `P` exactly when the diagonal of its base change along `b` is. -/
theorem EtaleAtlas.presheaf_diagonal_iff_pullback_snd [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Etale)] (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    P.presheaf.diagonal f ↔ P.presheaf.diagonal (pullback.snd f b) :=
  relative_diagonal_iff_pullback_snd (hF.pullback_diagonal f) hb.presheaf_surjective_inf_etale

end Diagonal

/-! ### Separated, quasi-separated and locally separated morphisms -/

/-- A morphism `f : F ⟶ G` of algebraic spaces is *separated* if its diagonal `F ⟶ F ×_G F` is a
closed immersion (Stacks, Definition 67.4.2 (03HL)). -/
@[stacks 03HL]
def IsSeparatedSpace : MorphismProperty SchemePresheaf.{u} :=
  (MorphismProperty.presheaf @IsClosedImmersion.{u}).diagonal

/-- A morphism `f : F ⟶ G` of algebraic spaces is *quasi-separated* if its diagonal `F ⟶ F ×_G F` is
quasi-compact (Stacks, Definition 67.4.2 (03HL)). -/
@[stacks 03HL]
def IsQuasiSeparatedSpace : MorphismProperty SchemePresheaf.{u} :=
  (MorphismProperty.presheaf @QuasiCompact.{u}).diagonal

/-- A morphism `f : F ⟶ G` of algebraic spaces is *locally separated* if its diagonal `F ⟶ F ×_G F`
is an immersion (Stacks, Definition 67.4.2 (03HL)). -/
@[stacks 03HL]
def LocallySeparatedSpace : MorphismProperty SchemePresheaf.{u} :=
  (MorphismProperty.presheaf @IsImmersion.{u}).diagonal

namespace IsSeparatedSpace

/-- A morphism is separated exactly when its diagonal is representable by closed immersions. -/
theorem iff_diagonal {f : F ⟶ G} :
    IsSeparatedSpace f ↔ MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by closed immersions. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    IsSeparatedSpace f ↔ MorphismProperty.presheaf @IsClosedImmersion.{u} (diag F) :=
  have := relative_respectsIso (F := yoneda) @IsClosedImmersion.{u}
  diagonal_iff_diag hG

/-- Separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : IsSeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsClosedImmersion.{u}
  IsStableUnderBaseChange.diagonal

/-- Separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : IsSeparatedSpace.{u}.IsMultiplicative :=
  relative_diagonal_isMultiplicative (P := @IsClosedImmersion)

/-- Being separated is invariant under isomorphism. -/
instance respectsIso : IsSeparatedSpace.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- **Composites** of separated morphisms are separated. -/
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : IsSeparatedSpace f)
    (hg : IsSeparatedSpace g) : IsSeparatedSpace (f ≫ g) :=
  comp_mem _ _ _ hf hg

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is separated, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : IsSeparatedSpace f) (g : G ⟶ H) :
    IsSeparatedSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- If `f ≫ g` is separated, then so is `f` (Stacks, Lemma 67.4.10 (03KR)). -/
@[stacks 03KR]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (h : IsSeparatedSpace (f ≫ g)) : IsSeparatedSpace f :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsClosedImmersion.{u}
  (MorphismProperty.presheaf @IsClosedImmersion.{u}).diagonal.of_postcomp (W' := ⊤) f g trivial h

/-- Monomorphisms are separated. -/
theorem of_mono (f : F ⟶ G) [Mono f] : IsSeparatedSpace f :=
  have : ContainsIdentities @IsClosedImmersion.{u} := IsMultiplicative.toContainsIdentities
  relative_diagonal_of_mono (P := @IsClosedImmersion) f

/-- Being separated may be tested on the base changes to schemes (Stacks, Lemma 67.4.12
(03KM)). -/
@[stacks 03KM "(1) and (2)"]
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    IsSeparatedSpace f ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ G), IsSeparatedSpace (pullback.snd f g) :=
  have : RespectsIso @IsClosedImmersion.{u} := IsStableUnderBaseChange.respectsIso
  relative_diagonal_iff_forall_pullback_snd

/-- **Agreement with schemes.** A morphism of schemes is separated as a morphism of algebraic
spaces exactly when it is separated. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    IsSeparatedSpace (yoneda.map f) ↔ IsSeparated f :=
  relative_diagonal_map_iff.trans (by rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion])

/-- If `f : F ⟶ G` is separated, then `k : U ×_F V ⟶ U ×_G V` is a closed immersion for all
morphisms `h_U ⟶ F` and `h_V ⟶ F` from schemes for which these fibre products are schemes. -/
theorem isClosedImmersion_of_isPullback {f : F ⟶ G} (hf : IsSeparatedSpace f)
    {U V R S : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F} {p : R ⟶ U} {q : R ⟶ V}
    {p' : S ⟶ U} {q' : S ⟶ V} {k : R ⟶ S} (h : IsPullback (yoneda.map p) (yoneda.map q) a b)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : IsClosedImmersion k :=
  property_of_relative_diagonal (P := @IsClosedImmersion) hf h h' hp hq

/-- **Agreement on representable morphisms.** A morphism representable by schemes is separated
exactly when its base changes to schemes are separated. -/
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    IsSeparatedSpace f ↔ MorphismProperty.presheaf @IsSeparated f := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  exact relative_diagonal_iff_relative hf

/-- **The criterion on an étale atlas of the source.** Let `F` have representable diagonal, for
instance an algebraic space, let `a : h_U ⟶ F` be an étale atlas, and let `R` and `S` be the fibre
products `U ×_F U` and `U ×_G U`. Then `f : F ⟶ G` is separated exactly when `k : R ⟶ S` is
a closed immersion. For `F` the quotient of `U` by an étale equivalence relation `R`, this is a
condition on the relation. -/
theorem iff_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G} {U R S : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) {p q : R ⟶ U} {p' q' : S ⟶ U} {k : R ⟶ S}
    (h : IsPullback (yoneda.map p) (yoneda.map q) a a)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (a ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : IsSeparatedSpace f ↔ IsClosedImmersion k :=
  have := IsClosedImmersion.descendsAlong_surjective_inf_etale.{u}
  ha.presheaf_diagonal_iff (P := @IsClosedImmersion) hF h h' hp hq

/-- **The criterion on an étale atlas of the target** (Stacks, Lemma 67.4.12 (03KM)). Let `F` have
representable diagonal, for instance an algebraic space, and let `b : h_V ⟶ G` be an étale atlas.
Then `f : F ⟶ G` is separated exactly when its base change along `b` is. -/
@[stacks 03KM "(1) and (5)"]
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    IsSeparatedSpace f ↔ IsSeparatedSpace (pullback.snd f b) :=
  have := IsClosedImmersion.descendsAlong_surjective_inf_etale.{u}
  hb.presheaf_diagonal_iff_pullback_snd (P := @IsClosedImmersion) hF

/-- **Fpqc locality on the target.** Let `F` have representable diagonal, for instance an algebraic
space, and let `b : G' ⟶ G` be representable by fpqc covers. Then `f : F ⟶ G` is separated exactly
when its base change along `b` is. -/
theorem iff_pullback_snd_of_isFpqcCover (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {G' : SchemePresheaf.{u}} {b : G' ⟶ G} (hb : MorphismProperty.presheaf @IsFpqcCover b) :
    IsSeparatedSpace f ↔ IsSeparatedSpace (pullback.snd f b) :=
  have : RespectsIso @IsClosedImmersion.{u} := IsStableUnderBaseChange.respectsIso
  have : DescendsAlong @IsClosedImmersion.{u} @IsFpqcCover := IsFpqcCover.descendsAlong _
  relative_diagonal_iff_pullback_snd (hF.pullback_diagonal f) hb

/-- The case of an affine base of `iff_affine_charts`. -/
private theorem iff_affine_charts_of_isAffine (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    [IsAffine S] {f : F ⟶ yoneda.obj S} :
    IsSeparatedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F),
        IsAffine ((hF.relativelyRepresentable a).pullback b) ∧
          Function.Surjective (Algebra.TensorProduct.productMap
            ((hF.relativelyRepresentable a).fst' b).appTop.hom.toIntAlgHom
            ((hF.relativelyRepresentable a).snd b).appTop.hom.toIntAlgHom) := by
  refine ⟨fun h U V _ _ a b ↦ ?_, fun h ↦ presheaf_diagonal_of_forall_isAffine hF
    fun U V _ _ a b k hp hq ↦ (isClosedImmersion_iff_isAffine_and_surjective_productMap
      (.of_hasPullback _ _) hp hq).2 (h a b)⟩
  obtain ⟨k, hp, hq, hk⟩ := exists_of_presheaf_diagonal hF h a b
  exact (isClosedImmersion_iff_isAffine_and_surjective_productMap (.of_hasPullback _ _) hp hq).1 hk

/-- **Separatedness on affine charts** (Stacks, Lemma 66.3.4 (0AHS), which is the case
`S = Spec ℤ`). Let `F` have representable diagonal, for instance an algebraic space, and let `S` be
a separated scheme. A morphism `F ⟶ h_S` is separated exactly when, for all morphisms `a : h_U ⟶ F`
and `b : h_V ⟶ F` from affine schemes, the scheme `U ×_F V` is affine and
`Γ(U) ⊗[ℤ] Γ(V) ⟶ Γ(U ×_F V)` is surjective. The condition does not involve `S`. -/
@[stacks 0AHS]
theorem iff_affine_charts (hF : RepresentableDiagonal F) {S : Scheme.{u}} [S.IsSeparated]
    {f : F ⟶ yoneda.obj S} :
    IsSeparatedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F),
        IsAffine ((hF.relativelyRepresentable a).pullback b) ∧
          Function.Surjective (Algebra.TensorProduct.productMap
            ((hF.relativelyRepresentable a).fst' b).appTop.hom.toIntAlgHom
            ((hF.relativelyRepresentable a).snd b).appTop.hom.toIntAlgHom) := by
  -- Compose with `S ⟶ Spec Γ(S, ⊤)`, which is separated.
  rw [← iff_affine_charts_of_isAffine hF (f := f ≫ yoneda.map S.toSpecΓ)]
  exact ⟨fun h ↦ h.comp (yoneda_map_iff.2 inferInstance), of_comp⟩

end IsSeparatedSpace

namespace IsQuasiSeparatedSpace

/-- A morphism is quasi-separated exactly when its diagonal is representable by quasi-compact
morphisms. -/
theorem iff_diagonal {f : F ⟶ G} :
    IsQuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiCompact.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is quasi-separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by quasi-compact morphisms. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    IsQuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiCompact.{u} (diag F) :=
  have := relative_respectsIso (F := yoneda) @QuasiCompact.{u}
  diagonal_iff_diag hG

/-- Quasi-separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : IsQuasiSeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @QuasiCompact.{u}
  IsStableUnderBaseChange.diagonal

/-- Quasi-separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : IsQuasiSeparatedSpace.{u}.IsMultiplicative :=
  relative_diagonal_isMultiplicative (P := @QuasiCompact)

/-- Being quasi-separated is invariant under isomorphism. -/
instance respectsIso : IsQuasiSeparatedSpace.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- **Composites** of quasi-separated morphisms are quasi-separated. -/
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : IsQuasiSeparatedSpace f)
    (hg : IsQuasiSeparatedSpace g) : IsQuasiSeparatedSpace (f ≫ g) :=
  comp_mem _ _ _ hf hg

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is quasi-separated, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : IsQuasiSeparatedSpace f) (g : G ⟶ H) :
    IsQuasiSeparatedSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- If `f ≫ g` is quasi-separated, then so is `f` (Stacks, Lemma 67.4.10 (03KR)). -/
@[stacks 03KR]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (h : IsQuasiSeparatedSpace (f ≫ g)) :
    IsQuasiSeparatedSpace f :=
  have := relative_isStableUnderBaseChange (F := yoneda) @QuasiCompact.{u}
  (MorphismProperty.presheaf @QuasiCompact.{u}).diagonal.of_postcomp (W' := ⊤) f g trivial h

/-- Monomorphisms are quasi-separated. -/
theorem of_mono (f : F ⟶ G) [Mono f] : IsQuasiSeparatedSpace f :=
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  have : ContainsIdentities @QuasiCompact.{u} := IsMultiplicative.toContainsIdentities
  relative_diagonal_of_mono (P := @QuasiCompact) f

/-- Being quasi-separated may be tested on the base changes to schemes (Stacks, Lemma 67.4.12
(03KM)). -/
@[stacks 03KM "(1) and (2)"]
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    IsQuasiSeparatedSpace f ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ G), IsQuasiSeparatedSpace (pullback.snd f g) :=
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  relative_diagonal_iff_forall_pullback_snd

/-- **Agreement with schemes.** A morphism of schemes is quasi-separated as a morphism of algebraic
spaces exactly when it is quasi-separated. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    IsQuasiSeparatedSpace (yoneda.map f) ↔ QuasiSeparated f :=
  relative_diagonal_map_iff.trans (by rw [quasiSeparated_eq_diagonal_is_quasiCompact])

/-- If `f : F ⟶ G` is quasi-separated, then `k : U ×_F V ⟶ U ×_G V` is quasi-compact for all
morphisms `h_U ⟶ F` and `h_V ⟶ F` from schemes for which these fibre products are schemes. -/
theorem quasiCompact_of_isPullback {f : F ⟶ G} (hf : IsQuasiSeparatedSpace f)
    {U V R S : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F} {p : R ⟶ U} {q : R ⟶ V}
    {p' : S ⟶ U} {q' : S ⟶ V} {k : R ⟶ S} (h : IsPullback (yoneda.map p) (yoneda.map q) a b)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : QuasiCompact k :=
  property_of_relative_diagonal (P := @QuasiCompact) hf h h' hp hq

/-- **Agreement on representable morphisms.** A morphism representable by schemes is quasi-separated
exactly when its base changes to schemes are quasi-separated. -/
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    IsQuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiSeparated f := by
  rw [quasiSeparated_eq_diagonal_is_quasiCompact]
  exact relative_diagonal_iff_relative hf

/-- **The criterion on an étale atlas of the source.** Let `F` have representable diagonal, for
instance an algebraic space, let `a : h_U ⟶ F` be an étale atlas, and let `R` and `S` be the fibre
products `U ×_F U` and `U ×_G U`. Then `f : F ⟶ G` is quasi-separated exactly when `k : R ⟶ S` is
quasi-compact. For `F` the quotient of `U` by an étale equivalence relation `R`, this is a
condition on the relation. -/
theorem iff_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G} {U R S : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) {p q : R ⟶ U} {p' q' : S ⟶ U} {k : R ⟶ S}
    (h : IsPullback (yoneda.map p) (yoneda.map q) a a)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (a ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : IsQuasiSeparatedSpace f ↔ QuasiCompact k :=
  have := QuasiCompact.descendsAlong_surjective_inf_etale.{u}
  ha.presheaf_diagonal_iff (P := @QuasiCompact) hF h h' hp hq

/-- **The criterion on an étale atlas of the target** (Stacks, Lemma 67.4.12 (03KM)). Let `F` have
representable diagonal, for instance an algebraic space, and let `b : h_V ⟶ G` be an étale atlas.
Then `f : F ⟶ G` is quasi-separated exactly when its base change along `b` is. -/
@[stacks 03KM "(1) and (5)"]
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    IsQuasiSeparatedSpace f ↔ IsQuasiSeparatedSpace (pullback.snd f b) :=
  have := QuasiCompact.descendsAlong_surjective_inf_etale.{u}
  hb.presheaf_diagonal_iff_pullback_snd (P := @QuasiCompact) hF

/-- **Fpqc locality on the target.** Let `F` have representable diagonal, for instance an algebraic
space, and let `b : G' ⟶ G` be representable by fpqc covers. Then `f : F ⟶ G` is quasi-separated
exactly when its base change along `b` is. -/
theorem iff_pullback_snd_of_isFpqcCover (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {G' : SchemePresheaf.{u}} {b : G' ⟶ G} (hb : MorphismProperty.presheaf @IsFpqcCover b) :
    IsQuasiSeparatedSpace f ↔ IsQuasiSeparatedSpace (pullback.snd f b) :=
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  have : DescendsAlong @QuasiCompact.{u} @IsFpqcCover := IsFpqcCover.descendsAlong _
  relative_diagonal_iff_pullback_snd (hF.pullback_diagonal f) hb

/-- The case of an affine base of `iff_affine_charts`. -/
private theorem iff_affine_charts_of_isAffine (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    [IsAffine S] {f : F ⟶ yoneda.obj S} :
    IsQuasiSeparatedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F),
        CompactSpace ((hF.relativelyRepresentable a).pullback b) := by
  refine ⟨fun h U V _ _ a b ↦ ?_, fun h ↦ presheaf_diagonal_of_forall_isAffine hF
    fun U V _ _ a b k _ _ ↦ (quasiCompact_iff_compactSpace k).2 (h a b)⟩
  obtain ⟨k, -, -, hk⟩ := exists_of_presheaf_diagonal hF h a b
  exact (quasiCompact_iff_compactSpace k).1 hk

/-- **Quasi-separatedness on affine charts** (Stacks, Lemma 66.3.3 (0AHR), which is the case
`S = Spec ℤ`). Let `F` have representable diagonal, for instance an algebraic space, and let `S` be
a quasi-separated scheme. A morphism `F ⟶ h_S` is quasi-separated exactly when, for all morphisms
`a : h_U ⟶ F` and `b : h_V ⟶ F` from affine schemes, the scheme `U ×_F V` is quasi-compact. The
condition does not involve `S`. -/
@[stacks 0AHR]
theorem iff_affine_charts (hF : RepresentableDiagonal F) {S : Scheme.{u}}
    [QuasiSeparatedSpace S] {f : F ⟶ yoneda.obj S} :
    IsQuasiSeparatedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F),
        CompactSpace ((hF.relativelyRepresentable a).pullback b) := by
  -- Compose with `S ⟶ Spec Γ(S, ⊤)`, which is quasi-separated.
  rw [← iff_affine_charts_of_isAffine hF (f := f ≫ yoneda.map S.toSpecΓ)]
  exact ⟨fun h ↦ h.comp (yoneda_map_iff.2 inferInstance), of_comp⟩

end IsQuasiSeparatedSpace

namespace LocallySeparatedSpace

/-- A morphism is locally separated exactly when its diagonal is representable by immersions. -/
theorem iff_diagonal {f : F ⟶ G} :
    LocallySeparatedSpace f ↔ MorphismProperty.presheaf @IsImmersion.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is locally separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by immersions. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    LocallySeparatedSpace f ↔ MorphismProperty.presheaf @IsImmersion.{u} (diag F) :=
  have := relative_respectsIso (F := yoneda) @IsImmersion.{u}
  diagonal_iff_diag hG

/-- Locally separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : LocallySeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsImmersion.{u}
  IsStableUnderBaseChange.diagonal

/-- Locally separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : LocallySeparatedSpace.{u}.IsMultiplicative :=
  relative_diagonal_isMultiplicative (P := @IsImmersion)

/-- Being locally separated is invariant under isomorphism. -/
instance respectsIso : LocallySeparatedSpace.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- **Composites** of locally separated morphisms are locally separated. -/
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : LocallySeparatedSpace f)
    (hg : LocallySeparatedSpace g) : LocallySeparatedSpace (f ≫ g) :=
  comp_mem _ _ _ hf hg

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is locally separated, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : LocallySeparatedSpace f) (g : G ⟶ H) :
    LocallySeparatedSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- If `f ≫ g` is locally separated, then so is `f` (Stacks, Lemma 67.4.10 (03KR)). -/
@[stacks 03KR]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (h : LocallySeparatedSpace (f ≫ g)) :
    LocallySeparatedSpace f :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsImmersion.{u}
  (MorphismProperty.presheaf @IsImmersion.{u}).diagonal.of_postcomp (W' := ⊤) f g trivial h

/-- Monomorphisms are locally separated. -/
theorem of_mono (f : F ⟶ G) [Mono f] : LocallySeparatedSpace f :=
  have : RespectsIso @IsImmersion.{u} := IsStableUnderBaseChange.respectsIso
  have : ContainsIdentities @IsImmersion.{u} := IsMultiplicative.toContainsIdentities
  relative_diagonal_of_mono (P := @IsImmersion) f

/-- Being locally separated may be tested on the base changes to schemes (Stacks, Lemma 67.4.12
(03KM)). -/
@[stacks 03KM "(1) and (2)"]
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    LocallySeparatedSpace f ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ G), LocallySeparatedSpace (pullback.snd f g) :=
  have : RespectsIso @IsImmersion.{u} := IsStableUnderBaseChange.respectsIso
  relative_diagonal_iff_forall_pullback_snd

/-- If `f : F ⟶ G` is locally separated, then `k : U ×_F V ⟶ U ×_G V` is an immersion for all
morphisms `h_U ⟶ F` and `h_V ⟶ F` from schemes for which these fibre products are schemes. -/
theorem isImmersion_of_isPullback {f : F ⟶ G} (hf : LocallySeparatedSpace f)
    {U V R S : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F} {p : R ⟶ U} {q : R ⟶ V}
    {p' : S ⟶ U} {q' : S ⟶ V} {k : R ⟶ S} (h : IsPullback (yoneda.map p) (yoneda.map q) a b)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : IsImmersion k :=
  property_of_relative_diagonal (P := @IsImmersion) hf h h' hp hq

/-- **The criterion on an étale atlas of the source.** Let `F` have representable diagonal, for
instance an algebraic space, let `a : h_U ⟶ F` be an étale atlas, and let `R` and `S` be the fibre
products `U ×_F U` and `U ×_G U`. Then `f : F ⟶ G` is locally separated exactly when `k : R ⟶ S` is
an immersion. For `F` the quotient of `U` by an étale equivalence relation `R`, this is a condition
on the relation. -/
theorem iff_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G} {U R S : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) {p q : R ⟶ U} {p' q' : S ⟶ U} {k : R ⟶ S}
    (h : IsPullback (yoneda.map p) (yoneda.map q) a a)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (a ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : LocallySeparatedSpace f ↔ IsImmersion k :=
  have := IsImmersion.descendsAlong_surjective_inf_etale.{u}
  ha.presheaf_diagonal_iff (P := @IsImmersion) hF h h' hp hq

/-- **The criterion on an étale atlas of the target** (Stacks, Lemma 67.4.12 (03KM)). Let `F` have
representable diagonal, for instance an algebraic space, and let `b : h_V ⟶ G` be an étale atlas.
Then `f : F ⟶ G` is locally separated exactly when its base change along `b` is. -/
@[stacks 03KM "(1) and (5)"]
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    LocallySeparatedSpace f ↔ LocallySeparatedSpace (pullback.snd f b) :=
  have := IsImmersion.descendsAlong_surjective_inf_etale.{u}
  hb.presheaf_diagonal_iff_pullback_snd (P := @IsImmersion) hF

/-- Morphisms representable by schemes are locally separated: the diagonal of a morphism of schemes
is an immersion. -/
theorem of_relativelyRepresentable {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    LocallySeparatedSpace f :=
  (relative_diagonal_iff_relative hf).2
    ⟨hf, fun _ _ _ _ snd _ ↦ (inferInstance : IsImmersion (pullback.diagonal snd))⟩

/-- Every morphism of schemes is locally separated. -/
@[simp]
theorem yoneda_map {X Y : Scheme.{u}} (f : X ⟶ Y) : LocallySeparatedSpace (yoneda.map f) :=
  of_relativelyRepresentable (.map _ f)

end LocallySeparatedSpace

namespace IsSeparatedSpace

/-- Separated morphisms are quasi-separated (Stacks, Lemma 67.4.3 (03KK)). -/
@[stacks 03KK]
theorem isQuasiSeparatedSpace {f : F ⟶ G} (h : IsSeparatedSpace f) : IsQuasiSeparatedSpace f :=
  relative_monotone (P := @IsClosedImmersion) (P' := @QuasiCompact)
    (fun _ _ g (_ : IsClosedImmersion g) ↦ (inferInstance : QuasiCompact g)) _ h

/-- Separated morphisms are locally separated (Stacks, Lemma 67.4.3 (03KK)). -/
@[stacks 03KK]
theorem locallySeparatedSpace {f : F ⟶ G} (h : IsSeparatedSpace f) : LocallySeparatedSpace f :=
  relative_monotone (P := @IsClosedImmersion) (P' := @IsImmersion)
    (fun _ _ g (_ : IsClosedImmersion g) ↦ (inferInstance : IsImmersion g)) _ h

end IsSeparatedSpace

end TauCeti.AlgebraicGeometry.Spaces
