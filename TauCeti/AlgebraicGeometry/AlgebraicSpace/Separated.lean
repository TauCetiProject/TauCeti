/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FiberProduct
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
import TauCeti.CategoryTheory.MorphismProperty.Representable.Diagonal

/-!
# Separated morphisms of algebraic spaces

The diagonal `F ⟶ F ×_G F` of a morphism `f : F ⟶ G` of algebraic spaces is representable by
schemes. The morphism `f` is *separated* if its diagonal is a closed immersion, *quasi-separated* if
its diagonal is quasi-compact, and *locally separated* if its diagonal is an immersion (Stacks,
Definition 67.4.2 (03HL)). These are the properties `Spaces.IsSeparatedSpace`,
`Spaces.QuasiSeparatedSpace` and `Spaces.LocallySeparatedSpace`.

All three are stable under base change and composition, hold for monomorphisms, and hold for `f` if
they hold for `f ≫ g`. On morphisms of schemes, and on morphisms representable by schemes, they are
the notions for schemes; in particular a morphism representable by schemes is locally separated.

Being separated and being quasi-separated can be read on charts of `F`, without the diagonal.

* Let `f : F ⟶ h_S` be a morphism to an affine scheme. It is separated exactly when, for all
  morphisms `h_U ⟶ F` and `h_V ⟶ F` from affine schemes, `U ×_F V` is affine and
  `Γ(U) ⊗ Γ(V) ⟶ Γ(U ×_F V)` is surjective, and quasi-separated exactly when these `U ×_F V` are
  quasi-compact (Stacks, Lemmas 66.3.4 (0AHS) and 66.3.3 (0AHR)).
* For an étale atlas `h_U ⟶ F`, the morphism `f` is separated, or quasi-separated, exactly when
  `U ×_F U ⟶ U ×_G U` is a closed immersion, or quasi-compact.

Both properties can also be tested after base change to an étale atlas of `G`.

As for `Spaces.EtaleLocal`, the predicates are defined for all morphisms of presheaves on schemes,
and the results ask only for the parts of being an algebraic space that they use. The general
statements, for the diagonal being representable by morphisms with a property `P`, are in
`TauCeti.CategoryTheory.MorphismProperty.Representable.Diagonal`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace`,
  `TauCeti.AlgebraicGeometry.Spaces.QuasiSeparatedSpace` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallySeparatedSpace`: separated, quasi-separated and locally
  separated morphisms of algebraic spaces.
* The theorems `yoneda_map_iff` and `iff_presheaf` in the namespaces of the first two, and
  `TauCeti.AlgebraicGeometry.Spaces.LocallySeparatedSpace.of_relativelyRepresentable`: agreement
  with schemes and with morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace.iff_affine_charts` and
  `TauCeti.AlgebraicGeometry.Spaces.QuasiSeparatedSpace.iff_affine_charts`: the criteria on affine
  charts.
* The theorems `iff_of_etaleAtlas` and `iff_pullback_snd_of_etaleAtlas` in the namespaces of the
  first two: the criteria on an étale atlas of the source and of the target.
* `TauCeti.AlgebraicGeometry.Spaces.IsSeparatedSpace.isClosedImmersion_of_isPullback`,
  `TauCeti.AlgebraicGeometry.Spaces.QuasiSeparatedSpace.quasiCompact_of_isPullback` and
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

/-- If `F` has representable diagonal, then so has every morphism `f : F ⟶ G`: the relative diagonal
`F ⟶ F ×_G F` is representable by schemes. -/
theorem RepresentableDiagonal.pullback_diagonal (hF : RepresentableDiagonal F) (f : F ⟶ G) :
    yoneda.relativelyRepresentable (pullback.diagonal f) :=
  (representableDiagonal_iff_diag.1 hF).pullback_diagonal f

/-- For `G` terminal, the diagonal of `f : F ⟶ G` is representable by morphisms with `P` exactly
when the diagonal `F ⟶ F ⨯ F` is. -/
theorem presheaf_diagonal_iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    P.presheaf.diagonal f ↔ P.presheaf (diag F) := by
  let e : pullback f f ≅ F ⨯ F :=
    { hom := prod.lift (pullback.fst f f) (pullback.snd f f)
      inv := pullback.lift prod.fst prod.snd (hG.hom_ext _ _) }
  have := e.isIso_hom
  rw [diagonal_iff, ← P.presheaf.cancel_right_of_respectsIso (pullback.diagonal f) e.hom]
  congr!
  ext <;> simp [e]

/-- For `P` stable under base change and composition and containing the identities, so are the
morphisms whose diagonal is representable by morphisms with `P`. -/
private theorem presheaf_diagonal_isMultiplicative [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] : P.presheaf.diagonal.IsMultiplicative :=
  have := relative_isStableUnderBaseChange (F := yoneda) P
  have : P.presheaf.IsMultiplicative := relative_isMultiplicative P
  inferInstance

/-- The diagonal of a monomorphism is an isomorphism, so it is representable by morphisms with `P`
for `P` stable under base change and containing the identities. -/
private theorem presheaf_diagonal_of_mono [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    (f : F ⟶ G) [Mono f] : P.presheaf.diagonal f :=
  have : P.presheaf.IsMultiplicative := relative_isMultiplicative P
  of_isIso P.presheaf (pullback.diagonal f)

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

/-- An étale atlas is representable by étale surjections. -/
theorem EtaleAtlas.presheaf_surjective_inf_etale {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : MorphismProperty.presheaf (@Surjective ⊓ @Etale) a :=
  ⟨ha.relativelyRepresentable, fun _ _ g fst snd sq ↦
    ⟨ha.surjective.property g fst snd sq, ha.etale.property g fst snd sq⟩⟩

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
  have : (@Surjective ⊓ @Etale : MorphismProperty Scheme.{u}).IsStableUnderComposition :=
    ⟨fun _ _ ⟨(_ : Surjective _), (_ : Etale _)⟩ ⟨(_ : Surjective _), (_ : Etale _)⟩ ↦
      ⟨inferInstanceAs (Surjective _), inferInstanceAs (Etale _)⟩⟩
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
def QuasiSeparatedSpace : MorphismProperty SchemePresheaf.{u} :=
  (MorphismProperty.presheaf @QuasiCompact.{u}).diagonal

/-- A morphism `f : F ⟶ G` of algebraic spaces is *locally separated* if its diagonal `F ⟶ F ×_G F`
is an immersion (Stacks, Definition 67.4.2 (03HL)). -/
@[stacks 03HL]
def LocallySeparatedSpace : MorphismProperty SchemePresheaf.{u} :=
  (MorphismProperty.presheaf @IsImmersion.{u}).diagonal

private theorem descendsAlong_surjective_inf_etale_isClosedImmersion :
    DescendsAlong @IsClosedImmersion.{u} (@Surjective ⊓ @Etale) :=
  have := IsClosedImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  descendsAlong_surjective_inf_etale _

private theorem descendsAlong_surjective_inf_etale_quasiCompact :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @Etale) :=
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation @QuasiCompact.{u}
  descendsAlong_surjective_inf_etale _

namespace IsSeparatedSpace

/-- A morphism is separated exactly when its diagonal is representable by closed immersions. -/
theorem iff_diagonal {f : F ⟶ G} :
    IsSeparatedSpace f ↔ MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by closed immersions. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    IsSeparatedSpace f ↔ MorphismProperty.presheaf @IsClosedImmersion.{u} (diag F) :=
  presheaf_diagonal_iff_diag hG

/-- Separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : IsSeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsClosedImmersion.{u}
  IsStableUnderBaseChange.diagonal

/-- Separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : IsSeparatedSpace.{u}.IsMultiplicative :=
  presheaf_diagonal_isMultiplicative (P := @IsClosedImmersion)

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
  presheaf_diagonal_of_mono (P := @IsClosedImmersion) f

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
  have := descendsAlong_surjective_inf_etale_isClosedImmersion
  ha.presheaf_diagonal_iff (P := @IsClosedImmersion) hF h h' hp hq

/-- **The criterion on an étale atlas of the target** (Stacks, Lemma 67.4.12 (03KM)). Let `F` have
representable diagonal, for instance an algebraic space, and let `b : h_V ⟶ G` be an étale atlas.
Then `f : F ⟶ G` is separated exactly when its base change along `b` is. -/
@[stacks 03KM "(1) and (5)"]
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    IsSeparatedSpace f ↔ IsSeparatedSpace (pullback.snd f b) :=
  have := descendsAlong_surjective_inf_etale_isClosedImmersion
  hb.presheaf_diagonal_iff_pullback_snd (P := @IsClosedImmersion) hF

/-- **Separatedness on affine charts** (Stacks, Lemma 66.3.4 (0AHS), which is the case
`S = Spec ℤ`). Let `F` have representable diagonal, for instance an algebraic space, and let `S` be
an affine scheme. A morphism `F ⟶ h_S` is separated exactly when, for all morphisms `a : h_U ⟶ F`
and `b : h_V ⟶ F` from affine schemes, the scheme `U ×_F V` is affine and
`Γ(U) ⊗[ℤ] Γ(V) ⟶ Γ(U ×_F V)` is surjective. The condition does not involve `S`. -/
@[stacks 0AHS]
theorem iff_affine_charts (hF : RepresentableDiagonal F) {S : Scheme.{u}} [IsAffine S]
    {f : F ⟶ yoneda.obj S} :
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

end IsSeparatedSpace

namespace QuasiSeparatedSpace

/-- A morphism is quasi-separated exactly when its diagonal is representable by quasi-compact
morphisms. -/
theorem iff_diagonal {f : F ⟶ G} :
    QuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiCompact.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is quasi-separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by quasi-compact morphisms. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    QuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiCompact.{u} (diag F) :=
  presheaf_diagonal_iff_diag hG

/-- Quasi-separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : QuasiSeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @QuasiCompact.{u}
  IsStableUnderBaseChange.diagonal

/-- Quasi-separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : QuasiSeparatedSpace.{u}.IsMultiplicative :=
  presheaf_diagonal_isMultiplicative (P := @QuasiCompact)

/-- Being quasi-separated is invariant under isomorphism. -/
instance respectsIso : QuasiSeparatedSpace.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- **Composites** of quasi-separated morphisms are quasi-separated. -/
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : QuasiSeparatedSpace f)
    (hg : QuasiSeparatedSpace g) : QuasiSeparatedSpace (f ≫ g) :=
  comp_mem _ _ _ hf hg

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is quasi-separated, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H`. -/
theorem pullback_snd {f : F ⟶ H} (hf : QuasiSeparatedSpace f) (g : G ⟶ H) :
    QuasiSeparatedSpace (pullback.snd f g) :=
  MorphismProperty.pullback_snd f g hf

/-- If `f ≫ g` is quasi-separated, then so is `f` (Stacks, Lemma 67.4.10 (03KR)). -/
@[stacks 03KR]
theorem of_comp {f : F ⟶ G} {g : G ⟶ H} (h : QuasiSeparatedSpace (f ≫ g)) : QuasiSeparatedSpace f :=
  have := relative_isStableUnderBaseChange (F := yoneda) @QuasiCompact.{u}
  (MorphismProperty.presheaf @QuasiCompact.{u}).diagonal.of_postcomp (W' := ⊤) f g trivial h

/-- Monomorphisms are quasi-separated. -/
theorem of_mono (f : F ⟶ G) [Mono f] : QuasiSeparatedSpace f :=
  presheaf_diagonal_of_mono (P := @QuasiCompact) f

/-- Being quasi-separated may be tested on the base changes to schemes (Stacks, Lemma 67.4.12
(03KM)). -/
@[stacks 03KM "(1) and (2)"]
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    QuasiSeparatedSpace f ↔
      ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ G), QuasiSeparatedSpace (pullback.snd f g) :=
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  relative_diagonal_iff_forall_pullback_snd

/-- **Agreement with schemes.** A morphism of schemes is quasi-separated as a morphism of algebraic
spaces exactly when it is quasi-separated. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    QuasiSeparatedSpace (yoneda.map f) ↔ QuasiSeparated f :=
  relative_diagonal_map_iff.trans (by rw [quasiSeparated_eq_diagonal_is_quasiCompact])

/-- If `f : F ⟶ G` is quasi-separated, then `k : U ×_F V ⟶ U ×_G V` is quasi-compact for all
morphisms `h_U ⟶ F` and `h_V ⟶ F` from schemes for which these fibre products are schemes. -/
theorem quasiCompact_of_isPullback {f : F ⟶ G} (hf : QuasiSeparatedSpace f)
    {U V R S : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F} {p : R ⟶ U} {q : R ⟶ V}
    {p' : S ⟶ U} {q' : S ⟶ V} {k : R ⟶ S} (h : IsPullback (yoneda.map p) (yoneda.map q) a b)
    (h' : IsPullback (yoneda.map p') (yoneda.map q') (a ≫ f) (b ≫ f)) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : QuasiCompact k :=
  property_of_relative_diagonal (P := @QuasiCompact) hf h h' hp hq

/-- **Agreement on representable morphisms.** A morphism representable by schemes is quasi-separated
exactly when its base changes to schemes are quasi-separated. -/
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    QuasiSeparatedSpace f ↔ MorphismProperty.presheaf @QuasiSeparated f := by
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
    (hq : k ≫ q' = q) : QuasiSeparatedSpace f ↔ QuasiCompact k :=
  have := descendsAlong_surjective_inf_etale_quasiCompact
  ha.presheaf_diagonal_iff (P := @QuasiCompact) hF h h' hp hq

/-- **The criterion on an étale atlas of the target** (Stacks, Lemma 67.4.12 (03KM)). Let `F` have
representable diagonal, for instance an algebraic space, and let `b : h_V ⟶ G` be an étale atlas.
Then `f : F ⟶ G` is quasi-separated exactly when its base change along `b` is. -/
@[stacks 03KM "(1) and (5)"]
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {f : F ⟶ G}
    {V : Scheme.{u}} {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    QuasiSeparatedSpace f ↔ QuasiSeparatedSpace (pullback.snd f b) :=
  have := descendsAlong_surjective_inf_etale_quasiCompact
  hb.presheaf_diagonal_iff_pullback_snd (P := @QuasiCompact) hF

/-- **Quasi-separatedness on affine charts** (Stacks, Lemma 66.3.3 (0AHR), which is the case
`S = Spec ℤ`). Let `F` have representable diagonal, for instance an algebraic space, and let `S` be
an affine scheme. A morphism `F ⟶ h_S` is quasi-separated exactly when, for all morphisms
`a : h_U ⟶ F` and `b : h_V ⟶ F` from affine schemes, the scheme `U ×_F V` is quasi-compact. The
condition does not involve `S`. -/
@[stacks 0AHR]
theorem iff_affine_charts (hF : RepresentableDiagonal F) {S : Scheme.{u}} [IsAffine S]
    {f : F ⟶ yoneda.obj S} :
    QuasiSeparatedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F),
        CompactSpace ((hF.relativelyRepresentable a).pullback b) := by
  refine ⟨fun h U V _ _ a b ↦ ?_, fun h ↦ presheaf_diagonal_of_forall_isAffine hF
    fun U V _ _ a b k _ _ ↦ (quasiCompact_iff_compactSpace k).2 (h a b)⟩
  obtain ⟨k, -, -, hk⟩ := exists_of_presheaf_diagonal hF h a b
  exact (quasiCompact_iff_compactSpace k).1 hk

end QuasiSeparatedSpace

namespace LocallySeparatedSpace

/-- A morphism is locally separated exactly when its diagonal is representable by immersions. -/
theorem iff_diagonal {f : F ⟶ G} :
    LocallySeparatedSpace f ↔ MorphismProperty.presheaf @IsImmersion.{u} (pullback.diagonal f) :=
  Iff.rfl

/-- For `G` terminal, `F ⟶ G` is locally separated exactly when the diagonal `F ⟶ F ⨯ F` is
representable by immersions. -/
theorem iff_diag (hG : IsTerminal G) {f : F ⟶ G} :
    LocallySeparatedSpace f ↔ MorphismProperty.presheaf @IsImmersion.{u} (diag F) :=
  presheaf_diagonal_iff_diag hG

/-- Locally separated morphisms are stable under base change (Stacks, Lemma 67.4.4 (03KL)). -/
@[stacks 03KL]
instance isStableUnderBaseChange : LocallySeparatedSpace.{u}.IsStableUnderBaseChange :=
  have := relative_isStableUnderBaseChange (F := yoneda) @IsImmersion.{u}
  IsStableUnderBaseChange.diagonal

/-- Locally separated morphisms are stable under composition (Stacks, Lemma 67.4.8 (03KQ)) and
contain the identities. -/
@[stacks 03KQ]
instance isMultiplicative : LocallySeparatedSpace.{u}.IsMultiplicative :=
  presheaf_diagonal_isMultiplicative (P := @IsImmersion)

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
  presheaf_diagonal_of_mono (P := @IsImmersion) f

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
theorem quasiSeparatedSpace {f : F ⟶ G} (h : IsSeparatedSpace f) : QuasiSeparatedSpace f :=
  relative_monotone (P := @IsClosedImmersion) (P' := @QuasiCompact)
    (fun _ _ g (_ : IsClosedImmersion g) ↦ (inferInstance : QuasiCompact g)) _ h

/-- Separated morphisms are locally separated (Stacks, Lemma 67.4.3 (03KK)). -/
@[stacks 03KK]
theorem locallySeparatedSpace {f : F ⟶ G} (h : IsSeparatedSpace f) : LocallySeparatedSpace f :=
  relative_monotone (P := @IsClosedImmersion) (P' := @IsImmersion)
    (fun _ _ g (_ : IsClosedImmersion g) ↦ (inferInstance : IsImmersion g)) _ h

end IsSeparatedSpace

namespace AlgSpace

/-- Separated morphisms of algebraic spaces are stable under base change. -/
instance isSeparatedSpace_isStableUnderBaseChange :
    (IsSeparatedSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf := of_isPullback (P := IsSeparatedSpace) (sq.map toPresheaf) hf

/-- Separated morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance isSeparatedSpace_isMultiplicative :
    (IsSeparatedSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  inferInstance

/-- Quasi-separated morphisms of algebraic spaces are stable under base change. -/
instance quasiSeparatedSpace_isStableUnderBaseChange :
    (QuasiSeparatedSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf := of_isPullback (P := QuasiSeparatedSpace) (sq.map toPresheaf) hf

/-- Quasi-separated morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance quasiSeparatedSpace_isMultiplicative :
    (QuasiSeparatedSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  inferInstance

/-- Locally separated morphisms of algebraic spaces are stable under base change. -/
instance locallySeparatedSpace_isStableUnderBaseChange :
    (LocallySeparatedSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf := of_isPullback (P := LocallySeparatedSpace) (sq.map toPresheaf) hf

/-- Locally separated morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance locallySeparatedSpace_isMultiplicative :
    (LocallySeparatedSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  inferInstance

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
