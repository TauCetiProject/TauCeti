/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Etale.MorphismProperty

/-!
# Étale-local properties of morphisms of algebraic spaces

A property `P` of morphisms of schemes is extended to morphisms `f : F ⟶ G` of algebraic spaces by
reading it on one étale chart: `Spaces.EtaleLocal P f` asks for a commutative square

```
h_U --h_h--> h_V
 |            |
 a            b
 v            v
 F  ---f--->  G
```

with `a` an étale atlas of `F`, `b` étale, and `h : U ⟶ V` a morphism of schemes with `P` (Stacks,
Lemma 67.22.1 (03MJ) and Definition 67.22.2 (04RD)). The morphism `f` need not be representable by
schemes. This is how smooth, flat and étale morphisms of algebraic spaces are defined, among them
the base changes to schemes of an atlas of an algebraic stack.

Suppose that `P` is étale local on the source and on the target and stable under postcomposition
with open immersions, as smooth, flat and étale morphisms and morphisms locally of finite
presentation are. Then the property does not depend on the square, it agrees with `P` on morphisms
of schemes, and for `P` stable under base change it agrees with `MorphismProperty.presheaf P` on the
morphisms representable by schemes. The stability under postcomposition with open immersions cannot
be omitted (Stacks, Example 35.32.2 (04QY)). Stability under composition and under base change is
inherited from `P`.

`EtaleLocal P` is defined for all morphisms of presheaves on schemes. The results that need a chart
of a presheaf ask only for an étale atlas, which an algebraic space has by
`Spaces.IsAlgebraicSpace.exists_etaleAtlas`; the property of morphisms of `Spaces.AlgSpace` is
`(EtaleLocal P).inverseImage AlgSpace.toPresheaf`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal`: the extension of a property of morphisms of schemes
  to morphisms of algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_forall_square`: the property may be tested on any
  square, and then holds on all of them.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_of_etaleAtlas`: the property may be tested on a
  single square whose left side is an étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.yoneda_map_iff`: on morphisms of schemes it is `P`.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.comp` and the instance
  `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.isStableUnderComposition`: stability under
  composition.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.of_isPullback` and
  `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.pullback_snd`: stability under base change.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_forall_pullback_snd`: the property is read on
  the base changes to schemes.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_comp_of_etaleAtlas` and
  `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_pullback_snd_of_etaleAtlas`: locality on the
  source and on the target.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.of_comp` and
  `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.of_comp_top`: cancellation of a morphism on the
  right.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_presheaf`: on morphisms representable by schemes
  it is `MorphismProperty.presheaf P`.

## References

* [Stacks Project, Lemma 67.22.1](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Definition 67.22.2](https://stacks.math.columbia.edu/tag/04RD)
* [Stacks Project, Lemma 35.32.6](https://stacks.math.columbia.edu/tag/04R2)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism `f : F ⟶ G` of algebraic spaces has the property `P` of morphisms of schemes *étale
locally* if there are an étale atlas `a : h_U ⟶ F`, an étale morphism `b : h_V ⟶ G` and a morphism
of schemes `h : U ⟶ V` over `f` with `P` (Stacks, Lemma 67.22.1 (03MJ) (2) and Definition 67.22.2
(04RD)). For `P` étale local on the source and on the target and stable under postcomposition with
open immersions, this does not depend on the square (`EtaleLocal.iff_forall_square`). -/
@[stacks 04RD]
def EtaleLocal (P : MorphismProperty Scheme.{u}) : MorphismProperty SchemePresheaf.{u} :=
  fun F G f ↦ ∃ (U V : Scheme.{u}) (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
    EtaleAtlas a ∧ MorphismProperty.presheaf @Etale b ∧ a ≫ f = yoneda.map h ≫ b ∧ P h

namespace EtaleLocal

variable {P Q : MorphismProperty Scheme.{u}}

/-- Unfolds `EtaleLocal P f` to the existence of a square of étale charts. -/
theorem iff_exists_square {f : F ⟶ G} :
    EtaleLocal P f ↔
      ∃ (U V : Scheme.{u}) (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        EtaleAtlas a ∧ MorphismProperty.presheaf @Etale b ∧ a ≫ f = yoneda.map h ≫ b ∧ P h :=
  Iff.rfl

/-- The source of a morphism which has `P` étale locally has an étale atlas. -/
theorem exists_etaleAtlas {f : F ⟶ G} (hf : EtaleLocal P f) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a :=
  let ⟨U, _, a, _, _, ha, _⟩ := hf
  ⟨U, a, ha⟩

/-- `EtaleLocal P` is monotone in `P`. -/
theorem mono (hPQ : P ≤ Q) : EtaleLocal P ≤ EtaleLocal Q := by
  rintro _ _ _ ⟨U, V, a, b, h, ha, hb, w, hh⟩
  exact ⟨U, V, a, b, h, ha, hb, w, hPQ _ hh⟩

/-- `EtaleLocal P` respects isomorphisms of presheaves, for every `P`. -/
instance respectsIso (P : MorphismProperty Scheme.{u}) : (EtaleLocal P).RespectsIso :=
  .of_respects_arrow_iso _ fun f g e ⟨U, V, a, b, h, ha, hb, w, hh⟩ ↦
    ⟨U, V, a ≫ e.hom.left, b ≫ e.hom.right, h, ha.comp_iso (Arrow.leftFunc.mapIso e),
      (relative_respectsIso (F := yoneda) _).postcomp _ e.hom.right _ hb,
      by rw [Category.assoc, CategoryTheory.Arrow.w, reassoc_of% w], hh⟩

/-- The case `P = @Smooth` of `EtaleLocal.respectsIso`, which instance search does not find: it
would have to assign `@Smooth` to a variable of type `MorphismProperty Scheme`. -/
instance respectsIso_smooth : (EtaleLocal @Smooth.{u}).RespectsIso :=
  respectsIso _

/-- A morphism of schemes with `P` has `P` étale locally, as a morphism of algebraic spaces. -/
theorem yoneda_map {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : P f) : EtaleLocal P (yoneda.map f) :=
  ⟨X, Y, 𝟙 _, 𝟙 _, f, .of_isIso _, (EtaleAtlas.of_isIso _).etale, by simp, hf⟩

/-- An étale morphism from a scheme to an algebraic space, for instance an étale atlas, has étale
locally every property containing the identities of schemes. -/
theorem of_etale [P.ContainsIdentities] {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : MorphismProperty.presheaf @Etale b) : EtaleLocal P b :=
  ⟨V, V, 𝟙 _, b, 𝟙 V, .of_isIso _, hb, by simp, P.id_mem V⟩

/-- The identity of an algebraic space has étale locally every property containing the identities of
schemes. -/
theorem id [P.ContainsIdentities] (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    EtaleLocal P (𝟙 F) := by
  obtain ⟨U, a, ha⟩ := hF
  exact ⟨U, U, a, a, 𝟙 U, ha, ha.etale, by simp, P.id_mem U⟩

/-- Every morphism of algebraic spaces has the property `⊤` étale locally: it is covered by a
morphism of schemes. -/
theorem top (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) (f : F ⟶ G) :
    EtaleLocal ⊤ f := by
  obtain ⟨_, _, ha⟩ := hF
  obtain ⟨V, b, hb⟩ := hG
  obtain ⟨U, _, h, hp, w⟩ := ha.exists_commSq hb f
  exact ⟨U, V, _, b, h, hp, hb.etale, w, trivial⟩

section Square

variable [P.IsLocalAtSource Scheme.etalePrecoverage] [P.IsLocalAtTarget Scheme.etalePrecoverage]
  [P.RespectsRight @IsOpenImmersion]

/-- **Independence of the square** (Stacks, Lemma 67.22.1 (03MJ)). Let `P` be étale local on the
source and on the target and stable under postcomposition with open immersions. If `f` has `P` étale
locally, then for every commutative square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from
schemes, the morphism of schemes `h` has `P`. -/
@[stacks 03MJ]
theorem prop {f : F ⟶ G} (hf : EtaleLocal P f) {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : MorphismProperty.presheaf @Etale a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) : P h := by
  obtain ⟨U₁, V₁, a₁, b₁, h₁, ha₁, hb₁, w₁, hh₁⟩ := hf
  -- Compare the two squares on `k : U₁ ×_F U ⟶ V₁ ×_G V`.
  let r := ha₁.relativelyRepresentable.fst' a
  let s := ha₁.relativelyRepresentable.snd a
  let p := hb₁.rep.fst' b
  let q := hb₁.rep.snd b
  have hrs : yoneda.map r ≫ a₁ = yoneda.map s ≫ a := (ha₁.relativelyRepresentable.isPullback' a).w
  have : Etale s := ha₁.etale_snd a
  have : Surjective s := ha₁.surjective_snd a
  have : Etale r := ha.property a₁ _ r (ha₁.relativelyRepresentable.isPullback' a).flip
  have : Etale q := hb₁.property_snd b
  have : Etale p := hb.property b₁ _ p (hb₁.rep.isPullback' b).flip
  have hw : yoneda.map (r ≫ h₁) ≫ b₁ = yoneda.map (s ≫ h) ≫ b := by
    simp only [Functor.map_comp, Category.assoc, ← w₁, ← w, reassoc_of% hrs]
  let k := hb₁.rep.lift' (r ≫ h₁) (s ≫ h) hw
  have hk : P k := of_etale_commSq r p (hb₁.rep.lift'_fst _ _ _).symm hh₁
  exact of_etale_surjective_commSq s q (hb₁.rep.lift'_snd _ _ _).symm hk

/-- **Étale-local properties may be tested on any square** (Stacks, Lemma 67.22.1 (03MJ)). For `P`
étale local on the source and on the target and stable under postcomposition with open immersions, a
morphism `f : F ⟶ G` of algebraic spaces has `P` étale locally exactly when `P h` holds for every
square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from schemes. -/
@[stacks 03MJ]
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    EtaleLocal P f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → P h := by
  refine ⟨fun hf _ _ _ _ _ ha hb w ↦ hf.prop ha hb w, fun hf ↦ ?_⟩
  obtain ⟨_, _, ha⟩ := hF
  obtain ⟨V, b, hb⟩ := hG
  obtain ⟨U, p, h, hp, w⟩ := ha.exists_commSq hb f
  exact ⟨U, V, _, b, h, hp, hb.etale, w, hf _ _ _ hp.etale hb.etale w⟩

/-- **Étale-local properties may be tested on a single square whose left side is an étale atlas.**
For `P` étale local on the source and on the target and stable under postcomposition with open
immersions, and a square `a ≫ f = h ≫ b` with `a` an étale atlas and `b` étale, the morphism `f` has
`P` étale locally exactly when `h` has `P`. For instance, a morphism `f` to a scheme has `P` étale
locally exactly when its composite with an étale atlas has `P`. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    EtaleLocal P f ↔ P h :=
  ⟨fun hf ↦ hf.prop ha.etale hb w, fun hh ↦ ⟨U, V, a, b, h, ha, hb, w, hh⟩⟩

/-- A morphism has `Q ⊓ P` étale locally exactly when it has both `Q` and `P` étale locally, for `P`
étale local on the source and on the target and stable under postcomposition with open
immersions. -/
theorem inf_iff {f : F ⟶ G} : EtaleLocal (Q ⊓ P) f ↔ EtaleLocal Q f ∧ EtaleLocal P f :=
  ⟨fun hf ↦ ⟨mono inf_le_left _ hf, mono inf_le_right _ hf⟩,
    fun ⟨⟨U, V, a, b, h, ha, hb, w, hh⟩, hP⟩ ↦
      ⟨U, V, a, b, h, ha, hb, w, hh, hP.prop ha.etale hb w⟩⟩

/-- **Agreement with schemes.** For `P` étale local on the source and on the target and stable under
postcomposition with open immersions, a morphism of schemes has `P` étale locally, as a morphism of
algebraic spaces, exactly when it has `P`. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} : EtaleLocal P (yoneda.map f) ↔ P f :=
  ⟨fun hf ↦ hf.prop (EtaleAtlas.of_isIso (𝟙 _)).etale (EtaleAtlas.of_isIso (𝟙 _)).etale (by simp),
    yoneda_map⟩

omit [P.RespectsRight @IsOpenImmersion] in
/-- **Locality on the source.** Let `P` be étale local on the source and on the target, and let
`a : h_U ⟶ F` be an étale atlas. Then `f : F ⟶ G` has `P` étale locally exactly when `a ≫ f`
does. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : EtaleLocal P f ↔ EtaleLocal P (a ≫ f) := by
  refine ⟨fun ⟨U₁, V, a₁, b, h, ha₁, hb, w, hh⟩ ↦ ?_, fun ⟨U₁, V, a₁, b, h, ha₁, hb, w, hh⟩ ↦ ?_⟩
  · -- The chart `U₁ ×_F U ⟶ U₁ ⟶ V` of `a ≫ f`.
    let hr := ha₁.relativelyRepresentable
    have : Etale (hr.snd a) := ha₁.etale_snd a
    have : Surjective (hr.snd a) := ha₁.surjective_snd a
    have : Etale (hr.fst' a) := ha.etale.property a₁ _ _ (hr.isPullback' a).flip
    exact ⟨_, V, yoneda.map (hr.snd a), b, hr.fst' a ≫ h,
      (etaleAtlas_yoneda_map_iff _).2 ⟨‹_›, ‹_›⟩,
      hb, by simp [← w, ← (hr.isPullback' a).w_assoc],
      of_etale_commSq (hr.fst' a) (𝟙 V) (by simp) hh⟩
  · obtain ⟨p, rfl⟩ := yoneda.map_surjective a₁
    obtain ⟨_, _⟩ := (etaleAtlas_yoneda_map_iff p).1 ha₁
    exact ⟨U₁, V, _, b, h, ha.yoneda_map_comp p, hb, by rw [Category.assoc, w], hh⟩

/-- **Cancellation.** Let `P` be étale local on the source and on the target and stable under
postcomposition with open immersions, and suppose that a morphism `h` of schemes has `P` whenever
`h ≫ k` has `P` and `k` has `Q`. Then `f : F ⟶ G` has `P` étale locally whenever `f ≫ g` has `P`
étale locally and `g` has `Q` étale locally. -/
theorem of_comp [P.HasOfPostcompProperty Q]
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) {f : F ⟶ G} {g : G ⟶ H}
    (hfg : EtaleLocal P (f ≫ g)) (hg : EtaleLocal Q g) : EtaleLocal P f := by
  obtain ⟨_, _, ha₀⟩ := hF
  obtain ⟨V, W, b, c, k, hb, hc, wg, hk⟩ := hg
  obtain ⟨U, p, h, ha, wf⟩ := ha₀.exists_commSq hb f
  refine ⟨U, V, _, b, h, ha, hb.etale, wf, P.of_postcomp h k hk (hfg.prop ha.etale hc ?_)⟩
  rw [← Category.assoc, wf, Category.assoc, wg, Functor.map_comp, Category.assoc]

end Square

/-- **Cancellation of every morphism.** Let `P` be étale local on the source, and suppose that a
morphism `h` of schemes has `P` whenever `h ≫ k` has `P`, for every `k`. Then `f : F ⟶ G` has `P`
étale locally whenever `f ≫ g` does, for every morphism `g`. Only `G` needs an étale atlas. -/
theorem of_comp_top [P.IsLocalAtSource Scheme.etalePrecoverage] [P.HasOfPostcompProperty ⊤]
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} {g : G ⟶ H}
    (hfg : EtaleLocal P (f ≫ g)) : EtaleLocal P f := by
  obtain ⟨U, W, a, c, h, ha, hc, w, hh⟩ := hfg
  obtain ⟨V, b, hb⟩ := hG
  -- Over `V`, the atlas `U` of `F` becomes `p : U ×_G V ⟶ U`, with the projection `k` to `V`.
  let hr := hb.relativelyRepresentable
  let p := hr.snd (a ≫ f)
  let k := hr.fst' (a ≫ f)
  have : Etale p := hb.etale_snd _
  have : Surjective p := hb.surjective_snd _
  have w' : yoneda.map k ≫ b = yoneda.map p ≫ a ≫ f := (hr.isPullback' (a ≫ f)).w
  -- `p ≫ h` is a chart of `f ≫ g`. It factors through `l : U ×_G V ⟶ W ×_H V`, a chart of `f`.
  have hu : P (p ≫ h) := respectsLeft_etale_of_isLocalAtSource.precomp p ‹_› h hh
  let l := hc.rep.lift' (p ≫ h) k (by
    rw [Functor.map_comp, Category.assoc, ← w, reassoc_of% w'])
  have hl : l ≫ hc.rep.fst' (b ≫ g) = p ≫ h := hc.rep.lift'_fst _ _ _
  have : Etale (hc.rep.snd (b ≫ g)) := hc.property_snd _
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have := relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  refine ⟨_, _, _, yoneda.map (hc.rep.snd (b ≫ g)) ≫ b, l, ha.yoneda_map_comp p,
    comp_mem _ _ _ (relative_map ‹Etale (hc.rep.snd (b ≫ g))›) hb.etale, ?_,
    P.of_postcomp (W' := ⊤) l (hc.rep.fst' (b ≫ g)) trivial (hl ▸ hu)⟩
  rw [Category.assoc, ← w', ← Functor.map_comp_assoc, hc.rep.lift'_snd]

/-- **Composition.** For `P` étale local on the source and on the target and stable under
composition, the morphisms with `P` étale locally are stable under composition: charts
`h₁ : U₁ ⟶ V₁` of `f` and `k : V ⟶ W` of `g` give the chart `U₁ ×_G V ⟶ V₁ ×_G V ⟶ V ⟶ W` of
`f ≫ g`. -/
theorem comp [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.IsStableUnderComposition] {f : F ⟶ G}
    {g : G ⟶ H} (hf : EtaleLocal P f) (hg : EtaleLocal P g) : EtaleLocal P (f ≫ g) := by
  obtain ⟨U₁, V₁, a₁, b₁, h₁, ha₁, hb₁, w₁, hh₁⟩ := hf
  obtain ⟨V, W, b, c, k, hb, hc, w, hk⟩ := hg
  let p := hb.relativelyRepresentable.fst' b₁
  let q := hb.relativelyRepresentable.snd b₁
  have hpq : yoneda.map p ≫ b = yoneda.map q ≫ b₁ := (hb.relativelyRepresentable.isPullback' b₁).w
  have : Etale q := hb.etale_snd b₁
  have : Surjective q := hb.surjective_snd b₁
  have : Etale p := hb₁.property b _ p (hb.relativelyRepresentable.isPullback' b₁).flip
  have hsnd : P (pullback.snd h₁ q) :=
    of_etale_commSq (pullback.fst h₁ q) q pullback.condition hh₁
  have hpk : P (p ≫ k) := respectsLeft_etale_of_isLocalAtSource.precomp p ‹_› k hk
  refine ⟨_, W, _, c, pullback.snd h₁ q ≫ p ≫ k, ha₁.yoneda_map_comp (pullback.fst h₁ q), hc, ?_,
    P.comp_mem _ _ hsnd hpk⟩
  have hsq : yoneda.map (pullback.fst h₁ q) ≫ yoneda.map h₁ =
      yoneda.map (pullback.snd h₁ q) ≫ yoneda.map q := by
    rw [← Functor.map_comp, pullback.condition, Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% w₁, reassoc_of% hsq,
    ← reassoc_of% hpq, w]

/-- For `P` étale local on the source and on the target and stable under composition, `EtaleLocal P`
is stable under composition. -/
instance isStableUnderComposition [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.IsStableUnderComposition] :
    (EtaleLocal P).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- **Base change.** Let `P` be stable under base change. For a cartesian square of presheaves on
schemes with `f : F ⟶ H` having `P` étale locally and `g : G ⟶ H` from an algebraic space, the base
change `E ⟶ G` of `f` has `P` étale locally: the base change of the chart `U ⟶ V` of `f` along an
étale atlas `W` of `G` is `U ×_H W ⟶ V ×_H W`. -/
theorem of_isPullback [P.IsStableUnderBaseChange] {E : SchemePresheaf.{u}} {fst : E ⟶ F}
    {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H} (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : EtaleLocal P f) :
    EtaleLocal P snd := by
  obtain ⟨U, V, a, b, h, ha, hb, w, hh⟩ := hf
  obtain ⟨W, c, hc⟩ := hG
  let p := hb.rep.fst' (c ≫ g)
  let q := hb.rep.snd (c ≫ g)
  have : Etale q := hb.property_snd (c ≫ g)
  -- `U ×_V (V ×_H W)` represents `U ×_H W`.
  have hUW : IsPullback (yoneda.map (pullback.fst h p))
      (yoneda.map (pullback.snd h p) ≫ yoneda.map q) (a ≫ f) (c ≫ g) :=
    w ▸ (((IsPullback.of_hasPullback h p).map yoneda).flip.paste_horiz
      (hb.rep.isPullback' (c ≫ g)).flip).flip
  refine ⟨_, _, _, yoneda.map q ≫ c, pullback.snd h p,
    (ha.pullback_lift hc hUW).comp_iso sq.isoPullback.symm, ?_, by simp, P.pullback_snd _ _ hh⟩
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  exact (relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem _ _
    (relative_map ‹Etale q›) hc.etale

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` has `P` étale locally, so has the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd [P.IsStableUnderBaseChange] {f : F ⟶ H} (hf : EtaleLocal P f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    EtaleLocal P (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- For `P` stable under base change, a morphism to an algebraic space has `P` étale locally exactly
when all its base changes to schemes have `P` étale locally. -/
theorem iff_forall_pullback_snd [P.IsStableUnderBaseChange]
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    EtaleLocal P f ↔
      ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), EtaleLocal P (pullback.snd f t) := by
  refine ⟨fun hf T t ↦ hf.pullback_snd ⟨T, 𝟙 _, .of_isIso _⟩ t, fun h ↦ ?_⟩
  -- A chart of the base change to an étale atlas of `G` is a chart of `f`.
  obtain ⟨V, b, hb⟩ := hG
  obtain ⟨U, W, a, c, k, ha, hc, w, hk⟩ := h b
  -- Instance search does not recover this parent of the `IsMultiplicative` instance.
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  exact ⟨U, W, a ≫ pullback.fst f b, c ≫ b, k,
    ha.comp_of_isPullback hb.etale hb.surjective (IsPullback.of_hasPullback f b).flip,
    (relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem _ _ hc hb.etale,
    by rw [Category.assoc, pullback.condition, reassoc_of% w], hk⟩

/-- **Locality on the target.** Let `P` be stable under base change, and let `b : h_V ⟶ G` be an
étale atlas. Then `f : F ⟶ G` has `P` étale locally exactly when its base change along `b` does. -/
theorem iff_pullback_snd_of_etaleAtlas [P.IsStableUnderBaseChange] {f : F ⟶ G} {V : Scheme.{u}}
    {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) :
    EtaleLocal P f ↔ EtaleLocal P (pullback.snd f b) := by
  refine ⟨fun hf ↦ hf.pullback_snd ⟨V, 𝟙 _, .of_isIso _⟩ b,
    fun ⟨U, W, a, c, h, ha, hc, w, hh⟩ ↦ ⟨U, W, a ≫ pullback.fst f b, c ≫ b, h, ha.comp ?_ ?_, ?_,
      by rw [Category.assoc, pullback.condition, reassoc_of% w], hh⟩⟩
  · exact (relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f b).flip hb.etale
  · exact (relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback f b).flip hb.surjective
  · -- Instance search does not recover this parent of the `IsMultiplicative` instance.
    have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
    exact (relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})).comp_mem _ _ hc
      hb.etale

/-- A morphism representable by schemes with `P`, with target an algebraic space, has `P` étale
locally. -/
theorem of_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : MorphismProperty.presheaf P f) : EtaleLocal P f := by
  obtain ⟨V, b, hb⟩ := hG
  have sq := hf.rep.isPullback b
  exact ⟨_, V, hf.rep.fst b, b, hf.rep.snd b,
    ⟨(relative_isStableUnderBaseChange _).of_isPullback sq.flip hb.etale,
      (relative_isStableUnderBaseChange _).of_isPullback sq.flip hb.surjective⟩,
    hb.etale, sq.w, hf.property_snd b⟩

/-- **Agreement on representable morphisms** (the last clause of Stacks, Lemma 67.22.1 (03MJ)). Let
`P` be étale local on the source and on the target, stable under base change and under
postcomposition with open immersions. A morphism `f` to an algebraic space which is representable
by schemes has `P` étale locally exactly when its base changes to schemes have `P`. -/
theorem iff_presheaf [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion]
    [P.IsStableUnderBaseChange] (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b)
    {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    EtaleLocal P f ↔ MorphismProperty.presheaf P f :=
  ⟨fun h ↦ relative_of_snd hf fun T g ↦
      yoneda_map_iff.1 (h.of_isPullback (hf.isPullback g) ⟨T, 𝟙 _, .of_isIso _⟩),
    of_presheaf hG⟩

end EtaleLocal

namespace AlgSpace

variable (P : MorphismProperty Scheme.{u})

/-- Morphisms of algebraic spaces with `P` étale locally are stable under base change. -/
instance etaleLocal_isStableUnderBaseChange [P.IsStableUnderBaseChange] :
    ((EtaleLocal P).inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf :=
    EtaleLocal.of_isPullback (sq.map toPresheaf)
      (IsAlgebraicSpace.exists_etaleAtlas (ObjectProperty.FullSubcategory.property _)) hf

/-- Morphisms of algebraic spaces with `P` étale locally are stable under composition and contain
the identities. -/
instance etaleLocal_isMultiplicative [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.IsMultiplicative] :
    ((EtaleLocal P).inverseImage toPresheaf.{u}).IsMultiplicative where
  id_mem F := EtaleLocal.id F.property.exists_etaleAtlas

/-- If `P` is étale local on the source and cancels against every morphism of schemes, then having
`P` étale locally cancels against every morphism of algebraic spaces. -/
instance etaleLocal_hasOfPostcompProperty_top [P.IsLocalAtSource Scheme.etalePrecoverage]
    [P.HasOfPostcompProperty ⊤] :
    ((EtaleLocal P).inverseImage toPresheaf.{u}).HasOfPostcompProperty ⊤ where
  of_postcomp {_ G _} _ _ _ hfg := EtaleLocal.of_comp_top G.property.exists_etaleAtlas hfg

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
