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

A property `P` of morphisms of schemes extends to morphisms of algebraic spaces through étale
charts. A morphism `f : F ⟶ G` of algebraic spaces has `Spaces.EtaleLocal P` if there is a
commutative square
```
  h_U --h_h--> h_V
   |            |
   a            b
   v            v
   F ----f----> G
```
with `a` an étale atlas, `b` representable by étale morphisms of schemes and `P h` (Stacks,
Definition 67.22.2 (04RD), in the form of Lemma 67.22.1 (03MJ) (2)). Note that `b` need not be
surjective. This is how smooth, flat or étale morphisms of algebraic spaces, and the smooth
atlases of algebraic stacks, are defined.

Stability under base change needs only that `P` is: the square pulled back along an étale atlas
of the new base has as top arrow a base change of `h`. Stability under composition needs that `P`
is stable under composition, under precomposition with étale morphisms and under base change along
étale morphisms.

When `P` is étale local on the source-and-target in the sense of Stacks, Definition 35.32.3 (04QZ),
which by Lemma 35.32.6 (04R2) holds when `P` is local at the source and at the target for
`Scheme.etalePrecoverage` and stable under postcomposition with open immersions, the property does
not depend on the square: `P h` holds for *every* such square once it holds for one. Hence
`EtaleLocal P` agrees with `P` on morphisms of schemes, and with `MorphismProperty.presheaf P` on
morphisms representable by schemes when `P` is moreover stable under base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal P`: the property of morphisms of algebraic spaces
  defined by `P` on étale charts.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.exists_etaleAtlas_commSq`: every morphism of
  algebraic spaces lifts to a morphism of schemes between étale atlases.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.baseChange`: for `P` stable under base change, the
  second projection `pullback.snd f g` of a fibre product of algebraic spaces has
  `EtaleLocal P` when `f` has.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.comp`: stability under composition.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_forall_square`: independence of the square.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.ofScheme_iff`: on morphisms of schemes,
  `EtaleLocal P` is `P`.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.iff_presheaf`: on morphisms representable by
  schemes, `EtaleLocal P` is `MorphismProperty.presheaf P`.

## References

* [Stacks Project, Lemma 35.32.6](https://stacks.math.columbia.edu/tag/04R2)
* [Stacks Project, Lemma 67.22.1](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Definition 67.22.2](https://stacks.math.columbia.edu/tag/04RD)

## Attribution

The definition and the statements are adapted from Moritz Firsching's
[Tau Ceti PR #42682](https://github.com/TauCetiProject/TauCeti/pull/42682) (file
`TauCeti/AlgebraicGeometry/AlgebraicSpace/MorphismProperty.lean` of the branch
`roadmap/isalgebraicspace-pullback-worker-60` of `mo271/TauCeti`, commit `198e214`).
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

namespace AlgSpace

/-- Over an étale atlas `b : h_V ⟶ G`, every morphism `f : F ⟶ G` of algebraic spaces lifts to a
morphism of schemes `h : U ⟶ V` from an étale atlas `a : h_U ⟶ F`: take an étale atlas of the
algebraic space `F ×_G h_V`. -/
theorem exists_etaleAtlas_over {F G : AlgSpace.{u}} (f : F ⟶ G) {V : Scheme.{u}}
    {b : yoneda.obj V ⟶ G.obj} (hb : EtaleAtlas b) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F.obj) (h : U ⟶ V),
      EtaleAtlas a ∧ a ≫ f.hom = yoneda.map h ≫ b := by
  obtain ⟨U, m, hm⟩ := (isAlgebraicSpace_pullback F.property (.yoneda_obj V) G.property.isSheaf
    G.property.representableDiagonal f.hom b).exists_etaleAtlas
  -- Mathlib's `relative_isStableUnderBaseChange` is a lemma rather than an instance.
  have := relative_isStableUnderBaseChange (F := yoneda) (@Etale.{u})
  have := relative_isStableUnderBaseChange (F := yoneda) (@Surjective.{u})
  refine ⟨U, m ≫ pullback.fst f.hom b, yoneda.preimage (m ≫ pullback.snd f.hom b),
    hm.comp (pullback_fst f.hom b hb.etale) (pullback_fst f.hom b hb.surjective), ?_⟩
  simp [pullback.condition]

/-- Every morphism `f : F ⟶ G` of algebraic spaces lifts to a morphism of schemes `h : U ⟶ V`
between étale atlases `a : h_U ⟶ F` and `b : h_V ⟶ G`. -/
theorem exists_etaleAtlas_commSq {F G : AlgSpace.{u}} (f : F ⟶ G) :
    ∃ (U V : Scheme.{u}) (a : yoneda.obj U ⟶ F.obj) (b : yoneda.obj V ⟶ G.obj) (h : U ⟶ V),
      EtaleAtlas a ∧ EtaleAtlas b ∧ a ≫ f.hom = yoneda.map h ≫ b := by
  obtain ⟨V, b, hb⟩ := G.property.exists_etaleAtlas
  obtain ⟨U, a, h, ha, w⟩ := exists_etaleAtlas_over f hb
  exact ⟨U, V, a, b, h, ha, hb, w⟩

end AlgSpace

/-- A property `P` of morphisms of schemes defines a property `EtaleLocal P` of morphisms of
algebraic spaces: `f : F ⟶ G` has it if there are an étale atlas `a : h_U ⟶ F`, a morphism
`b : h_V ⟶ G` representable by étale morphisms of schemes and a morphism of schemes `h : U ⟶ V`
with `P h` and `a ≫ f = h_h ≫ b` (Stacks, Definition 67.22.2 (04RD)). -/
@[stacks 04RD]
def EtaleLocal (P : MorphismProperty Scheme.{u}) : MorphismProperty AlgSpace.{u} :=
  fun F G f ↦
    ∃ (U V : Scheme.{u}) (a : yoneda.obj U ⟶ F.obj) (b : yoneda.obj V ⟶ G.obj) (h : U ⟶ V),
      EtaleAtlas a ∧ MorphismProperty.presheaf @Etale b ∧ a ≫ f.hom = yoneda.map h ≫ b ∧ P h

/-- Unfolds `EtaleLocal P f` to the existence of a square. -/
theorem etaleLocal_iff {P : MorphismProperty Scheme.{u}} {F G : AlgSpace.{u}} {f : F ⟶ G} :
    EtaleLocal P f ↔
      ∃ (U V : Scheme.{u}) (a : yoneda.obj U ⟶ F.obj) (b : yoneda.obj V ⟶ G.obj) (h : U ⟶ V),
        EtaleAtlas a ∧ MorphismProperty.presheaf @Etale b ∧ a ≫ f.hom = yoneda.map h ≫ b ∧ P h :=
  Iff.rfl

namespace EtaleLocal

variable {P : MorphismProperty Scheme.{u}}

/-- A square with an étale atlas `a`, a morphism `b` representable by étale morphisms and `P` on
the top arrow gives `EtaleLocal P`. -/
theorem of_commSq {F G : AlgSpace.{u}} {f : F ⟶ G} {U V : Scheme.{u}}
    {a : yoneda.obj U ⟶ F.obj} {b : yoneda.obj V ⟶ G.obj} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f.hom = yoneda.map h ≫ b) (hh : P h) :
    EtaleLocal P f :=
  etaleLocal_iff.2 ⟨U, V, a, b, h, ha, hb, w, hh⟩

/-- `EtaleLocal` is monotone in the property of morphisms of schemes. -/
theorem monotone : Monotone EtaleLocal.{u} := by
  intro P Q hPQ F G f hf
  obtain ⟨U, V, a, b, h, ha, hb, w, hh⟩ := etaleLocal_iff.1 hf
  exact of_commSq ha hb w (hPQ h hh)

/-- A morphism of schemes with `P` has `EtaleLocal P` as a morphism of algebraic spaces. -/
theorem ofScheme {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : P f) :
    EtaleLocal P (AlgSpace.ofScheme.map f) :=
  of_commSq (.of_isIso (𝟙 _)) (EtaleAtlas.of_isIso (𝟙 _)).etale
    ((Category.id_comp _).trans (Category.comp_id _).symm) hf

/-- A morphism of algebraic spaces whose base changes along morphisms from schemes have `P` has
`EtaleLocal P`: pull an étale atlas of the target back along it. -/
theorem of_presheaf {F G : AlgSpace.{u}} {f : F ⟶ G} (hf : MorphismProperty.presheaf P f.hom) :
    EtaleLocal P f := by
  obtain ⟨V, b, hb⟩ := G.property.exists_etaleAtlas
  exact of_commSq (hb.of_isPullback (hf.rep.isPullback b).flip) hb.etale (hf.rep.w b)
    (hf.property_snd b)

instance respectsIso (P : MorphismProperty Scheme.{u}) : (EtaleLocal P).RespectsIso :=
  .of_respects_arrow_iso _ fun f g e hf ↦ by
    obtain ⟨U, V, a, b, h, ha, hb, w, hh⟩ := etaleLocal_iff.1 hf
    have : IsIso e.hom.left.hom := inferInstanceAs (IsIso (AlgSpace.toPresheaf.map e.hom.left))
    have : IsIso e.hom.right.hom := inferInstanceAs (IsIso (AlgSpace.toPresheaf.map e.hom.right))
    refine of_commSq (ha.comp_iso (asIso e.hom.left.hom))
      ((relative_respectsIso _).postcomp _ e.hom.right.hom _ hb) ?_ hh
    have hw : e.hom.left.hom ≫ g.hom.hom = f.hom.hom ≫ e.hom.right.hom := by
      simpa only [ObjectProperty.FullSubcategory.comp_hom] using congrArg (·.hom) (Arrow.w e.hom)
    rw [Category.assoc, asIso_hom, hw, reassoc_of% w]

/-- The identity of an algebraic space has `EtaleLocal P` when identities of schemes have `P`:
take an étale atlas on both sides. -/
instance containsIdentities (P : MorphismProperty Scheme.{u}) [P.ContainsIdentities] :
    (EtaleLocal P).ContainsIdentities where
  id_mem F := by
    obtain ⟨U, a, ha⟩ := F.property.exists_etaleAtlas
    exact of_commSq ha ha.etale (by simp) (P.id_mem U)

section BaseChange

variable [P.IsStableUnderBaseChange]

/-- **Base change** (Stacks, Section 67.22): for `P` stable under base change, a base change in
`AlgSpace` of a morphism with `EtaleLocal P` has `EtaleLocal P`. The square of `f` pulled back
along an étale atlas `h_Z ⟶ G` has as top arrow a base change of the given one. -/
theorem of_isPullback {W F G H : AlgSpace.{u}} {fst : W ⟶ F} {snd : W ⟶ G} {f : F ⟶ H}
    {g : G ⟶ H} (hf : EtaleLocal P f) (sq : IsPullback fst snd f g) : EtaleLocal P snd := by
  obtain ⟨U, V, a, b, h, ha, hb, w, hh⟩ := etaleLocal_iff.1 hf
  obtain ⟨Z, c, hc⟩ := G.property.exists_etaleAtlas
  -- `V' = V ×_H Z` is a scheme, étale over `Z`, and `U ×_V V' = U ×_H Z`.
  let v₁ : hb.rep.pullback (c ≫ g.hom) ⟶ V := hb.rep.fst' (c ≫ g.hom)
  let v₂ : hb.rep.pullback (c ≫ g.hom) ⟶ Z := hb.rep.snd (c ≫ g.hom)
  have hv₂ : Etale v₂ := hb.property_snd (c ≫ g.hom)
  have sqU : IsPullback (yoneda.map (pullback.fst h v₁))
      (yoneda.map (pullback.snd h v₁ ≫ v₂)) (a ≫ f.hom) (c ≫ g.hom) := by
    have := ((IsPullback.of_hasPullback h v₁).map yoneda).paste_vert
      (hb.rep.isPullback' (c ≫ g.hom))
    rwa [← yoneda.map_comp, ← w] at this
  have sqP : IsPullback fst.hom snd.hom f.hom g.hom := sq.map AlgSpace.toPresheaf
  -- The relative étale morphisms are stable under composition; instance search does not see
  -- this through `MorphismProperty.presheaf`.
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  refine of_commSq ((ha.pullback_lift hc sqU).comp_iso sqP.isoPullback.symm)
    (comp_mem _ _ _ (relative_map hv₂) hc.etale) ?_ (P.pullback_snd h v₁ hh)
  simp

instance isStableUnderBaseChange (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    (EtaleLocal P).IsStableUnderBaseChange where
  of_isPullback sq hf := hf.of_isPullback sq

/-- **Base change** (Stacks, Section 67.22): for `P` stable under base change and `f : F ⟶ H`
with `EtaleLocal P`, the second projection of the fibre product of `f` and any `g : G ⟶ H` of
algebraic spaces has `EtaleLocal P`. -/
theorem baseChange {F G H : AlgSpace.{u}} {f : F ⟶ H} (hf : EtaleLocal P f) (g : G ⟶ H) :
    EtaleLocal P (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g)

end BaseChange

/-- **Composition.** If `P` is stable under composition, under precomposition with étale
morphisms and under base change along étale morphisms, then `EtaleLocal P` is stable under
composition. For `P` local at the source and at the target for `Scheme.etalePrecoverage`, the
last two hypotheses are `MorphismProperty.respectsLeft_etale_of_isLocalAtSource` and
`MorphismProperty.isStableUnderBaseChangeAgainst_etale_of_isLocalAtTarget`. -/
theorem comp [P.IsStableUnderComposition] [P.RespectsLeft @Etale]
    [P.IsStableUnderBaseChangeAgainst @Etale] {F G H : AlgSpace.{u}} {f : F ⟶ G} {g : G ⟶ H}
    (hf : EtaleLocal P f) (hg : EtaleLocal P g) : EtaleLocal P (f ≫ g) := by
  obtain ⟨U, V, a, b, h₁, ha, hb, w₁, hh₁⟩ := etaleLocal_iff.1 hf
  obtain ⟨V', W, b', c, h₂, hb', hc, w₂, hh₂⟩ := etaleLocal_iff.1 hg
  -- Pull the first square back along the étale surjection `V' ×_G V ⟶ V`.
  let p₁ : hb'.relativelyRepresentable.pullback b ⟶ V' := hb'.relativelyRepresentable.fst' b
  let p₂ : hb'.relativelyRepresentable.pullback b ⟶ V := hb'.relativelyRepresentable.snd b
  have sqM : IsPullback (yoneda.map p₁) (yoneda.map p₂) b' b :=
    hb'.relativelyRepresentable.isPullback' b
  have hp₁ : Etale p₁ := hb.property b' _ _ sqM.flip
  have : Etale p₂ := hb'.etale_snd b
  have : Surjective p₂ := hb'.surjective_snd b
  have := IsStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong (P := P) (P' := @Etale) p₂
    ‹_›
  refine of_commSq (ha.yoneda_map_comp (pullback.fst h₁ p₂)) hc ?_
    (P.comp_mem _ (p₁ ≫ h₂) (P.pullback_snd h₁ p₂ hh₁) (RespectsLeft.precomp p₁ hp₁ h₂ hh₂))
  simp only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom, reassoc_of% w₁,
    Functor.map_comp, ← w₂, sqM.w_assoc]
  rw [← yoneda.map_comp_assoc, pullback.condition, yoneda.map_comp_assoc]

instance isStableUnderComposition (P : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition]
    [P.RespectsLeft @Etale] [P.IsStableUnderBaseChangeAgainst @Etale] :
    (EtaleLocal P).IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

instance isMultiplicative (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.RespectsLeft @Etale] [P.IsStableUnderBaseChangeAgainst @Etale] :
    (EtaleLocal P).IsMultiplicative where

section Comparison

variable [P.IsLocalAtSource Scheme.etalePrecoverage] [P.IsLocalAtTarget Scheme.etalePrecoverage]
  [P.RespectsRight @IsOpenImmersion]

/-- **Independence of the square** (Stacks, Lemma 67.22.1 (03MJ)). Let `P` be local at the source
and at the target for the étale precoverage and stable under postcomposition with open immersions.
If `f` has `EtaleLocal P`, then the top arrow `h` of every commutative square `a ≫ f = h_h ≫ b`
with `a` and `b` representable by étale morphisms has `P`. -/
@[stacks 03MJ]
theorem property_of_commSq {F G : AlgSpace.{u}} {f : F ⟶ G} (hf : EtaleLocal P f)
    {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F.obj} {b : yoneda.obj V ⟶ G.obj} {h : U ⟶ V}
    (ha : MorphismProperty.presheaf @Etale a) (hb : MorphismProperty.presheaf @Etale b)
    (w : a ≫ f.hom = yoneda.map h ≫ b) : P h := by
  obtain ⟨U₀, V₀, a₀, b₀, h₀, ha₀, hb₀, w₀, hh₀⟩ := etaleLocal_iff.1 hf
  -- Compare both squares with the square of the fibre products `U₀ ×_F U ⟶ V₀ ×_G V`.
  let v₁ : hb₀.rep.pullback b ⟶ V₀ := hb₀.rep.fst' b
  let v₂ : hb₀.rep.pullback b ⟶ V := hb₀.rep.snd b
  have sqV : IsPullback (yoneda.map v₁) (yoneda.map v₂) b₀ b := hb₀.rep.isPullback' b
  have : Etale v₁ := hb.property b₀ _ _ sqV.flip
  have : Etale v₂ := hb₀.property_snd b
  let u₁ : ha₀.relativelyRepresentable.pullback a ⟶ U₀ := ha₀.relativelyRepresentable.fst' a
  let u₂ : ha₀.relativelyRepresentable.pullback a ⟶ U := ha₀.relativelyRepresentable.snd a
  have sqU : IsPullback (yoneda.map u₁) (yoneda.map u₂) a₀ a :=
    ha₀.relativelyRepresentable.isPullback' a
  have : Etale u₁ := ha.property a₀ _ _ sqU.flip
  have : Etale u₂ := ha₀.etale_snd a
  have : Surjective u₂ := ha₀.surjective_snd a
  have hcompat : yoneda.map (u₁ ≫ h₀) ≫ b₀ = yoneda.map (u₂ ≫ h) ≫ b := by
    simp only [Functor.map_comp, Category.assoc, ← w₀, ← w, sqU.w_assoc]
  let k : ha₀.relativelyRepresentable.pullback a ⟶ hb₀.rep.pullback b :=
    yoneda.preimage (sqV.lift _ _ hcompat)
  have w₁ : u₁ ≫ h₀ = k ≫ v₁ := yoneda.map_injective (by simp [k])
  have w₂ : u₂ ≫ h = k ≫ v₂ := yoneda.map_injective (by simp [k])
  exact of_etale_surjective_commSq u₂ v₂ w₂ (of_etale_commSq u₁ v₁ w₁ hh₀)

/-- **Independence of the square** (Stacks, Lemma 67.22.1 (03MJ)). Let `P` be local at the source
and at the target for the étale precoverage and stable under postcomposition with open immersions.
Then `f` has `EtaleLocal P` if and only if the top arrow of every commutative square
`a ≫ f = h_h ≫ b` with `a` and `b` representable by étale morphisms has `P`. -/
@[stacks 03MJ]
theorem iff_forall_square {F G : AlgSpace.{u}} (f : F ⟶ G) :
    EtaleLocal P f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F.obj) (b : yoneda.obj V ⟶ G.obj) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f.hom = yoneda.map h ≫ b → P h := by
  refine ⟨fun hf _ _ a b h ha hb w ↦ hf.property_of_commSq ha hb w, fun H ↦ ?_⟩
  obtain ⟨U, V, a, b, h, ha, hb, w⟩ := AlgSpace.exists_etaleAtlas_commSq f
  exact of_commSq ha hb.etale w (H a b h ha.etale hb.etale w)

/-- For `P` local at the source and at the target for the étale precoverage and stable under
postcomposition with open immersions, a morphism of schemes has `EtaleLocal P` as a morphism of
algebraic spaces if and only if it has `P`. -/
@[simp]
theorem ofScheme_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleLocal P (AlgSpace.ofScheme.map f) ↔ P f :=
  ⟨fun hf ↦ hf.property_of_commSq (EtaleAtlas.of_isIso (𝟙 _)).etale
    (EtaleAtlas.of_isIso (𝟙 _)).etale ((Category.id_comp _).trans (Category.comp_id _).symm),
    ofScheme⟩

/-- For `P` local at the source and at the target for the étale precoverage, stable under
postcomposition with open immersions and stable under base change, a morphism of algebraic spaces
that is representable by schemes has `EtaleLocal P` if and only if its base changes along
morphisms from schemes have `P` (Stacks, Lemma 67.22.1 (03MJ)). -/
@[stacks 03MJ "the agreement with representable morphisms"]
theorem iff_presheaf [P.IsStableUnderBaseChange] {F G : AlgSpace.{u}} {f : F ⟶ G}
    (hr : yoneda.relativelyRepresentable f.hom) :
    EtaleLocal P f ↔ MorphismProperty.presheaf P f.hom := by
  refine ⟨fun hf ↦ relative_of_snd hr fun T y ↦ ?_, of_presheaf⟩
  -- The base change along `y` is the morphism of schemes `hr.snd y`, as a morphism of spaces.
  have sq : IsPullback (ObjectProperty.homMk (hr.fst y) : AlgSpace.ofScheme.obj _ ⟶ F)
      (AlgSpace.ofScheme.map (hr.snd y)) f (ObjectProperty.homMk y) :=
    .of_map_of_faithful AlgSpace.toPresheaf.{u} (hr.isPullback y :)
  exact (ofScheme_iff (hr.snd y)).1 (hf.of_isPullback sq)

end Comparison

end EtaleLocal

/-- An étale atlas, as a morphism of algebraic spaces, is étale. -/
theorem EtaleAtlas.etaleLocal_etale {U : Scheme.{u}} {F : AlgSpace.{u}}
    {f : AlgSpace.ofScheme.obj U ⟶ F} (hf : EtaleAtlas f.hom) : EtaleLocal @Etale f :=
  EtaleLocal.of_presheaf hf.etale

end TauCeti.AlgebraicGeometry.Spaces
