/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Total
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# The differentials of a group scheme are pulled back from the base

Let `f : G ⟶ S` be a group scheme with unit section `e : S ⟶ G`. Its module of invariant
differentials is `ω_{G/S} = e^* Ω_{G/S}`, a module on `S`. This file proves that the relative
differentials of `G` are pulled back from the base:
`f^* ω_{G/S} ≅ Ω_{G/S}`, with no condition on `f` or on `S`.

The proof is the usual one. Consider the morphisms `G ×_S G ⟶ G` given by `(x, y) ↦ x` and
`(x, y) ↦ y x`. Together with the projection `(x, y) ↦ y`, each of them is a cartesian square over
`f`; for the second this is the invertibility of `(x, y) ↦ (y x, y)`. Since relative differentials
commute with base change, the pullbacks of `Ω_{G/S}` along the two morphisms are both the
differentials of `G ×_S G` relative to `(x, y) ↦ y`. Restricting to `y ↦ (1, y)` gives the
isomorphism, since the two morphisms become `e ∘ f` and the identity of `G`.

In terms of points, over `y` the isomorphism is the differential of the left translation by `y`.
Accordingly it restricts to the identity along the unit section and is invariant under left
translations.

## Main definitions

* `TauCeti.GroupScheme.pullbackInvariantDifferentialsIso G`: the isomorphism
  `f^* ω_{G/S} ≅ Ω_{G/S}`.
* `TauCeti.GroupScheme.pullbackInvariantDifferentialsBundleIso G`: the same isomorphism of finite
  locally free sheaves, for `G` smooth over `S`.

## Main results

* `TauCeti.GroupScheme.pullback_one_map_pullbackInvariantDifferentialsIso_hom`: the pullback of
  the isomorphism along the unit section is the identity of `ω_{G/S}`.
* `TauCeti.GroupScheme.pullbackInvariantDifferentialsIso_hom_leftTranslation`: the isomorphism is
  invariant under left translation by an `S`-point of `G`.
* `TauCeti.GroupScheme.isZero_relativeDifferentials_iff_isZero_invariantDifferentials`: `Ω_{G/S}`
  vanishes if and only if `ω_{G/S}` does.

## References

* [The Stacks Project, Tag 047I](https://stacks.math.columbia.edu/tag/047I).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace CategoryTheory.CommSq

/-! ### The morphisms of differentials in the total category of modules -/

variable {X Y X' Y' X'' Y'' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}

/-- The morphism `(X, Ω_{X/Y}) ⟶ (X', Ω_{X'/Y'})` of the total category of modules given by a
commutative square from `X' ⟶ Y'` to `X ⟶ Y`. -/
def totalRelativeDifferentials {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    Modules.totalObj X f.relativeDifferentials ⟶ Modules.totalObj X' f'.relativeDifferentials :=
  Modules.totalHom g' sq.relativeDifferentialsPullbackHom

/-- The defining formula of `CommSq.totalRelativeDifferentials`. -/
lemma totalRelativeDifferentials_def {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    sq.totalRelativeDifferentials = Modules.totalHom g' sq.relativeDifferentialsPullbackHom :=
  (rfl)

/-- The morphism of schemes underlying `CommSq.totalRelativeDifferentials` is the upper side. -/
@[simp]
lemma totalRelativeDifferentials_base {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    sq.totalRelativeDifferentials.base = g'.op :=
  (rfl)

/-- `CommSq.totalRelativeDifferentials` depends only on the upper side of the square. -/
lemma totalRelativeDifferentials_congr {g₁' g₂' : X' ⟶ X} {g₁ g₂ : Y' ⟶ Y}
    (sq₁ : CommSq g₁' f' f g₁) (sq₂ : CommSq g₂' f' f g₂) (h : g₁' = g₂') :
    sq₁.totalRelativeDifferentials = sq₂.totalRelativeDifferentials := by
  rw [totalRelativeDifferentials_def, totalRelativeDifferentials_def,
    ← sq₁.relativeDifferentialsPullbackHom_congr sq₂ h, Modules.totalHom_congr]

/-- A square whose upper side is an identity gives the identity of `(X, Ω_{X/Y})`. -/
lemma totalRelativeDifferentials_eq_id {g' : X ⟶ X} {g : Y ⟶ Y} (sq : CommSq g' f f g)
    (h : g' = 𝟙 X) : sq.totalRelativeDifferentials = 𝟙 _ := by
  subst h
  rw [totalRelativeDifferentials_def, relativeDifferentialsPullbackHom_id, Modules.totalHom_id]

/-- `CommSq.totalRelativeDifferentials` is compatible with composition of squares. -/
@[reassoc]
lemma totalRelativeDifferentials_comp {g' : X' ⟶ X} {g : Y' ⟶ Y} {h' : X'' ⟶ X'} {h : Y'' ⟶ Y'}
    (sq₂ : CommSq g' f' f g) (sq₁ : CommSq h' f'' f' h) :
    sq₂.totalRelativeDifferentials ≫ sq₁.totalRelativeDifferentials =
      (sq₁.horiz_comp sq₂).totalRelativeDifferentials := by
  simp only [totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom]
  exact congrArg _ (relativeDifferentialsPullbackHom_comp sq₁ sq₂).symm

end CategoryTheory.CommSq

/-- For a cartesian square, `CommSq.totalRelativeDifferentials` can be cancelled on the left of two
composites with the same underlying morphism of schemes. -/
lemma CategoryTheory.IsPullback.totalRelativeDifferentials_cancel {X Y X' Y' Z : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y} (H : IsPullback g' f' f g)
    {K : Z.Modules} {a b : Modules.totalObj X' f'.relativeDifferentials ⟶ Modules.totalObj Z K}
    (hbase : a.base = b.base)
    (h : H.toCommSq.totalRelativeDifferentials ≫ a = H.toCommSq.totalRelativeDifferentials ≫ b) :
    a = b :=
  have := H.isIso_relativeDifferentialsPullbackHom
  Modules.totalHom_comp_cancel H.toCommSq.relativeDifferentialsPullbackHom hbase h

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S)

/-! ### Restriction to the unit section -/

/-- The unit section is a section of the structure morphism. -/
@[reassoc]
lemma one_left_comp_hom [MonObj G] : η[G].left ≫ G.hom = 𝟙 S :=
  Over.w η[G]

/-- The morphism `(G, Ω_{G/S}) ⟶ (S, ω_{G/S})` of the total category of modules given by
`invariantDifferentialsIso`: restriction of differentials to the unit section. -/
def totalToInvariantDifferentials [MonObj G] :
    Modules.totalObj G.left G.hom.relativeDifferentials ⟶
      Modules.totalObj S (invariantDifferentials G) :=
  Modules.totalHom η[G].left (invariantDifferentialsIso G).hom

/-- The defining formula of `totalToInvariantDifferentials`. -/
lemma totalToInvariantDifferentials_def [MonObj G] :
    totalToInvariantDifferentials G =
      Modules.totalHom η[G].left (invariantDifferentialsIso G).hom :=
  (rfl)

/-- The morphism of schemes underlying `totalToInvariantDifferentials` is the unit section. -/
@[simp]
lemma totalToInvariantDifferentials_base [MonObj G] :
    (totalToInvariantDifferentials G).base = η[G].left.op :=
  (rfl)

/-- Restriction to the unit section can be cancelled on the left of two composites with the same
underlying morphism of schemes. -/
lemma totalToInvariantDifferentials_cancel [MonObj G] {Z : Scheme.{u}} {K : Z.Modules}
    {a b : Modules.totalObj S (invariantDifferentials G) ⟶ Modules.totalObj Z K}
    (hbase : a.base = b.base)
    (h : totalToInvariantDifferentials G ≫ a = totalToInvariantDifferentials G ≫ b) : a = b :=
  Modules.totalHom_comp_cancel (invariantDifferentialsIso G).hom hbase h

/-- The projection `(x, y) ↦ x` is cartesian over `G ⟶ S`, relative to `(x, y) ↦ y`. -/
lemma isPullback_fst_left_snd_left :
    IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
  IsPullback.of_hasPullback G.hom G.hom

variable [GrpObj G]

/-- The morphism `(x, y) ↦ y x` is cartesian over `G ⟶ S`, relative to `(x, y) ↦ y`. -/
lemma isPullback_snd_mul_fst_left_snd_left :
    IsPullback (snd G G * fst G G).left (snd G G).left G.hom G.hom := by
  let t := leftTranslationProd (𝟙 G)
  have h₁ : t.hom ≫ fst G G = snd G G * fst G G := by simp [t]
  have h₂ : t.hom ≫ snd G G = snd G G := by simp [t]
  refine IsPullback.of_iso (isPullback_fst_left_snd_left G)
    ((Over.forget S).mapIso t.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [← h₁]
    simp [← Over.comp_left]
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, Iso.symm_hom, Over.forget_map,
      ← Over.comp_left, (Iso.inv_comp_eq t).mpr h₂.symm]

/-- The composite of `y ↦ (1, y)` with `(x, y) ↦ x` is the unit section after the structure
morphism. -/
lemma lift_one_id_left_comp_fst :
    (lift (1 : G ⟶ G) (𝟙 G)).left ≫ (fst G G).left = G.hom ≫ η[G].left := by
  rw [← Over.comp_left, lift_fst, Hom.one_def, Over.comp_left, Over.toUnit_left]

/-- The composite of `y ↦ (1, y)` with `(x, y) ↦ y x` is the identity. -/
lemma lift_one_id_left_comp_mul :
    (lift (1 : G ⟶ G) (𝟙 G)).left ≫ (snd G G * fst G G).left = 𝟙 G.left := by
  rw [← Over.comp_left, MonObj.comp_mul, lift_fst, lift_snd, _root_.mul_one, Over.id_left]

/-! ### The isomorphism -/

/-- The isomorphism between the pullbacks of `Ω_{G/S}` along `(x, y) ↦ x` and `(x, y) ↦ y x`: both
are the differentials of `G ×_S G` relative to `(x, y) ↦ y`. -/
private def shearIso :
    (Modules.pullback (fst G G).left).obj G.hom.relativeDifferentials ≅
      (Modules.pullback (snd G G * fst G G).left).obj G.hom.relativeDifferentials :=
  (isPullback_fst_left_snd_left G).relativeDifferentialsBaseChangeIso ≪≫
    (isPullback_snd_mul_fst_left_snd_left G).relativeDifferentialsBaseChangeIso.symm

/-- **The differentials of a group scheme are pulled back from the base.** For a group scheme
`f : G ⟶ S` with unit section `e`, the isomorphism `f^* e^* Ω_{G/S} ≅ Ω_{G/S}`. Over a point `y` of
`G` it is the differential of the left translation by `y`. -/
@[stacks 047I]
def pullbackInvariantDifferentialsIso :
    (Modules.pullback G.hom).obj (invariantDifferentials G) ≅ G.hom.relativeDifferentials :=
  (Modules.pullback G.hom).mapIso (invariantDifferentialsIso G).symm ≪≫
    (Modules.pullbackComp G.hom η[G].left).app _ ≪≫
      (Modules.pullbackCongr (lift_one_id_left_comp_fst G).symm).app _ ≪≫
        (Modules.pullbackComp (lift (1 : G ⟶ G) (𝟙 G)).left (fst G G).left).symm.app _ ≪≫
          (Modules.pullback (lift (1 : G ⟶ G) (𝟙 G)).left).mapIso (shearIso G) ≪≫
            (Modules.pullbackComp (lift (1 : G ⟶ G) (𝟙 G)).left
              (snd G G * fst G G).left).app _ ≪≫
              (Modules.pullbackCongr (lift_one_id_left_comp_mul G)).app _ ≪≫
                (Modules.pullbackId G.left).app _

/-- The morphism `(S, ω_{G/S}) ⟶ (G, Ω_{G/S})` of the total category of modules given by
`pullbackInvariantDifferentialsIso`. -/
def totalOfInvariantDifferentials :
    Modules.totalObj S (invariantDifferentials G) ⟶
      Modules.totalObj G.left G.hom.relativeDifferentials :=
  Modules.totalHom G.hom (pullbackInvariantDifferentialsIso G).hom

/-- The defining formula of `totalOfInvariantDifferentials`. -/
lemma totalOfInvariantDifferentials_def :
    totalOfInvariantDifferentials G =
      Modules.totalHom G.hom (pullbackInvariantDifferentialsIso G).hom :=
  (rfl)

/-- The morphism of schemes underlying `totalOfInvariantDifferentials` is the structure
morphism. -/
@[simp]
lemma totalOfInvariantDifferentials_base :
    (totalOfInvariantDifferentials G).base = G.hom.op :=
  (rfl)

/-- The characterization of `pullbackInvariantDifferentialsIso` used in all its properties: in the
total category of modules, restriction to `y ↦ (1, y)` is a retraction `τ` of the morphism given by
`(x, y) ↦ y x`, and the composite of `τ` with the morphism given by `(x, y) ↦ x` is the composite of
restriction to the unit section with `pullbackInvariantDifferentialsIso`. -/
lemma exists_totalOfInvariantDifferentials :
    ∃ τ : Modules.totalObj (G ⊗ G).left (snd G G).left.relativeDifferentials ⟶
        Modules.totalObj G.left G.hom.relativeDifferentials,
      τ.base = (lift (1 : G ⟶ G) (𝟙 G)).left.op ∧
      (isPullback_snd_mul_fst_left_snd_left G).toCommSq.totalRelativeDifferentials ≫ τ = 𝟙 _ ∧
      totalToInvariantDifferentials G ≫ totalOfInvariantDifferentials G =
        (isPullback_fst_left_snd_left G).toCommSq.totalRelativeDifferentials ≫ τ := by
  refine ⟨Modules.totalHom (lift (1 : G ⟶ G) (𝟙 G)).left
    ((Modules.pullback _).map
        (isPullback_snd_mul_fst_left_snd_left G).relativeDifferentialsBaseChangeIso.inv ≫
      (Modules.pullbackComp _ _).hom.app _ ≫
        (Modules.pullbackCongr (lift_one_id_left_comp_mul G)).hom.app _ ≫
          (Modules.pullbackId G.left).hom.app _), rfl, ?_, ?_⟩
  · rw [CommSq.totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom,
      ← (isPullback_snd_mul_fst_left_snd_left G).relativeDifferentialsBaseChangeIso_hom,
      ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
      Modules.totalHom_congr, Modules.totalHom_id]
  · rw [totalToInvariantDifferentials_def, totalOfInvariantDifferentials_def,
      CommSq.totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom,
      Modules.totalHom_comp_totalHom,
      ← (isPullback_fst_left_snd_left G).relativeDifferentialsBaseChangeIso_hom,
      ← Modules.totalHom_congr (lift_one_id_left_comp_fst G).symm]
    rw [pullbackInvariantDifferentialsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp [shearIso]

/-! ### Normalization and invariance -/

/-- In the total category of modules, `pullbackInvariantDifferentialsIso` is a section of the
restriction to the unit section. -/
@[reassoc (attr := simp)]
lemma totalOfInvariantDifferentials_comp_totalToInvariantDifferentials :
    totalOfInvariantDifferentials G ≫ totalToInvariantDifferentials G = 𝟙 _ := by
  obtain ⟨τ, hτ, hmul, hfst⟩ := exists_totalOfInvariantDifferentials G
  -- The square of `x ↦ (x, 1)`, over the unit section.
  have hι : CommSq (lift (𝟙 G) (1 : G ⟶ G)).left G.hom (snd G G).left η[G].left := ⟨by
    rw [← Over.comp_left, lift_snd, Hom.one_def, Over.comp_left, Over.toUnit_left]⟩
  have hιfst : (lift (𝟙 G) (1 : G ⟶ G)).left ≫ (fst G G).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  have hιmul : (lift (𝟙 G) (1 : G ⟶ G)).left ≫ (snd G G * fst G G).left = 𝟙 _ := by
    rw [← Over.comp_left, MonObj.comp_mul, lift_fst, lift_snd, _root_.one_mul, Over.id_left]
  have hone : η[G].left ≫ (lift (1 : G ⟶ G) (𝟙 G)).left =
      η[G].left ≫ (lift (𝟙 G) (1 : G ⟶ G)).left := by
    rw [← Over.comp_left, ← Over.comp_left, comp_lift, comp_lift, MonObj.comp_one, Category.comp_id,
      MonObj.one_eq_one]
  have key : τ ≫ totalToInvariantDifferentials G =
      hι.totalRelativeDifferentials ≫ totalToInvariantDifferentials G := by
    refine (isPullback_snd_mul_fst_left_snd_left G).totalRelativeDifferentials_cancel ?_ ?_
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hτ]
      exact congrArg Quiver.Hom.op hone
    · rw [reassoc_of% hmul, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_eq_id _ hιmul, Category.id_comp]
  refine totalToInvariantDifferentials_cancel G ?_ ?_
  · exact congrArg Quiver.Hom.op (one_left_comp_hom G)
  · rw [reassoc_of% hfst, key, CommSq.totalRelativeDifferentials_comp_assoc,
      CommSq.totalRelativeDifferentials_eq_id _ hιfst, Category.id_comp, Category.comp_id]

/-- The pullback of `f^* ω_{G/S} ≅ Ω_{G/S}` along the unit section `e`, a morphism
`e^* f^* ω_{G/S} ⟶ ω_{G/S}`, is the canonical identification. -/
theorem pullback_one_map_pullbackInvariantDifferentialsIso_hom :
    (Modules.pullback η[G].left).map (pullbackInvariantDifferentialsIso G).hom ≫
        (invariantDifferentialsIso G).hom =
      (Modules.pullbackCompIsoId (one_left_comp_hom G)).hom.app (invariantDifferentials G) := by
  have h := totalOfInvariantDifferentials_comp_totalToInvariantDifferentials G
  rw [totalToInvariantDifferentials_def, totalOfInvariantDifferentials_def,
    Modules.totalHom_comp_totalHom, ← Modules.totalHom_id,
    ← Modules.totalHom_congr (one_left_comp_hom G), Modules.totalHom_inj] at h
  rw [Modules.pullbackCompIsoId_hom_app]
  exact (Iso.hom_inv_id_app_assoc (Modules.pullbackComp η[G].left G.hom) _ _).symm.trans <| congrArg
    ((Modules.pullbackComp η[G].left G.hom).hom.app (invariantDifferentials G) ≫ ·) h

/-- The isomorphism `f^* ω_{G/S} ≅ Ω_{G/S}` is invariant under the left translation `t` by an
`S`-point of `G`: it is carried to itself by the pullback along `t` and the canonical morphism
`t^* Ω_{G/S} ⟶ Ω_{G/S}`. -/
theorem pullbackInvariantDifferentialsIso_hom_leftTranslation (x : 𝟙_ (Over S) ⟶ G) :
    (Modules.pullback (leftTranslation x).hom.left).map (pullbackInvariantDifferentialsIso G).hom ≫
        (CommSq.mk ((Over.w (leftTranslation x).hom).trans (Category.comp_id _).symm) :
          CommSq (leftTranslation x).hom.left G.hom G.hom (𝟙 S)).relativeDifferentialsPullbackHom =
      (Modules.pullbackComp (leftTranslation x).hom.left G.hom).hom.app _ ≫
        (Modules.pullbackCongr (Over.w (leftTranslation x).hom)).hom.app _ ≫
          (pullbackInvariantDifferentialsIso G).hom := by
  set t := (leftTranslation x).hom with ht
  have sqt : CommSq t.left G.hom G.hom (𝟙 S) := ⟨(Over.w t).trans (Category.comp_id _).symm⟩
  obtain ⟨τ, hτ, hmul, hfst⟩ := exists_totalOfInvariantDifferentials G
  -- The square of `(z, y) ↦ (z, x y)`, over the translation of `y`.
  have sqQ : CommSq (G ◁ t).left (snd G G).left (snd G G).left t.left := ⟨by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]⟩
  have hQfst : (G ◁ t).left ≫ (fst G G).left = (fst G G).left := by
    rw [← Over.comp_left, whiskerLeft_fst]
  have hQmul : (G ◁ t).left ≫ (snd G G * fst G G).left = (snd G G * fst G G).left ≫ t.left := by
    rw [← Over.comp_left, ← Over.comp_left, MonObj.comp_mul, whiskerLeft_fst, whiskerLeft_snd, ht]
    rw [comp_leftTranslation_hom, comp_leftTranslation_hom, ← _root_.mul_assoc]
  have hbase : t.left ≫ (lift (1 : G ⟶ G) (𝟙 G)).left =
      (lift (1 : G ⟶ G) (𝟙 G)).left ≫ (G ◁ t).left := by
    rw [← Over.comp_left, ← Over.comp_left, comp_lift, lift_whiskerLeft, MonObj.comp_one,
      Category.comp_id, Category.id_comp]
  have key : τ ≫ sqt.totalRelativeDifferentials = sqQ.totalRelativeDifferentials ≫ τ := by
    refine (isPullback_snd_mul_fst_left_snd_left G).totalRelativeDifferentials_cancel ?_ ?_
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base, hτ]
      exact congrArg Quiver.Hom.op hbase
    · rw [reassoc_of% hmul, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_congr
          (sqQ.horiz_comp (isPullback_snd_mul_fst_left_snd_left G).toCommSq)
          ((isPullback_snd_mul_fst_left_snd_left G).toCommSq.horiz_comp sqt) hQmul,
        ← CommSq.totalRelativeDifferentials_comp_assoc sqt
          (isPullback_snd_mul_fst_left_snd_left G).toCommSq, hmul, Category.comp_id]
  have main : totalOfInvariantDifferentials G ≫ sqt.totalRelativeDifferentials =
      totalOfInvariantDifferentials G := by
    refine totalToInvariantDifferentials_cancel G ?_ ?_
    · exact congrArg Quiver.Hom.op (Over.w t)
    · rw [reassoc_of% hfst, key, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_congr _ (isPullback_fst_left_snd_left G).toCommSq hQfst,
        hfst]
  rw [totalOfInvariantDifferentials_def, CommSq.totalRelativeDifferentials_def,
    Modules.totalHom_comp_totalHom, ← Modules.totalHom_congr (Over.w t), Modules.totalHom_inj]
    at main
  rw [← main, Iso.hom_inv_id_app_assoc]

/-- The relative differentials of a group scheme vanish if and only if its module of invariant
differentials does. -/
theorem isZero_relativeDifferentials_iff_isZero_invariantDifferentials :
    IsZero G.hom.relativeDifferentials ↔ IsZero (invariantDifferentials G) :=
  ⟨isZero_invariantDifferentials_of_isZero_relativeDifferentials G,
    fun h ↦ ((Modules.pullback G.hom).map_isZero h).of_iso
      (pullbackInvariantDifferentialsIso G).symm⟩

/-- For a smooth group scheme `f : G ⟶ S`, the isomorphism `f^* ω_{G/S} ≅ Ω_{G/S}` of finite locally
free sheaves on `G`. -/
def pullbackInvariantDifferentialsBundleIso [Smooth G.hom] :
    (FiniteLocallyFreeSheaf.pullback G.hom).obj (invariantDifferentialsBundle G) ≅
      G.hom.relativeDifferentialsBundle :=
  ObjectProperty.isoMk _ (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg (Modules.pullback G.hom).obj (invariantDifferentialsBundle_obj G))) ≪≫
    pullbackInvariantDifferentialsIso G ≪≫ eqToIso G.hom.relativeDifferentialsBundle_obj.symm)

/-- The underlying morphism of `pullbackInvariantDifferentialsBundleIso G` is
`pullbackInvariantDifferentialsIso G`, up to the identification of the underlying sheaves. -/
lemma pullbackInvariantDifferentialsBundleIso_hom_hom [Smooth G.hom] :
    (pullbackInvariantDifferentialsBundleIso G).hom.hom =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
          (congrArg (Modules.pullback G.hom).obj (invariantDifferentialsBundle_obj G))) ≫
        (pullbackInvariantDifferentialsIso G).hom ≫
          eqToHom G.hom.relativeDifferentialsBundle_obj.symm :=
  (rfl)

end TauCeti.GroupScheme
