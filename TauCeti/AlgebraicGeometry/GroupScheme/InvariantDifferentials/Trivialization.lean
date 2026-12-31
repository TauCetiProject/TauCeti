/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Total
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Action

/-!
# The differentials of a group scheme are pulled back from the base

Let `f : G ⟶ S` be a group scheme with unit section `e : S ⟶ G`. Its module of invariant
differentials is `ω_{G/S} = e^* Ω_{G/S}`, a module on `S`. This file proves that the relative
differentials of `G` are pulled back from the base:
`f^* ω_{G/S} ≅ Ω_{G/S}`, with no condition on `f` or on `S`.

The proof is the usual one. Consider the morphisms `G ×_S G ⟶ G` given by `(y, x) ↦ x` and
`(y, x) ↦ y x`. Together with the projection `(y, x) ↦ y`, each of them is a cartesian square over
`f`; for the second this is the invertibility of `(y, x) ↦ (y, y x)`. Since relative differentials
commute with base change, the pullbacks of `Ω_{G/S}` along the two morphisms are both the
differentials of `G ×_S G` relative to `(y, x) ↦ y`. Restricting to `y ↦ (y, 1)` gives the
isomorphism, since the two morphisms become `e ∘ f` and the identity of `G`.

In terms of points, over `y` the isomorphism is the differential of the left translation by `y`.
Accordingly it restricts to the identity along the unit section and is invariant under left
translations.

## Main definitions

* `TauCeti.GroupScheme.pullbackInvariantDifferentialsIso G`: the isomorphism
  `f^* ω_{G/S} ≅ Ω_{G/S}`.
* `TauCeti.GroupScheme.pullbackInvariantDifferentialsBundleIso G`: the same isomorphism of finite
  locally free sheaves, for `G` smooth over `S`.
* `TauCeti.GroupScheme.relativeDifferentialsBundleIsoFree G hn`: over the spectrum of a local ring,
  `Ω_{G/S}` is free for `G` smooth over `S`.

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

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S)

/-! ### Restriction to the unit section -/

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
    (totalToInvariantDifferentials G).base = η[G].left.op := by
  rw [totalToInvariantDifferentials_def, Modules.totalHom_base]

/-- Restriction to the unit section can be cancelled on the left of two composites with the same
underlying morphism of schemes. -/
lemma totalToInvariantDifferentials_cancel [MonObj G] {Z : Scheme.{u}} {K : Z.Modules}
    {a b : Modules.totalObj S (invariantDifferentials G) ⟶ Modules.totalObj Z K}
    (hbase : a.base = b.base)
    (h : totalToInvariantDifferentials G ≫ a = totalToInvariantDifferentials G ≫ b) : a = b :=
  Modules.totalHom_comp_cancel (invariantDifferentialsIso G).hom hbase h

variable [GrpObj G]

/-- The multiplication `(y, x) ↦ y x` is cartesian over `G ⟶ S`, relative to `(y, x) ↦ y`: this is
`Over.isPullback_smul_left` for the action of `G` on itself. -/
private lemma isPullback_mul_left : IsPullback μ[G].left (fst G G).left G.hom G.hom :=
  letI := ModObj.regular G
  Over.isPullback_smul_left G G

/-- The composite of `y ↦ (y, 1)` with `(y, x) ↦ x` is the unit section after the structure
morphism. -/
private lemma lift_id_one_left_comp_snd :
    (lift (𝟙 G) (1 : G ⟶ G)).left ≫ (snd G G).left = G.hom ≫ η[G].left := by
  rw [← Over.comp_left, lift_snd, Hom.one_def, Over.comp_left, Over.toUnit_left]

/-- The composite of `y ↦ (y, 1)` with `(y, x) ↦ y x` is the identity. -/
private lemma lift_id_one_left_comp_mul :
    (lift (𝟙 G) (1 : G ⟶ G)).left ≫ μ[G].left = 𝟙 G.left := by
  rw [← Over.comp_left, ← Hom.mul_def, _root_.mul_one, Over.id_left]

/-! ### The isomorphism -/

/-- The isomorphism between the pullbacks of `Ω_{G/S}` along `(y, x) ↦ x` and `(y, x) ↦ y x`: both
are the differentials of `G ×_S G` relative to `(y, x) ↦ y`. -/
private def shearIso :
    (Modules.pullback (snd G G).left).obj G.hom.relativeDifferentials ≅
      (Modules.pullback μ[G].left).obj G.hom.relativeDifferentials :=
  (Over.isPullback_snd_left_fst_left G G).relativeDifferentialsBaseChangeIso ≪≫
    (isPullback_mul_left G).relativeDifferentialsBaseChangeIso.symm

/-- **The differentials of a group scheme are pulled back from the base.** For a group scheme
`f : G ⟶ S` with unit section `e`, the isomorphism `f^* e^* Ω_{G/S} ≅ Ω_{G/S}`. Over a point `y` of
`G` it is the differential of the left translation by `y`. -/
@[stacks 047I]
def pullbackInvariantDifferentialsIso :
    (Modules.pullback G.hom).obj (invariantDifferentials G) ≅ G.hom.relativeDifferentials :=
  (Modules.pullback G.hom).mapIso (invariantDifferentialsIso G).symm ≪≫
    (Modules.pullbackComp G.hom η[G].left).app _ ≪≫
      (Modules.pullbackCongr (lift_id_one_left_comp_snd G).symm).app _ ≪≫
        (Modules.pullbackComp (lift (𝟙 G) (1 : G ⟶ G)).left (snd G G).left).symm.app _ ≪≫
          (Modules.pullback (lift (𝟙 G) (1 : G ⟶ G)).left).mapIso (shearIso G) ≪≫
            (Modules.pullbackComp (lift (𝟙 G) (1 : G ⟶ G)).left μ[G].left).app _ ≪≫
              (Modules.pullbackCongr (lift_id_one_left_comp_mul G)).app _ ≪≫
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
    (totalOfInvariantDifferentials G).base = G.hom.op := by
  rw [totalOfInvariantDifferentials_def, Modules.totalHom_base]

/-- The characterization of `pullbackInvariantDifferentialsIso` used in all its properties: in the
total category of modules, restriction to `y ↦ (y, 1)` is a retraction `τ` of the morphism given by
`(y, x) ↦ y x`, and the composite of `τ` with the morphism given by `(y, x) ↦ x` is the composite of
restriction to the unit section with `pullbackInvariantDifferentialsIso`. -/
private lemma exists_totalOfInvariantDifferentials :
    ∃ τ : Modules.totalObj (G ⊗ G).left (fst G G).left.relativeDifferentials ⟶
        Modules.totalObj G.left G.hom.relativeDifferentials,
      τ.base = (lift (𝟙 G) (1 : G ⟶ G)).left.op ∧
      (isPullback_mul_left G).toCommSq.totalRelativeDifferentials ≫ τ = 𝟙 _ ∧
      totalToInvariantDifferentials G ≫ totalOfInvariantDifferentials G =
        (Over.isPullback_snd_left_fst_left G G).toCommSq.totalRelativeDifferentials ≫ τ := by
  refine ⟨Modules.totalHom (lift (𝟙 G) (1 : G ⟶ G)).left
    ((Modules.pullback _).map
        (isPullback_mul_left G).relativeDifferentialsBaseChangeIso.inv ≫
      (Modules.pullbackComp _ _).hom.app _ ≫
        (Modules.pullbackCongr (lift_id_one_left_comp_mul G)).hom.app _ ≫
          (Modules.pullbackId G.left).hom.app _), Modules.totalHom_base _ _, ?_, ?_⟩
  · rw [CommSq.totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom,
      ← (isPullback_mul_left G).relativeDifferentialsBaseChangeIso_hom,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, Modules.totalHom_congr, Modules.totalHom_id]
  · rw [totalToInvariantDifferentials_def, totalOfInvariantDifferentials_def,
      CommSq.totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom,
      Modules.totalHom_comp_totalHom,
      ← (Over.isPullback_snd_left_fst_left G G).relativeDifferentialsBaseChangeIso_hom,
      ← Modules.totalHom_congr (lift_id_one_left_comp_snd G).symm]
    rw [pullbackInvariantDifferentialsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp [shearIso]

/-! ### Normalization and invariance -/

/-- In the total category of modules, `pullbackInvariantDifferentialsIso` is a section of the
restriction to the unit section. -/
@[reassoc (attr := simp)]
lemma totalOfInvariantDifferentials_comp_totalToInvariantDifferentials :
    totalOfInvariantDifferentials G ≫ totalToInvariantDifferentials G = 𝟙 _ := by
  obtain ⟨τ, hτ, hmul, hsnd⟩ := exists_totalOfInvariantDifferentials G
  -- The square of `x ↦ (1, x)`, over the unit section.
  have hι : CommSq (lift (1 : G ⟶ G) (𝟙 G)).left G.hom (fst G G).left η[G].left := ⟨by
    rw [← Over.comp_left, lift_fst, Hom.one_def, Over.comp_left, Over.toUnit_left]⟩
  have hιsnd : (lift (1 : G ⟶ G) (𝟙 G)).left ≫ (snd G G).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have hιmul : (lift (1 : G ⟶ G) (𝟙 G)).left ≫ μ[G].left = 𝟙 _ := by
    rw [← Over.comp_left, ← Hom.mul_def, _root_.one_mul, Over.id_left]
  have hone : η[G].left ≫ (lift (𝟙 G) (1 : G ⟶ G)).left =
      η[G].left ≫ (lift (1 : G ⟶ G) (𝟙 G)).left := by
    rw [← Over.comp_left, ← Over.comp_left, comp_lift, comp_lift, MonObj.comp_one, Category.comp_id,
      MonObj.one_eq_one]
  have key : τ ≫ totalToInvariantDifferentials G =
      hι.totalRelativeDifferentials ≫ totalToInvariantDifferentials G := by
    refine (isPullback_mul_left G).totalRelativeDifferentials_cancel ?_ ?_
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base, hτ, totalToInvariantDifferentials_base,
        CommSq.totalRelativeDifferentials_base]
      exact congrArg Quiver.Hom.op hone
    · rw [reassoc_of% hmul, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_eq_id _ hιmul, Category.id_comp]
  refine totalToInvariantDifferentials_cancel G ?_ ?_
  · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, totalOfInvariantDifferentials_base,
      totalToInvariantDifferentials_base]
    exact congrArg Quiver.Hom.op (one_left_comp_hom G)
  · rw [reassoc_of% hsnd, key, CommSq.totalRelativeDifferentials_comp_assoc,
      CommSq.totalRelativeDifferentials_eq_id _ hιsnd, Category.id_comp, Category.comp_id]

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
  obtain ⟨τ, hτ, hmul, hsnd⟩ := exists_totalOfInvariantDifferentials G
  -- The square of `(y, z) ↦ (x y, z)`, over the translation of `y`.
  have sqQ : CommSq (t ▷ G).left (fst G G).left (fst G G).left t.left := ⟨by
    rw [← Over.comp_left, ← Over.comp_left, whiskerRight_fst]⟩
  have hQsnd : (t ▷ G).left ≫ (snd G G).left = (snd G G).left := by
    rw [← Over.comp_left, whiskerRight_snd]
  have hQmul : (t ▷ G).left ≫ μ[G].left = μ[G].left ≫ t.left := by
    rw [← Over.comp_left, ← Over.comp_left, mul_eq_mul, MonObj.comp_mul, whiskerRight_fst,
      whiskerRight_snd, ht, comp_leftTranslation_hom, comp_leftTranslation_hom, _root_.mul_assoc]
  have hbase : t.left ≫ (lift (𝟙 G) (1 : G ⟶ G)).left =
      (lift (𝟙 G) (1 : G ⟶ G)).left ≫ (t ▷ G).left := by
    rw [← Over.comp_left, ← Over.comp_left, comp_lift, lift_whiskerRight, MonObj.comp_one,
      Category.comp_id, Category.id_comp]
  have key : τ ≫ sqt.totalRelativeDifferentials = sqQ.totalRelativeDifferentials ≫ τ := by
    refine (isPullback_mul_left G).totalRelativeDifferentials_cancel ?_ ?_
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_comp_base, hτ,
        CommSq.totalRelativeDifferentials_base, CommSq.totalRelativeDifferentials_base]
      exact congrArg Quiver.Hom.op hbase
    · rw [reassoc_of% hmul, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_congr
          (sqQ.horiz_comp (isPullback_mul_left G).toCommSq)
          ((isPullback_mul_left G).toCommSq.horiz_comp sqt) hQmul,
        ← CommSq.totalRelativeDifferentials_comp_assoc sqt
          (isPullback_mul_left G).toCommSq, hmul, Category.comp_id]
  have main : totalOfInvariantDifferentials G ≫ sqt.totalRelativeDifferentials =
      totalOfInvariantDifferentials G := by
    refine totalToInvariantDifferentials_cancel G ?_ ?_
    · rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, totalOfInvariantDifferentials_base,
        CommSq.totalRelativeDifferentials_base]
      exact congrArg Quiver.Hom.op (Over.w t)
    · rw [reassoc_of% hsnd, key, CommSq.totalRelativeDifferentials_comp_assoc,
        CommSq.totalRelativeDifferentials_congr _
          (Over.isPullback_snd_left_fst_left G G).toCommSq hQsnd, hsnd]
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

/-- Over the spectrum of a local ring `R`, for instance a discrete valuation ring, the relative
differentials of a smooth group scheme `G` are free on `n` generators, where `n` is the rank of
`ω_{G/R}` at the closed point. The generators are the pullbacks of generators of `ω_{G/R}`. -/
def relativeDifferentialsBundleIsoFree {R : CommRingCat.{u}} [IsLocalRing R] (G : Over (Spec R))
    [GrpObj G] [Smooth G.hom] {n : ℕ}
    (hn : (invariantDifferentialsBundle G).rank (IsLocalRing.closedPoint R) = n) :
    G.hom.relativeDifferentialsBundle ≅
      FiniteLocallyFreeSheaf.free G.left (ULift.{u} (Fin n)) :=
  (pullbackInvariantDifferentialsBundleIso G).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback G.hom).mapIso
        (FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing _ hn) ≪≫
      FiniteLocallyFreeSheaf.pullbackFreeIso G.hom _

/-- `relativeDifferentialsBundleIsoFree` is the pullback of the trivialization of `ω_{G/R}`, read
through `f^* ω_{G/R} ≅ Ω_{G/R}`. -/
lemma relativeDifferentialsBundleIsoFree_def {R : CommRingCat.{u}} [IsLocalRing R]
    (G : Over (Spec R)) [GrpObj G] [Smooth G.hom] {n : ℕ}
    (hn : (invariantDifferentialsBundle G).rank (IsLocalRing.closedPoint R) = n) :
    relativeDifferentialsBundleIsoFree G hn =
      (pullbackInvariantDifferentialsBundleIso G).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback G.hom).mapIso
            (FiniteLocallyFreeSheaf.isoFreeOfIsLocalRing _ hn) ≪≫
          FiniteLocallyFreeSheaf.pullbackFreeIso G.hom _ :=
  (rfl)

end TauCeti.GroupScheme
