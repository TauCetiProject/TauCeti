/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Picard

/-!
# Line bundles on the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, with absolute Frobenius `F`, and let
`π n : X^perf ⟶ X` be the projection of its perfection to the `n`-th stage of the Frobenius tower
(`AlgebraicGeometry.Scheme.fromPerfectionStage`). Every line bundle on `X^perf` is `(π n)^* M` for
some stage `n` and some line bundle `M` on `X`. Morphisms between such pullbacks, equalities of
morphisms, equalities of classes, ampleness and global generation all come from a further stage,
that is, they hold on `X` after pullback along a power of `F`.

All stages are the same scheme `X`, so `M` alone does not determine the line bundle on `X^perf`: the
stage `n` has to be recorded with it. Raising the stage by `k` and replacing `M` by `(F^k)^* M` does
not change the pullback
(`AlgebraicGeometry.Scheme.lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius`).

The Picard group of `X^perf` is therefore the colimit of `Pic X ⟶ Pic X ⟶ ⋯`, with the pullback
along `F` as transition maps. This is a colimit of groups, so the description is compatible with
tensor products, powers and duals.

## Main results

* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso`: every line bundle on the
  perfection is a pullback from a stage.
* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_map_eq` and
  `AlgebraicGeometry.Scheme.pullback_fromPerfectionStage_map_eq_iff`: descent of morphisms of line
  bundles and of their equalities.
* `AlgebraicGeometry.Scheme.isColimitLineBundleClassPerfectionCone`: the Picard group of the
  perfection is the colimit of the Picard groups of the stages. Its elementwise forms are
  `AlgebraicGeometry.Scheme.exists_lineBundleClass_pullback_fromPerfectionStage_eq` and
  `AlgebraicGeometry.Scheme.lineBundleClass_pullback_fromPerfectionStage_eq_iff`.
* `AlgebraicGeometry.Scheme.isAmple_pullback_fromPerfectionStage_iff`: a line-bundle class becomes
  ample on the perfection exactly when some Frobenius pullback of it is ample.
* `AlgebraicGeometry.Scheme.exists_isAmple_pullback_fromPerfectionStage_eq`: every ample class on
  the perfection is the pullback of an ample class from a stage.
* `AlgebraicGeometry.Scheme.isGloballyGenerated_pullback_fromPerfectionStage_iff`: the same for
  global generation.
* `AlgebraicGeometry.Scheme.Hom.lineBundleClass_pullback_perfection_pullback_fromPerfectionStage`: a
  morphism `f : X ⟶ Y` acts on finite-stage descriptions by `f^*`, at the same stage.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.5.
* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR) and
  [Tag 09MT](https://stacks.math.columbia.edu/tag/09MT).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}

/- The descent results are applied to the limit cone `isLimitPerfectionConeWhisker`. Its stages are
`X`, its projection at `i` is `fromPerfectionStage` at
`(frobeniusTowerIndexEquiv.functor.obj i).unop`, and its transition morphisms are the iterated
Frobenius of the difference of two stages. These identities hold by unfolding `Cone.whisker`,
`perfectionCone` and `frobeniusTower`. They occur in the types of the pulled-back sheaves and
classes, where rewriting is not possible, so the proofs below pass from the cone to the projections
by definitional unfolding. -/

/-- **Line bundles on the perfection come from a finite Frobenius stage.** Every invertible sheaf on
the perfection of a quasi-compact quasi-separated scheme `X` over `𝔽_p` is the pullback of an
invertible sheaf on `X` along the projection to some stage `n`. -/
theorem exists_pullback_fromPerfectionStage_iso [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf (X.perfection p hX)) :
    ∃ (n : ℕ) (M : InvertibleSheaf X),
      Nonempty ((InvertibleSheaf.pullback (X.fromPerfectionStage p hX n)).obj M ≅ L) := by
  obtain ⟨i, -, M, h⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_obj_iso_of_invertibleSheaf
      (frobeniusTowerIndexEquiv.inverse.obj (op 0)) L
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, M, h⟩

/-- Two morphisms of line bundles on `X` have the same pullback to the perfection, along the
projection to the `n`-th stage, exactly when some Frobenius pullbacks of them agree. The condition
does not depend on `n`. -/
theorem pullback_fromPerfectionStage_map_eq_iff [CompactSpace X] {n : ℕ} {M N : InvertibleSheaf X}
    {a b : M ⟶ N} :
    (InvertibleSheaf.pullback (X.fromPerfectionStage p hX n)).map a =
        (InvertibleSheaf.pullback (X.fromPerfectionStage p hX n)).map b ↔
      ∃ k, (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).map a =
        (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).map b := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨_, _, hf⟩ := InvertibleSheaf.exists_pullback_map_eq_of_isLimit
      (X.isLimitPerfectionConeWhisker p hX) (i := frobeniusTowerIndexEquiv.inverse.obj (op n))
      (M := M) (N := N) (a := a) (b := b) h
    exact ⟨_, hf⟩
  · rw [← NatIso.naturality_1 (InvertibleSheaf.pullbackCompIsoOfEq
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)) a, Functor.comp_map, hk,
      ← Functor.comp_map, NatIso.naturality_1]

/-- **Morphisms of line bundles on the perfection come from a finite Frobenius stage.** Every
morphism between the pullbacks of two line bundles `M`, `N` from stage `n` is the pullback, from
some later stage `n + k`, of a morphism between the `k`-fold Frobenius pullbacks of `M` and `N`. The
comparison `e` identifies the pullback from stage `n + k` of a Frobenius pullback with the pullback
from stage `n`. -/
theorem exists_pullback_fromPerfectionStage_map_eq [CompactSpace X] [QuasiSeparatedSpace X] {n : ℕ}
    {M N : InvertibleSheaf X}
    (a : (InvertibleSheaf.pullback (X.fromPerfectionStage p hX n)).obj M ⟶
      (InvertibleSheaf.pullback (X.fromPerfectionStage p hX n)).obj N) :
    ∃ (k : ℕ) (b : (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).obj M ⟶
        (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).obj N),
      let e := InvertibleSheaf.pullbackCompIsoOfEq
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)
      e.inv.app M ≫ (InvertibleSheaf.pullback (X.fromPerfectionStage p hX (n + k))).map b ≫
        e.hom.app N = a := by
  obtain ⟨j, f, b, hb⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_map_eq_of_invertibleSheaf
      (i := frobeniusTowerIndexEquiv.inverse.obj (op n)) (L := M) (M := N) a
  have key (m : ℕ) (hm : n ≤ m)
      (w : X.fromPerfectionStage p hX m ≫ X.iterateFrobenius p hX (m - n) =
        X.fromPerfectionStage p hX n)
      (b : (InvertibleSheaf.pullback (X.iterateFrobenius p hX (m - n))).obj M ⟶
        (InvertibleSheaf.pullback (X.iterateFrobenius p hX (m - n))).obj N)
      (hb : (InvertibleSheaf.pullbackCompIsoOfEq w).inv.app M ≫
        (InvertibleSheaf.pullback (X.fromPerfectionStage p hX m)).map b ≫
          (InvertibleSheaf.pullbackCompIsoOfEq w).hom.app N = a) :
      ∃ (k : ℕ) (b : (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).obj M ⟶
        (InvertibleSheaf.pullback (X.iterateFrobenius p hX k)).obj N),
        let e := InvertibleSheaf.pullbackCompIsoOfEq
          (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)
        e.inv.app M ≫ (InvertibleSheaf.pullback (X.fromPerfectionStage p hX (n + k))).map b ≫
          e.hom.app N = a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    -- The index of the Frobenius pullback occurs in the types of `w`, `b` and `hb`.
    revert w b
    rw [Nat.add_sub_cancel_left]
    exact fun _ b hb ↦ ⟨k, b, hb⟩
  exact key _ (leOfHom (frobeniusTowerIndexEquiv.functor.map f).unop) _ b
    ((InvertibleSheaf.pullbackCompIsoOfEq_conj_eq_iff
      (((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).w f) b a).2 hb)

/-- Every line-bundle class on the perfection is pulled back from a stage. -/
theorem exists_lineBundleClass_pullback_fromPerfectionStage_eq [CompactSpace X]
    [QuasiSeparatedSpace X] (a : LineBundleClass (X.perfection p hX)) :
    ∃ (n : ℕ) (b : LineBundleClass X),
      LineBundleClass.pullback (X.fromPerfectionStage p hX n) b = a := by
  obtain ⟨i, b, h⟩ := (X.isLimitPerfectionConeWhisker p hX).exists_lineBundleClass_pullback_eq
    (frobeniusTowerIndexEquiv.inverse.obj (op 0)) a
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, b, h⟩

/-- Raising the stage by `k` cancels a `k`-fold Frobenius pullback. -/
theorem lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius (n k : ℕ)
    (a : LineBundleClass X) :
    LineBundleClass.pullback (X.fromPerfectionStage p hX (n + k))
        (LineBundleClass.pullback (X.iterateFrobenius p hX k) a) =
      LineBundleClass.pullback (X.fromPerfectionStage p hX n) a := by
  rw [LineBundleClass.pullback_comp, fromPerfectionStage_comp_iterateFrobenius]

/-- Two line-bundle classes on `X` have the same pullback to the perfection, from the `n`-th stage,
exactly when some Frobenius pullbacks of them agree. -/
theorem lineBundleClass_pullback_fromPerfectionStage_eq_iff [CompactSpace X]
    [QuasiSeparatedSpace X] {n : ℕ} {a b : LineBundleClass X} :
    LineBundleClass.pullback (X.fromPerfectionStage p hX n) a =
        LineBundleClass.pullback (X.fromPerfectionStage p hX n) b ↔
      ∃ k, LineBundleClass.pullback (X.iterateFrobenius p hX k) a =
        LineBundleClass.pullback (X.iterateFrobenius p hX k) b := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨_, _, hf⟩ :=
      (X.isLimitPerfectionConeWhisker p hX).exists_lineBundleClass_pullback_eq_pullback
        (i := frobeniusTowerIndexEquiv.inverse.obj (op n)) (a := a) (b := b) h
    exact ⟨_, hf⟩
  · rw [← lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius n k, hk,
      lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius]

variable (X p hX) in
/-- **The Picard group of the perfection is the colimit of the Picard groups of the stages.** Every
stage has Picard group `Pic X`, and the transition maps are the pullbacks along the powers of the
absolute Frobenius of `X`. -/
def isColimitLineBundleClassPerfectionCone [CompactSpace X] [QuasiSeparatedSpace X] :
    IsColimit (lineBundleClassFunctor.mapCocone (X.perfectionCone p hX).op) :=
  IsColimit.ofWhiskerEquivalence frobeniusTowerIndexEquiv.op <|
    (X.isLimitPerfectionConeWhisker p hX).isColimitLineBundleClassFunctor
      (frobeniusTowerIndexEquiv.inverse.obj (op 0))

/-- A scheme whose perfection has an ample class is quasi-compact and quasi-separated, being
homeomorphic to its perfection. -/
private theorem compactSpace_and_quasiSeparatedSpace_of_isAmple
    {a : LineBundleClass (X.perfection p hX)} (ha : a.IsAmple) :
    CompactSpace X ∧ QuasiSeparatedSpace X :=
  let e := IsUniversalHomeomorphism.homeomorph (X.fromPerfectionStage p hX 0)
  have := ha.compactSpace
  ⟨e.compactSpace, (quasiSeparatedSpace_congr e).mp ha.quasiSeparatedSpace⟩

/-- The pullback of a line-bundle class to the perfection, from the `n`-th stage, is ample exactly
when some Frobenius pullback of the class is ample. -/
theorem isAmple_pullback_fromPerfectionStage_iff {n : ℕ} {a : LineBundleClass X} :
    (LineBundleClass.pullback (X.fromPerfectionStage p hX n) a).IsAmple ↔
      ∃ k, (LineBundleClass.pullback (X.iterateFrobenius p hX k) a).IsAmple := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_isAmple h
    obtain ⟨_, _, hf⟩ := (X.isLimitPerfectionConeWhisker p hX).exists_isAmple_pullback
      (i := frobeniusTowerIndexEquiv.inverse.obj (op n)) (a := a) h
    exact ⟨_, hf⟩
  · rw [← lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius n k]
    exact hk.pullback _

/-- Every ample line-bundle class on the perfection is pulled back from an ample class at some
stage. -/
theorem exists_isAmple_pullback_fromPerfectionStage_eq
    {a : LineBundleClass (X.perfection p hX)} (ha : a.IsAmple) :
    ∃ (n : ℕ) (b : LineBundleClass X), b.IsAmple ∧
      LineBundleClass.pullback (X.fromPerfectionStage p hX n) b = a := by
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_isAmple ha
  obtain ⟨n, b, rfl⟩ := exists_lineBundleClass_pullback_fromPerfectionStage_eq a
  obtain ⟨k, hk⟩ := isAmple_pullback_fromPerfectionStage_iff.mp ha
  exact ⟨n + k, _, hk, lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius n k b⟩

/-- The pullback of a line-bundle class to the perfection, from the `n`-th stage, is globally
generated exactly when some Frobenius pullback of the class is globally generated. -/
theorem isGloballyGenerated_pullback_fromPerfectionStage_iff [CompactSpace X]
    [QuasiSeparatedSpace X] {n : ℕ} {a : LineBundleClass X} :
    (LineBundleClass.pullback (X.fromPerfectionStage p hX n) a).IsGloballyGenerated ↔
      ∃ k, (LineBundleClass.pullback (X.iterateFrobenius p hX k) a).IsGloballyGenerated := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨_, _, hf⟩ :=
      (X.isLimitPerfectionConeWhisker p hX).exists_isGloballyGenerated_pullback
        (i := frobeniusTowerIndexEquiv.inverse.obj (op n)) (a := a) h
    exact ⟨_, hf⟩
  · rw [← lineBundleClass_pullback_fromPerfectionStage_iterateFrobenius n k]
    exact hk.pullback _

/-- Pullback along the perfection of `f : X ⟶ Y` is pullback along `f` at every stage. -/
theorem Hom.lineBundleClass_pullback_perfection_pullback_fromPerfectionStage {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) (b : LineBundleClass Y) :
    LineBundleClass.pullback (f.perfection p hX hY)
        (LineBundleClass.pullback (Y.fromPerfectionStage p hY n) b) =
      LineBundleClass.pullback (X.fromPerfectionStage p hX n) (LineBundleClass.pullback f b) := by
  rw [LineBundleClass.pullback_comp, Hom.perfection_fromPerfectionStage,
    LineBundleClass.pullback_comp]

end

end AlgebraicGeometry.Scheme
