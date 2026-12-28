/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# The two factorization systems of the Q-construction

Every morphism of Quillen's category `Q(E)` factors in two ways. By definition it is a span
`X ↞ M ↣ Y`, that is, a reversed deflation followed by an inflation. Pushing the span out, it is
also a cospan `X ↣ P ↞ Y`, that is, an inflation followed by a reversed deflation. Both
factorizations are unique up to a unique isomorphism of the middle object. This file states this for
the two classes of morphisms `QConstruction.inflations E` and `QConstruction.deflations E` of
`Q(E)`, the *injective* and the *surjective* morphisms in Quillen's terminology: each of the two
orders gives a factorization, and each class has unique liftings against the other. The second
factorization is the first one for the opposite exact category, by `QConstruction.opIsoCat`.

The cancellation lemmas `QConstruction.ofDeflation_comp_eq_homMk_iff` and
`QConstruction.ofInflation_comp_eq_iff`, with their mirror images, describe the morphisms through
which a given span or cospan factors. In particular a span which composes with a reversed
deflation to a reversed deflation is itself a reversed deflation, and its inflation leg is an
isomorphism (`QConstruction.isIso_right_of_homMk_comp_ofDeflation_eq`), and dually
(`QConstruction.isIso_left_of_homMk_comp_ofInflation_eq`).

## Main definitions

* `TauCeti.ExactStructure.QConstruction.inflations`,
  `TauCeti.ExactStructure.QConstruction.deflations`: the morphisms of `Q(E)` given by inflations of
  `E`, and by reversed deflations of `E`.

## Main results

* `TauCeti.ExactStructure.QConstruction.exists_ofInflation_comp_ofDeflation` and
  `TauCeti.ExactStructure.QConstruction.ofInflation_comp_ofDeflation_eq_iff`: every Q-morphism is
  given by a cospan `X ↣ P ↞ Y`, unique up to isomorphism.
* `TauCeti.ExactStructure.QConstruction.existsUnique_lift_deflations_inflations` and
  `TauCeti.ExactStructure.QConstruction.existsUnique_lift_inflations_deflations`: the unique
  liftings.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 6.1 and the paragraph after 6.1.2, p. IV.53.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits

universe v u

namespace ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-! ### Cospans -/

/-- Every Q-morphism `X ⟶ Y` is given by a cospan `X ↣ P ↞ Y`: it is an inflation followed by a
reversed deflation. -/
theorem exists_ofInflation_comp_ofDeflation {X Y : C} (f : mk E X ⟶ mk E Y) :
    ∃ (P : C) (i : X ⟶ P) (hi : E.IsInflation i) (p : Y ⟶ P) (hp : E.IsDeflation p),
      ofInflation i hi ≫ ofDeflation p hp = f := by
  obtain ⟨M, q, hq, j, hj, rfl⟩ := homMk_surjective f
  have : HasPushout j q := E.hasPushouts_inflations.hasPushout _ hj
  have sq := IsPushout.of_hasPushout j q
  refine ⟨_, _, E.isStableUnderCobaseChange_inflations.of_isPushout sq.flip hj, _,
    E.isDeflation_of_isPushout sq hj hq, ?_⟩
  rw [ofInflation_comp_ofDeflation _ _ (E.isPullback_of_isPushout_of_isInflation hj sq).flip,
    ofDeflation_comp_ofInflation]

/-- Two cospans `X ↣ P ↞ Y` give the same Q-morphism exactly when they are isomorphic. -/
theorem ofInflation_comp_ofDeflation_eq_iff {X Y P P' : C} {i : X ⟶ P} {hi : E.IsInflation i}
    {p : Y ⟶ P} {hp : E.IsDeflation p} {i' : X ⟶ P'} {hi' : E.IsInflation i'} {p' : Y ⟶ P'}
    {hp' : E.IsDeflation p'} :
    ofInflation i hi ≫ ofDeflation p hp = ofInflation i' hi' ≫ ofDeflation p' hp' ↔
      ∃ e : P ≅ P', i ≫ e.hom = i' ∧ p ≫ e.hom = p' := by
  have : (opFunctor E).Faithful := (opEquiv E).faithful_functor
  -- The functor `Q(E) ⥤ Q(E.op)` sends both sides to spans of `E.op`.
  have h {P : C} {i : X ⟶ P} (hi : E.IsInflation i) {p : Y ⟶ P} (hp : E.IsDeflation p) :
      (opFunctor E).map (ofInflation i hi ≫ ofDeflation p hp) =
        homMk i.op ((E.op_isDeflation_iff _).2 hi) p.op ((E.op_isInflation_iff _).2 hp) := by
    rw [Functor.map_comp, opFunctor_map_ofInflation, opFunctor_map_ofDeflation]
    exact ofDeflation_comp_ofInflation _ _
  rw [← (opFunctor E).map_injective.eq_iff, h hi hp, h hi' hp']
  refine homMk_eq_homMk_iff.trans ⟨fun ⟨e, h₁, h₂⟩ ↦ ⟨e.unop.symm, ?_, ?_⟩,
    fun ⟨e, h₁, h₂⟩ ↦ ⟨e.op.symm, ?_, ?_⟩⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq]
    exact (congrArg Quiver.Hom.unop h₁).symm
  · rw [Iso.symm_hom, Iso.comp_inv_eq]
    exact (congrArg Quiver.Hom.unop h₂).symm
  · exact Quiver.Hom.unop_inj (by simp [← h₁])
  · exact Quiver.Hom.unop_inj (by simp [← h₂])

/-! ### Cancellation -/

/-- A Q-morphism `χ` which composes with the reversed deflation `q` to the span `X ↞ M ↣ Y` is given
by a span with the same middle object and the same inflation leg, and with a deflation leg through
which `M ↠ X` factors. -/
theorem ofDeflation_comp_eq_homMk_iff {X X' Y M : C} {q : X' ⟶ X} {hq : E.IsDeflation q}
    {χ : mk E X' ⟶ mk E Y} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} :
    ofDeflation q hq ≫ χ = homMk p hp i hi ↔
      ∃ (c : M ⟶ X') (hc : E.IsDeflation c), c ≫ q = p ∧ homMk c hc i hi = χ := by
  constructor
  · obtain ⟨N, c, hc, j, hj, rfl⟩ := homMk_surjective χ
    rw [ofDeflation_comp_homMk, homMk_eq_homMk_iff]
    rintro ⟨e, h, rfl⟩
    refine ⟨e.inv ≫ c, E.isDeflation_comp _ _ (E.isDeflation_of_isIso _) hc, ?_,
      homMk_eq_homMk_iff.2 ⟨e.symm, rfl, by simp⟩⟩
    rw [Category.assoc, ← h, e.inv_hom_id_assoc]
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ofDeflation_comp_homMk hq hc hi

/-- A Q-morphism `χ` which composes with the inflation `j` to the span `X ↞ M ↣ Y` is given by a
span with the same middle object and the same deflation leg, and with an inflation leg through which
`M ↣ Y` factors. -/
theorem comp_ofInflation_eq_homMk_iff {X Y' Y M : C} {j : Y' ⟶ Y} {hj : E.IsInflation j}
    {χ : mk E X ⟶ mk E Y'} {p : M ⟶ X} {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} :
    χ ≫ ofInflation j hj = homMk p hp i hi ↔
      ∃ (c : M ⟶ Y') (hc : E.IsInflation c), c ≫ j = i ∧ homMk p hp c hc = χ := by
  constructor
  · obtain ⟨N, q, hq, c, hc, rfl⟩ := homMk_surjective χ
    rw [homMk_comp_ofInflation, homMk_eq_homMk_iff]
    rintro ⟨e, rfl, h⟩
    refine ⟨e.inv ≫ c, E.isInflation_comp _ _ (E.isInflation_of_isIso _) hc, ?_,
      homMk_eq_homMk_iff.2 ⟨e.symm, by simp, rfl⟩⟩
    rw [Category.assoc, ← h, e.inv_hom_id_assoc]
  · rintro ⟨c, hc, rfl, rfl⟩
    exact homMk_comp_ofInflation hp hc hj

/-- A Q-morphism `χ` which composes with the inflation `j` to the cospan `X ↣ P ↞ Y` is given by a
cospan with the same middle object and the same deflation leg, and with an inflation leg through
which `X ↣ P` factors. -/
theorem ofInflation_comp_eq_iff {X X' Y P : C} {j : X ⟶ X'} {hj : E.IsInflation j}
    {χ : mk E X' ⟶ mk E Y} {i : X ⟶ P} {hi : E.IsInflation i} {p : Y ⟶ P} {hp : E.IsDeflation p} :
    ofInflation j hj ≫ χ = ofInflation i hi ≫ ofDeflation p hp ↔
      ∃ (c : X' ⟶ P) (hc : E.IsInflation c),
        j ≫ c = i ∧ ofInflation c hc ≫ ofDeflation p hp = χ := by
  constructor
  · obtain ⟨N, c, hc, q, hq, rfl⟩ := exists_ofInflation_comp_ofDeflation χ
    rw [← Category.assoc, ← ofInflation_comp, ofInflation_comp_ofDeflation_eq_iff]
    rintro ⟨e, h, rfl⟩
    exact ⟨c ≫ e.hom, E.isInflation_comp _ _ hc (E.isInflation_of_isIso _),
      by rw [← h, Category.assoc], ofInflation_comp_ofDeflation_eq_iff.2 ⟨e.symm, by simp, by simp⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    rw [ofInflation_comp hj hc, Category.assoc]

/-- A Q-morphism `χ` which composes with the reversed deflation `q` to the cospan `X ↣ P ↞ Y` is
given by a cospan with the same middle object and the same inflation leg, and with a deflation leg
through which `Y ↠ P` factors. -/
theorem comp_ofDeflation_eq_iff {X Y' Y P : C} {q : Y ⟶ Y'} {hq : E.IsDeflation q}
    {χ : mk E X ⟶ mk E Y'} {i : X ⟶ P} {hi : E.IsInflation i} {p : Y ⟶ P} {hp : E.IsDeflation p} :
    χ ≫ ofDeflation q hq = ofInflation i hi ≫ ofDeflation p hp ↔
      ∃ (c : Y' ⟶ P) (hc : E.IsDeflation c),
        q ≫ c = p ∧ ofInflation i hi ≫ ofDeflation c hc = χ := by
  constructor
  · obtain ⟨N, j, hj, c, hc, rfl⟩ := exists_ofInflation_comp_ofDeflation χ
    rw [Category.assoc, ← ofDeflation_comp, ofInflation_comp_ofDeflation_eq_iff]
    rintro ⟨e, rfl, h⟩
    exact ⟨c ≫ e.hom, E.isDeflation_comp _ _ hc (E.isDeflation_of_isIso _),
      by rw [← h, Category.assoc], ofInflation_comp_ofDeflation_eq_iff.2 ⟨e.symm, by simp, by simp⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    rw [ofDeflation_comp hq hc, Category.assoc]

/-- If a Q-morphism `χ` followed by an inflation is an inflation, then `χ` is an inflation. -/
theorem comp_ofInflation_eq_ofInflation_iff {X Y' Y : C} {j : Y' ⟶ Y} {hj : E.IsInflation j}
    {χ : mk E X ⟶ mk E Y'} {i : X ⟶ Y} {hi : E.IsInflation i} :
    χ ≫ ofInflation j hj = ofInflation i hi ↔
      ∃ (c : X ⟶ Y') (hc : E.IsInflation c), c ≫ j = i ∧ ofInflation c hc = χ := by
  simpa using
    comp_ofInflation_eq_homMk_iff (hj := hj) (χ := χ) (hp := E.isDeflation_id X) (hi := hi)

/-- If a Q-morphism `χ` followed by a reversed deflation is a reversed deflation, then `χ` is a
reversed deflation. -/
theorem comp_ofDeflation_eq_ofDeflation_iff {X Y' Y : C} {q : Y ⟶ Y'} {hq : E.IsDeflation q}
    {χ : mk E X ⟶ mk E Y'} {p : Y ⟶ X} {hp : E.IsDeflation p} :
    χ ≫ ofDeflation q hq = ofDeflation p hp ↔
      ∃ (c : Y' ⟶ X) (hc : E.IsDeflation c), q ≫ c = p ∧ ofDeflation c hc = χ := by
  simpa using comp_ofDeflation_eq_iff (hq := hq) (χ := χ) (hi := E.isInflation_id X) (hp := hp)

/-- If a span followed by a reversed deflation is a reversed deflation, then its inflation leg is an
isomorphism. -/
theorem isIso_right_of_homMk_comp_ofDeflation_eq {X Y Z M : C} {p : M ⟶ X}
    {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {q : Z ⟶ Y} (hq : E.IsDeflation q)
    {r : Z ⟶ X} {hr : E.IsDeflation r} (h : homMk p hp i hi ≫ ofDeflation q hq = ofDeflation r hr) :
    IsIso i := by
  obtain ⟨c, hc, -, h⟩ := comp_ofDeflation_eq_ofDeflation_iff.1 h
  obtain ⟨e, -, he⟩ := homMk_eq_homMk_iff.1 ((homMk_id_right c hc (E.isInflation_id _)).trans h)
  have : IsIso (e.hom ≫ i) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom i

/-- If a span followed by an inflation is an inflation, then its deflation leg is an
isomorphism. -/
theorem isIso_left_of_homMk_comp_ofInflation_eq {X Y Z M : C} {p : M ⟶ X}
    {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {j : Y ⟶ Z} (hj : E.IsInflation j)
    {k : X ⟶ Z} {hk : E.IsInflation k} (h : homMk p hp i hi ≫ ofInflation j hj = ofInflation k hk) :
    IsIso p := by
  obtain ⟨c, hc, -, h⟩ := comp_ofInflation_eq_ofInflation_iff.1 h
  obtain ⟨e, he, -⟩ := homMk_eq_homMk_iff.1 ((homMk_id_left (E.isDeflation_id _) c hc).trans h)
  have : IsIso (e.hom ≫ p) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom p

/-- Two spans with the same middle object and the same inflation leg give the same Q-morphism only
if their deflation legs agree. -/
@[simp]
theorem homMk_left_inj {X Y M : C} {p p' : M ⟶ X} {hp : E.IsDeflation p} {hp' : E.IsDeflation p'}
    {i : M ⟶ Y} {hi : E.IsInflation i} : homMk p hp i hi = homMk p' hp' i hi ↔ p = p' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain ⟨e, rfl, he⟩ := homMk_eq_homMk_iff.1 h
  have := hi.mono
  rw [(cancel_mono_id i).1 he, Category.id_comp]

/-- Two cospans with the same middle object and the same deflation leg give the same Q-morphism only
if their inflation legs agree. -/
@[simp]
theorem ofInflation_comp_ofDeflation_left_inj {X Y P : C} {i i' : X ⟶ P} {hi : E.IsInflation i}
    {hi' : E.IsInflation i'} {p : Y ⟶ P} {hp : E.IsDeflation p} :
    ofInflation i hi ≫ ofDeflation p hp = ofInflation i' hi' ≫ ofDeflation p hp ↔ i = i' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain ⟨e, rfl, he⟩ := ofInflation_comp_ofDeflation_eq_iff.1 h
  have := hp.epi
  rw [(cancel_epi_id p).1 he, Category.comp_id]

/-! ### The two classes of morphisms -/

variable (E)

/-- The morphisms of the Q-construction given by inflations of `E`: Quillen's *injective*
morphisms. -/
def inflations : MorphismProperty E.QConstruction := fun X Y f ↦
  ∃ (i : X.obj ⟶ Y.obj) (hi : E.IsInflation i), ofInflation i hi = f

/-- The morphisms of the Q-construction given by reversed deflations of `E`: Quillen's *surjective*
morphisms. -/
def deflations : MorphismProperty E.QConstruction := fun X Y f ↦
  ∃ (p : Y.obj ⟶ X.obj) (hp : E.IsDeflation p), ofDeflation p hp = f

variable {E}

/-- A Q-morphism belongs to `inflations E` when it is the Q-morphism of an inflation. -/
theorem inflations_iff {X Y : C} {f : mk E X ⟶ mk E Y} :
    inflations E f ↔ ∃ (i : X ⟶ Y) (hi : E.IsInflation i), ofInflation i hi = f :=
  .rfl

/-- A Q-morphism belongs to `deflations E` when it is the reversed Q-morphism of a deflation. -/
theorem deflations_iff {X Y : C} {f : mk E X ⟶ mk E Y} :
    deflations E f ↔ ∃ (p : Y ⟶ X) (hp : E.IsDeflation p), ofDeflation p hp = f :=
  .rfl

@[simp]
theorem inflations_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    inflations E (ofInflation i hi) :=
  ⟨i, hi, rfl⟩

@[simp]
theorem deflations_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    deflations E (ofDeflation p hp) :=
  ⟨p, hp, rfl⟩

/-- Every Q-morphism is a reversed deflation followed by an inflation. -/
instance hasFactorization_deflations_inflations :
    (deflations E).HasFactorization (inflations E) where
  nonempty_mapFactorizationData {X Y} f := by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
    exact ⟨⟨mk E M, ofDeflation p hp, ofInflation i hi, ofDeflation_comp_ofInflation hp hi,
      deflations_ofDeflation p hp, inflations_ofInflation i hi⟩⟩

/-- Every Q-morphism is an inflation followed by a reversed deflation. -/
instance hasFactorization_inflations_deflations :
    (inflations E).HasFactorization (deflations E) where
  nonempty_mapFactorizationData {X Y} f := by
    obtain ⟨P, i, hi, p, hp, h⟩ := exists_ofInflation_comp_ofDeflation (X := X.obj) (Y := Y.obj) f
    exact ⟨⟨mk E P, ofInflation i hi, ofDeflation p hp, h, inflations_ofInflation i hi,
      deflations_ofDeflation p hp⟩⟩

/-- **Unique liftings of reversed deflations against inflations.** A commutative square of `Q(E)`
whose left side is a reversed deflation and whose right side is an inflation has a unique
diagonal. -/
theorem existsUnique_lift_deflations_inflations {X X' Y Y' : C} {l : mk E X ⟶ mk E X'}
    {r : mk E Y ⟶ mk E Y'} (hl : deflations E l) (hr : inflations E r) {u : mk E X ⟶ mk E Y}
    {v : mk E X' ⟶ mk E Y'} (sq : u ≫ r = l ≫ v) :
    ∃! d : mk E X' ⟶ mk E Y, l ≫ d = u ∧ d ≫ r = v := by
  obtain ⟨q, hq, rfl⟩ := deflations_iff.1 hl
  obtain ⟨j, hj, rfl⟩ := inflations_iff.1 hr
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective v
  obtain ⟨c, hc, rfl, rfl⟩ :=
    comp_ofInflation_eq_homMk_iff.1 (sq.trans (ofDeflation_comp_homMk hq hp hi))
  refine ⟨homMk p hp c hc, ⟨ofDeflation_comp_homMk hq hp hc, homMk_comp_ofInflation hp hc hj⟩,
    fun d ⟨_, hd⟩ ↦ ?_⟩
  obtain ⟨c', hc', h, rfl⟩ := comp_ofInflation_eq_homMk_iff.1 hd
  have := hj.mono
  obtain rfl := (cancel_mono j).1 h
  rfl

/-- **Unique liftings of inflations against reversed deflations.** A commutative square of `Q(E)`
whose left side is an inflation and whose right side is a reversed deflation has a unique
diagonal. -/
theorem existsUnique_lift_inflations_deflations {X X' Y Y' : C} {l : mk E X ⟶ mk E X'}
    {r : mk E Y ⟶ mk E Y'} (hl : inflations E l) (hr : deflations E r) {u : mk E X ⟶ mk E Y}
    {v : mk E X' ⟶ mk E Y'} (sq : u ≫ r = l ≫ v) :
    ∃! d : mk E X' ⟶ mk E Y, l ≫ d = u ∧ d ≫ r = v := by
  obtain ⟨j, hj, rfl⟩ := inflations_iff.1 hl
  obtain ⟨q, hq, rfl⟩ := deflations_iff.1 hr
  obtain ⟨P, i, hi, p, hp, rfl⟩ := exists_ofInflation_comp_ofDeflation v
  rw [← Category.assoc, ← ofInflation_comp hj hi] at sq
  obtain ⟨c, hc, rfl, rfl⟩ := comp_ofDeflation_eq_iff.1 sq
  refine ⟨ofInflation i hi ≫ ofDeflation c hc, ⟨?_, ?_⟩, fun d ⟨_, hd⟩ ↦ ?_⟩
  · rw [ofInflation_comp hj hi, Category.assoc]
  · rw [ofDeflation_comp hq hc, Category.assoc]
  · obtain ⟨c', hc', h, rfl⟩ := comp_ofDeflation_eq_iff.1 hd
    have := hq.epi
    obtain rfl := (cancel_epi q).1 h
    rfl

end ExactStructure.QConstruction

end TauCeti
