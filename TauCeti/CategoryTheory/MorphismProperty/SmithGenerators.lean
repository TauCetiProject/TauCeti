/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.SolutionSetCondition
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Producing generating trivial cofibrations from solution sets

For each boundary test and each square into one of its solutions, factor the
map from the pushout of the square to its lower right corner. The composite
of the cobase change of the boundary with the left factor gives the desired
generator. See T. Beke, *Sheafifiable homotopy model categories*, Theorem 1.7.
-/

public section

universe w u

namespace CategoryTheory

open Limits MorphismProperty

variable {C : Type u} [Category.{w} C] [HasPushouts C]
  (I W : MorphismProperty C) [HasFactorization I.rlp.llp I.rlp]
  [W.HasTwoOutOfThreeProperty]

private lemma factor_square (ht : I.rlp ≤ W) {i f : Arrow C}
    (hi : I i.hom) (hf : W f.hom) (sq : i ⟶ f) :
    ∃ (j : Arrow C) (_ : (W ⊓ I.rlp.llp) j.hom) (a : i ⟶ j) (b : j ⟶ f), a ≫ b = sq := by
  let d := factorizationData I.rlp.llp I.rlp (pushout.desc f.hom sq.right sq.w)
  let j := pushout.inl sq.left i.hom ≫ d.i
  have hj : j ≫ d.p = f.hom := by simp [j, d]
  have hc : I.rlp.llp j := I.rlp.llp.comp_mem _ _
    (of_isPushout (IsPushout.of_hasPushout sq.left i.hom) (I.le_llp_rlp _ hi)) d.hi
  refine ⟨Arrow.mk j, ⟨W.of_postcomp j d.p (ht _ d.hp) (by rwa [hj]), hc⟩,
    Arrow.homMk sq.left (pushout.inr _ _ ≫ d.i) ?_, Arrow.homMk (𝟙 _) d.p ?_, ?_⟩
  · exact pushout.condition_assoc d.i
  · exact (Category.id_comp _).trans hj.symm
  · ext
    · exact Category.comp_id _
    · change (pushout.inr _ _ ≫ d.i) ≫ d.p = _
      rw [Category.assoc, d.fac, pushout.inr_desc]

omit [HasPushouts C] [HasFactorization I.rlp.llp I.rlp] [W.HasTwoOutOfThreeProperty] in
private lemma lift_of_factor {i f j : Arrow C} (a : i ⟶ j) (b : j ⟶ f)
    [HasLiftingProperty j.hom f.hom] :
    ∃ l, i.hom ≫ l = (a ≫ b).left ∧ l ≫ f.hom = (a ≫ b).right := by
  have sq : CommSq b.left j.hom f.hom b.right := ⟨b.w⟩
  exact ⟨a.right ≫ sq.lift, by rw [← Category.assoc, ← a.w, Category.assoc, sq.fac_left]; rfl,
    by rw [Category.assoc, sq.fac_right]; rfl⟩

/-- Smith's generator lemma. A small solution set at every generating cofibration
gives a small family of trivial cofibrations whose right class intersects the weak
equivalences precisely in the trivial fibrations. -/
theorem MorphismProperty.exists_generators_of_solutionSetConditionAt
    [IsSmall.{w} I] (ht : I.rlp ≤ W) (h : SolutionSetConditionAt.{w} W I) :
    ∃ J : MorphismProperty C, IsSmall.{w} J ∧ J ≤ W ⊓ I.rlp.llp ∧ W ⊓ J.rlp ≤ I.rlp := by
  rw [solutionSetConditionAt_iff] at h
  choose P hP hW hs using fun i : I.toSet ↦ h i.val.hom i.property
  let S := Σ i : I.toSet, Σ f : (P i).toSet, (i.val ⟶ f.val)
  choose j hj a b hab using fun s : S ↦ factor_square I W ht
    s.1.property (hW _ _ s.2.1.property) s.2.2
  refine ⟨ofHoms (fun s : S ↦ (j s).hom), inferInstance,
    (ofHoms_le_iff _ _).mpr hj, ?_⟩
  intro X Y p hp A B i hi
  refine ⟨fun {x y} sq ↦ ?_⟩
  let k : I.toSet := ⟨CategoryTheory.Arrow.mk i, hi⟩
  let t : k.val ⟶ CategoryTheory.Arrow.mk p := CategoryTheory.Arrow.homMk x y sq.w
  obtain ⟨_, _, f, hf, u, v, huv⟩ := hs k p hp.1 t
  let s : S := ⟨k, ⟨CategoryTheory.Arrow.mk f, hf⟩, u⟩
  have : HasLiftingProperty (j s).hom (CategoryTheory.Arrow.mk p).hom := hp.2 (j s).hom (.mk s)
  obtain ⟨l, hl, hr⟩ := lift_of_factor (a s) (b s ≫ v)
  have he : a s ≫ b s ≫ v = t := by rw [← Category.assoc, hab]; exact huv
  rw [he] at hl hr
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := hr }⟩⟩

end CategoryTheory
