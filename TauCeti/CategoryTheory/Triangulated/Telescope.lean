/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Preadditive.Compact
public import TauCeti.CategoryTheory.Preadditive.Telescope

/-!
# Morphisms from a compact object to a sequential homotopy colimit

Let `D : ℕ ⥤ C` be a sequential diagram in a triangulated category, and let `H` be a homotopy
colimit of `D`. Thus `H` is the cone of the telescope map `∐ D.obj ⟶ ∐ D.obj`, which is the
identity minus the transition maps. Let `K` be a compact object. This file proves that the group of
morphisms from `K` to `H` is the colimit of the groups of morphisms from `K` to the stages: each
morphism `K ⟶ H` factors through a stage, and a morphism from `K` to a stage that becomes zero in
`H` is zero in a later stage.

As a consequence, a compact homotopy colimit is a retract of a stage. Fargues and Scholze use this
step to show that a resolution by generated objects can be replaced by a finite part of it.

## Main definitions

* `CategoryTheory.Functor.telescopeMap`: the telescope map of a sequential diagram.

## Main results

* `TauCeti.IsCompactForCoproducts.exists_eq_comp_telescope`: the factorization through a stage.
* `TauCeti.IsCompactForCoproducts.exists_comp_map_eq_zero`: the vanishing in a later stage.
* `TauCeti.IsCompactForCoproducts.exists_retract_of_telescope`: a compact homotopy colimit is a
  retract of a stage.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions VIII.5.8 and VIII.5.17](https://arxiv.org/abs/2102.13459)
* [Stacks: Derived Categories, Section 13.33, Tag 0A5K](https://stacks.math.columbia.edu/tag/0A5K)
-/

public section

open CategoryTheory Limits Pretriangulated

universe v u w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] (D : ℕ ⥤ C) [HasCoproduct D.obj]

/-- The telescope map of a sequential diagram: the identity minus the transition maps. -/
noncomputable def telescopeMap : ∐ D.obj ⟶ ∐ D.obj :=
  Sigma.desc fun i ↦ Sigma.ι D.obj i -
    D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1)

/-- On each summand, the telescope map subtracts the transition to the next stage. -/
@[reassoc (attr := simp)]
theorem ι_telescopeMap (i : ℕ) : Sigma.ι D.obj i ≫ D.telescopeMap =
    Sigma.ι D.obj i - D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1) :=
  Sigma.ι_comp_desc _ _

/-- The telescope map is the first map of the telescope short complex. -/
theorem telescopeShortComplex_f_eq_telescopeMap (c : Cocone D) :
    (D.telescopeShortComplex c).f = eqToHom (D.telescopeShortComplex_X₁ c) ≫ D.telescopeMap ≫
      eqToHom (D.telescopeShortComplex_X₂ c).symm :=
  D.telescopeShortComplex_f c

/-- The first component of the telescope map is the projection to the first stage. -/
@[reassoc]
theorem telescopeMap_π_zero : D.telescopeMap ≫ Sigma.π D.obj 0 = Sigma.π D.obj 0 := by
  apply Sigma.hom_ext
  intro i
  rw [ι_telescopeMap_assoc, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_π_of_ne D.obj i.succ_ne_zero, comp_zero, sub_zero]

/-- The components of the telescope map at the later stages. -/
@[reassoc]
theorem telescopeMap_π_succ (m : ℕ) : D.telescopeMap ≫ Sigma.π D.obj (m + 1) =
    Sigma.π D.obj (m + 1) - Sigma.π D.obj m ≫ D.map (homOfLE (m.le_add_right 1)) := by
  apply Sigma.hom_ext
  intro i
  rw [ι_telescopeMap_assoc, Preadditive.sub_comp, Category.assoc, Preadditive.comp_sub]
  congr 1
  by_cases h : i = m
  · subst h
    simp
  · rw [Sigma.ι_π_of_ne D.obj (fun h' ↦ h (Nat.succ_injective h')), comp_zero,
      Sigma.ι_π_of_ne_assoc D.obj h, zero_comp]

end CategoryTheory.Functor

namespace TauCeti.IsCompactForCoproducts

open CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] {K : C}

/-- A morphism from a compact object to a coproduct is a finite sum of morphisms through the
summands. The index type can be in any universe if it is equivalent to a type in the universe of the
morphisms. An example is `ℕ`. -/
theorem sigmaComparisonAddHom_surjective (hK : IsCompactForCoproducts K) {J : Type w}
    [Small.{v} J] (X : J → C) [HasCoproduct X] :
    Function.Surjective (sigmaComparisonAddHom K X) := by
  classical
  intro u
  let e := (equivShrink.{v} J).symm
  have : HasCoproduct (X ∘ e) := hasCoproduct_of_equiv_of_iso _ _ e fun _ ↦ Iso.refl _
  obtain ⟨a, ha⟩ := (isCompactForCoproducts_iff_surjective K).mp hK _ (X ∘ e)
    (u ≫ (Sigma.reindex e X).inv)
  have key (a : DirectSum (Shrink.{v} J) fun j ↦ (K ⟶ (X ∘ e) j)) : ∃ b,
      sigmaComparisonAddHom K X b =
        sigmaComparisonAddHom K (X ∘ e) a ≫ (Sigma.reindex e X).hom := by
    induction a using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of j f => exact ⟨DirectSum.of (fun j ↦ K ⟶ X j) (e j) f, by
      rw [sigmaComparisonAddHom_of]
      refine Eq.trans ?_ (congrArg (· ≫ (Sigma.reindex e X).hom)
        (sigmaComparisonAddHom_of K (X ∘ e) j f)).symm
      simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [_root_.map_add, _root_.map_add, Preadditive.add_comp, ha, hb]⟩
  obtain ⟨b, hb⟩ := key a
  exact ⟨b, by rw [hb, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- A morphism from a compact object to a coproduct is zero if its components are zero. -/
theorem eq_zero_of_comp_π (hK : IsCompactForCoproducts K) {J : Type w} [Small.{v} J]
    [DecidableEq J] {X : J → C} [HasCoproduct X] {u : K ⟶ ∐ X}
    (h : ∀ j, u ≫ Sigma.π X j = 0) : u = 0 := by
  obtain ⟨a, rfl⟩ := hK.sigmaComparisonAddHom_surjective X u
  have ha : a = 0 := DFinsupp.ext fun j ↦ (sigmaComparisonAddHom_comp_π K X a j).symm.trans (h j)
  rw [ha, _root_.map_zero]

section Telescope

variable {D : ℕ ⥤ C} [HasCoproduct D.obj]

/-- Composition with the telescope map is injective on the morphisms from a compact object. -/
private theorem eq_zero_of_comp_telescopeMap (hK : ∀ u : K ⟶ ∐ D.obj,
    (∀ j, u ≫ Sigma.π D.obj j = 0) → u = 0) {u : K ⟶ ∐ D.obj} (h : u ≫ D.telescopeMap = 0) :
    u = 0 := by
  refine hK u fun j ↦ ?_
  induction j with
  | zero => rw [← D.telescopeMap_π_zero, reassoc_of% h, zero_comp]
  | succ m ih =>
    have hm := congrArg (· ≫ Sigma.π D.obj (m + 1)) h
    simpa [D.telescopeMap_π_succ, reassoc_of% ih] using hm

/-- The stages of a telescope are compatible with the transition maps. -/
private theorem map_ι_comp {H : C} {p : ∐ D.obj ⟶ H} (hp : D.telescopeMap ≫ p = 0) {n m : ℕ}
    (hnm : n ≤ m) : D.map (homOfLE hnm) ≫ Sigma.ι D.obj m ≫ p = Sigma.ι D.obj n ≫ p := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have h := congrArg (Sigma.ι D.obj m ≫ ·) hp
    rw [ι_telescopeMap_assoc, comp_zero, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h
    rw [← ih, h, ← Category.assoc (D.map _) (D.map _), ← D.map_comp, homOfLE_comp]

/-- A finite family of morphisms to the stages has the same image in the homotopy colimit as one
morphism to a stage. -/
private theorem exists_eq_comp_ι_comp {H : C} {p : ∐ D.obj ⟶ H} (hp : D.telescopeMap ≫ p = 0)
    (a : DirectSum ℕ fun n ↦ (K ⟶ D.obj n)) : ∃ (n : ℕ) (h : K ⟶ D.obj n),
      sigmaComparisonAddHom K D.obj a ≫ p = h ≫ Sigma.ι D.obj n ≫ p := by
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of n h => exact ⟨n, h, by simp⟩
  | add a b ha hb =>
    obtain ⟨n, h, hn⟩ := ha
    obtain ⟨m, k, hm⟩ := hb
    refine ⟨max n m, h ≫ D.map (homOfLE (le_max_left n m)) +
      k ≫ D.map (homOfLE (le_max_right n m)), ?_⟩
    rw [_root_.map_add, Preadditive.add_comp, hn, hm, Preadditive.add_comp, Category.assoc,
      Category.assoc, map_ι_comp hp, map_ι_comp hp]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {H : C} {p : ∐ D.obj ⟶ H} {δ : H ⟶ (∐ D.obj)⟦(1 : ℤ)⟧}

/-- **Factorization through a stage.** Let `H` be a homotopy colimit of the sequential diagram `D`,
and let `K` be a compact object. Then each morphism `K ⟶ H` factors through a stage. -/
theorem exists_eq_comp_telescope (hK : IsCompactForCoproducts K)
    (hT : Triangle.mk D.telescopeMap p δ ∈ distTriang C) (g : K ⟶ H) :
    ∃ (n : ℕ) (h : K ⟶ D.obj n), g = h ≫ Sigma.ι D.obj n ≫ p := by
  have hδ : g ≫ δ = 0 := by
    have h₀ : (g ≫ δ) ≫ D.telescopeMap⟦(1 : ℤ)⟧' = 0 := by
      rw [Category.assoc, show δ ≫ D.telescopeMap⟦(1 : ℤ)⟧' = 0 from
        comp_distTriang_mor_zero₃₁ _ hT, comp_zero]
    let e := (shiftFunctorCompIsoId C (1 : ℤ) (-1) (by simp)).hom
    have h₁ : ((g ≫ δ)⟦(-1 : ℤ)⟧' ≫ e.app _) ≫ D.telescopeMap = 0 := by
      have he := e.naturality D.telescopeMap
      rw [Functor.id_map, Functor.comp_map] at he
      rw [Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp, h₀, Functor.map_zero,
        zero_comp]
    have h₂ := eq_zero_of_comp_telescopeMap (fun u hu ↦ (hK.shift (-1 : ℤ)).eq_zero_of_comp_π hu) h₁
    have h₃ : (g ≫ δ)⟦(-1 : ℤ)⟧' = 0 := (cancel_mono (e.app _)).mp (h₂.trans zero_comp.symm)
    exact (shiftFunctor C (-1 : ℤ)).map_injective (h₃.trans (Functor.map_zero _ _ _).symm)
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₃ _ hT g hδ
  obtain ⟨a, rfl⟩ := hK.sigmaComparisonAddHom_surjective D.obj w
  obtain ⟨n, h, hn⟩ := exists_eq_comp_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) a
  exact ⟨n, h, hw.trans hn⟩

/-- **Vanishing in a later stage.** Let `H` be a homotopy colimit of the sequential diagram `D`,
and let `K` be a compact object. If a morphism from `K` to a stage is zero in `H`, then it is zero
in a later stage. -/
theorem exists_comp_map_eq_zero (hK : IsCompactForCoproducts K)
    (hT : Triangle.mk D.telescopeMap p δ ∈ distTriang C) {n : ℕ} (h : K ⟶ D.obj n)
    (h₀ : h ≫ Sigma.ι D.obj n ≫ p = 0) :
    ∃ (m : ℕ) (hnm : n ≤ m), h ≫ D.map (homOfLE hnm) = 0 := by
  obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ _ hT (h ≫ Sigma.ι D.obj n) (by simpa using h₀)
  replace hv : h ≫ Sigma.ι D.obj n = v ≫ D.telescopeMap := hv
  have hlt (k : ℕ) (hk : k < n) : v ≫ Sigma.π D.obj k = 0 := by
    have hvk := congrArg (· ≫ Sigma.π D.obj k) hv
    simp only [Category.assoc, Sigma.ι_π_of_ne D.obj hk.ne', comp_zero] at hvk
    induction k with
    | zero => rw [hvk, D.telescopeMap_π_zero]
    | succ k ih =>
      have := ih (by omega) (by
        rw [← Category.assoc, ← hv, Category.assoc, Sigma.ι_π_of_ne D.obj (by omega), comp_zero])
      rw [D.telescopeMap_π_succ, Preadditive.comp_sub, reassoc_of% this, zero_comp, sub_zero] at hvk
      exact hvk.symm
  have hn : v ≫ Sigma.π D.obj n = h := by
    have hvn := congrArg (· ≫ Sigma.π D.obj n) hv
    simp only [Category.assoc, Sigma.ι_π_eq_id, Category.comp_id] at hvn
    cases n with
    | zero => rw [hvn, D.telescopeMap_π_zero]
    | succ k =>
      rw [hvn, D.telescopeMap_π_succ, Preadditive.comp_sub, reassoc_of% hlt k k.lt_succ_self,
        zero_comp, sub_zero]
  have hge (m : ℕ) (hnm : n ≤ m) : v ≫ Sigma.π D.obj m = h ≫ D.map (homOfLE hnm) := by
    induction m, hnm using Nat.le_induction with
    | base => simpa using hn
    | succ m hnm ih =>
      have hvm := congrArg (· ≫ Sigma.π D.obj (m + 1)) hv
      simp only [Category.assoc, Sigma.ι_π_of_ne D.obj (show n ≠ m + 1 by omega), comp_zero,
        D.telescopeMap_π_succ, Preadditive.comp_sub] at hvm
      rw [sub_eq_zero.mp hvm.symm, reassoc_of% ih, ← D.map_comp, homOfLE_comp]
  classical
  obtain ⟨a, rfl⟩ := hK.sigmaComparisonAddHom_surjective D.obj v
  obtain ⟨m, hm⟩ := (a.support ∪ Finset.range n).exists_notMem
  rw [Finset.mem_union, not_or, Finset.mem_range, not_lt, DFinsupp.notMem_support_iff] at hm
  exact ⟨m, hm.2, by rw [← hge m hm.2, sigmaComparisonAddHom_comp_π, hm.1]⟩

/-- **A compact homotopy colimit is a retract of a stage.** -/
theorem exists_retract_of_telescope (hH : IsCompactForCoproducts H)
    (hT : Triangle.mk D.telescopeMap p δ ∈ distTriang C) :
    ∃ n : ℕ, Nonempty (Retract H (D.obj n)) := by
  obtain ⟨n, h, hn⟩ := hH.exists_eq_comp_telescope hT (𝟙 H)
  exact ⟨n, ⟨⟨h, Sigma.ι D.obj n ≫ p, hn.symm⟩⟩⟩

end Telescope

end TauCeti.IsCompactForCoproducts
