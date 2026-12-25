/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Factoring the graph of a map of simplicial sets over a base

Let `f : X ⟶ Y` be a map over `S`, and let `W` and `F` be two classes of maps such that every map
factors as a map in `W` followed by one in `F`. Suppose that `F` contains `X ⟶ S` and `Y ⟶ S` and
is stable under base change and composition, and that every map to `X` in `F` with a section in `W`
is a trivial fibration. Then factoring the graph `X ⟶ X ×_S Y` of `f` gives a common replacement
`T` of `X` and `Y` over `S`, whose first projection `T ⟶ X` is a trivial fibration with a section
recovering `f` (`SSet.HasGraphFactorization`, `SSet.hasGraphFactorization_of_hasFactorization`).

This is used for the right and the left anodyne extensions in
`TauCeti/AlgebraicTopology/Quasicategory/RightFibration/Whitehead.lean`. For the anodyne extensions
and the Kan fibrations, the factorization is `SSet.exists_graph_factorization` below. It is used in
`TauCeti/AlgebraicTopology/SimplicialSet/Fiber/HomotopyEquivalence.lean` and
`TauCeti/AlgebraicTopology/SimplicialSet/KanComplex/Whitehead.lean`.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y}

/-- A common replacement `T` of the source and the target of a map `f : X ⟶ Y` over `S`: the first
leg `a : T ⟶ X` is a trivial fibration with a section `i` in `W`, the second leg `b : T ⟶ Y` lies in
`F`, and `f` is recovered as `i ≫ b`. -/
def HasGraphFactorization (W F : MorphismProperty SSet.{u})
    (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∃ (T : SSet.{u}) (i : X ⟶ T) (a : T ⟶ X) (b : T ⟶ Y),
    i ≫ a = 𝟙 X ∧ i ≫ b = f ∧ b ≫ q = a ≫ p ∧ (monomorphisms SSet.{u}).rlp a ∧ W i ∧ F b

/-- A graph factorization consists of a simplicial set `T` with maps `i`, `a` and `b` as described
in `SSet.HasGraphFactorization`. -/
lemma hasGraphFactorization_iff {W F : MorphismProperty SSet.{u}} :
    HasGraphFactorization W F p q f ↔
      ∃ (T : SSet.{u}) (i : X ⟶ T) (a : T ⟶ X) (b : T ⟶ Y),
        i ≫ a = 𝟙 X ∧ i ≫ b = f ∧ b ≫ q = a ≫ p ∧ (monomorphisms SSet.{u}).rlp a ∧ W i ∧ F b :=
  Iff.rfl

/-- Suppose that every map factors as a map in `W` followed by one in `F`, as for a weak
factorization system, and that `F` is stable under base change and composition. Then a map `f` over
`S` between objects whose maps to `S` lie in `F` has a graph factorization, obtained by factoring
the graph `X ⟶ X ×_S Y` of `f`. The hypothesis `htriv` says that a map to `X` in `F` with a section
in `W` is a trivial fibration. -/
theorem hasGraphFactorization_of_hasFactorization (W F : MorphismProperty SSet.{u})
    [HasFactorization W F] [F.IsStableUnderBaseChange] [F.IsStableUnderComposition]
    (hp : F p) (hq : F q) (hf : f ≫ q = p)
    (htriv : ∀ {T : SSet.{u}} (a : T ⟶ X), F a → ∀ i : X ⟶ T, W i →
      i ≫ a = 𝟙 X → (monomorphisms SSet.{u}).rlp a) :
    HasGraphFactorization W F p q f := by
  let d := factorizationData W F
    (pullback.lift (𝟙 X) f ((Category.id_comp p).trans hf.symm))
  have ha : d.i ≫ d.p ≫ pullback.fst p q = 𝟙 X := by
    rw [← Category.assoc, d.fac, pullback.lift_fst]
  exact ⟨d.Z, d.i, d.p ≫ pullback.fst p q, d.p ≫ pullback.snd p q, ha,
    by rw [← Category.assoc, d.fac, pullback.lift_snd],
    by rw [Category.assoc, Category.assoc, pullback.condition],
    htriv _ (F.comp_mem _ _ d.hp (F.pullback_fst p q hq)) _ d.hi ha, d.hi,
    F.comp_mem _ _ d.hp (F.pullback_snd p q hp)⟩

open modelCategoryQuillen in
/-- Factoring the graph of a map over `S` between Kan fibrations, with source a Kan complex, gives a
common replacement. The first projection is a trivial fibration, with an anodyne section
recovering `f`, and the second projection is a Kan fibration. -/
theorem exists_graph_factorization [KanComplex X] [Fibration p] [Fibration q] (hf : f ≫ q = p) :
    ∃ (T : SSet.{u}) (i : X ⟶ T) (a : T ⟶ X) (b : T ⟶ Y),
      i ≫ a = 𝟙 X ∧ i ≫ b = f ∧ b ≫ q = a ≫ p ∧
        (monomorphisms SSet.{u}).rlp a ∧ anodyneExtensions i ∧ Fibration b := by
  obtain ⟨T, i, a, b, hia, hib, w, ha, hi, hb⟩ :=
    hasGraphFactorization_of_hasFactorization anodyneExtensions (fibrations SSet.{u})
      (mem_fibrations p) (mem_fibrations q) hf fun a ha i hi hia ↦ by
        have : Fibration a := ⟨ha⟩
        exact rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp hi.isWeakHomotopyEquivalence hia
  exact ⟨T, i, a, b, hia, hib, w, ha, hi, ⟨hb⟩⟩

end SSet
