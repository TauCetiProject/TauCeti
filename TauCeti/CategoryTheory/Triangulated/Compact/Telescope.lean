/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.CategoryTheory.Preadditive.Compact
public import TauCeti.CategoryTheory.Preadditive.Telescope

import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Morphisms from a compact object to a sequential homotopy colimit

Let `D : ℕ ⥤ C` be a sequential diagram in a triangulated category, and let `H` be a homotopy
colimit of `D`. Thus `H` is the cone of the telescope map `∐ D.obj ⟶ ∐ D.obj`
(`CategoryTheory.Functor.telescopeMap`), which is the identity minus the transition maps. Let `K` be
a compact object. This file proves that the group of morphisms from `K` to `H` is the colimit of the
groups of morphisms from `K` to the stages: each morphism `K ⟶ H` factors through a stage, and a
morphism from `K` to a stage that becomes zero in `H` is zero in a later stage.

As a consequence, a compact homotopy colimit is a retract of a stage. Fargues and Scholze use this
step to show that a resolution by generated objects can be replaced by a finite part of it.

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

universe v u

namespace TauCeti.IsCompactForCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] {K : C} {D : ℕ ⥤ C} [HasCoproduct D.obj]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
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
    let adj : shiftFunctor C (-1 : ℤ) ⊣ shiftFunctor C (1 : ℤ) :=
      (shiftEquiv' C (-1 : ℤ) 1 (by simp)).toAdjunction
    -- The adjunction moves the shift from the telescope map to the compact object.
    have h₁ := congrArg (adj.homEquiv K (∐ D.obj)).symm h₀
    rw [adj.homEquiv_naturality_right_symm, adj.homAddEquiv_symm_zero] at h₁
    refine (adj.homEquiv K (∐ D.obj)).symm.injective ?_
    rw [adj.homAddEquiv_symm_zero]
    exact Functor.eq_zero_of_comp_telescopeMap_eq_zero
      (fun _ hu ↦ (hK.shift (-1 : ℤ)).eq_zero_of_comp_π hu) h₁
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₃ _ hT g hδ
  obtain ⟨a, rfl⟩ := hK.sigmaComparisonAddHom_surjective D.obj w
  obtain ⟨n, h, hn⟩ := exists_sigmaComparisonAddHom_comp_eq_comp_ι_comp
    (comp_distTriang_mor_zero₁₂ _ hT) a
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
  have hlt (k : ℕ) (hk : k < n) : v ≫ Sigma.π D.obj k = 0 :=
    Functor.comp_π_eq_zero_of_comp_telescopeMap fun i hi ↦ by
      rw [← Category.assoc, ← hv, Category.assoc, Sigma.ι_π_of_ne D.obj (by omega), comp_zero]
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

end TauCeti.IsCompactForCoproducts
