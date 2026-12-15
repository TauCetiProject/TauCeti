/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Finite resolutions by Ext orthogonals and homological dimension

A uniform bound on the projective dimensions of objects satisfying `W` gives bounded
coresolutions in its positive right Ext orthogonal, provided each object embeds in a member
of that orthogonal. Conversely, a bound on coresolution length by a class gives the same
projective dimension bound on its positive left Ext orthogonal. We also prove the dual
statements for injective dimension and resolutions.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Limits Opposite TauCeti

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (W : ObjectProperty C) {n : ℕ}

/-- If objects satisfying `W` have projective dimension at most `n` and every object embeds in
the positive right Ext orthogonal of `W`, then every object has a length-`n` coresolution in that
orthogonal. -/
theorem hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal
    (hmono : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y), W.positiveExtRightOrthogonal.{w} Y ∧ Mono i)
    (hd : ∀ X : C, W X → HasProjectiveDimensionLE X n) (M : C) :
    W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength n (op M) := by
  suffices ∀ (k : ℕ) (M : C), (∀ j ≥ k, W.extRightOrthogonal.{w} (j + 1) M) →
      W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength k (op M) by
    apply this n M
    intro j hj
    refine extRightOrthogonal_iff.2 fun X hX e ↦ ?_
    have := hd X hX
    exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) (Nat.succ_le_succ hj)
  intro k
  induction k with
  | zero =>
    intro M hM
    exact .zero _ (positiveExtRightOrthogonal_iff.2 fun j ↦ hM j (Nat.zero_le j))
  | succ k ih =>
    intro M hM
    obtain ⟨Y, i, hY, hi⟩ := hmono M
    have hS := cokernelSequence_shortExact i
    exact .succ _ k hS.op hY <|
      ih (cokernel i) fun j hj ↦
        extRightOrthogonal_prop_X₃_of_shortExact hS
          (hM (j + 1) (Nat.succ_le_succ hj))
          (positiveExtRightOrthogonal_iff.1 hY j)

/-- If objects satisfying `W` have injective dimension at most `n` and every object is a
quotient of an object in the positive left Ext orthogonal of `W`, then every object has a
length-`n` resolution in that orthogonal. -/
theorem hasFiniteResolutionOfLength_positiveExtLeftOrthogonal
    (hepi : ∀ M : C, ∃ (Y : C) (p : Y ⟶ M), W.positiveExtLeftOrthogonal.{w} Y ∧ Epi p)
    (hd : ∀ X : C, W X → HasInjectiveDimensionLE X n) (M : C) :
    W.positiveExtLeftOrthogonal.{w}.hasFiniteResolutionOfLength n M := by
  suffices ∀ (k : ℕ) (M : C), (∀ j ≥ k, W.extLeftOrthogonal.{w} (j + 1) M) →
      W.positiveExtLeftOrthogonal.{w}.hasFiniteResolutionOfLength k M by
    apply this n M
    intro j hj
    refine extLeftOrthogonal_iff.2 fun X hX e ↦ ?_
    have := hd X hX
    exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) (Nat.succ_le_succ hj)
  intro k
  induction k with
  | zero =>
    intro M hM
    exact .zero _ (positiveExtLeftOrthogonal_iff.2 fun j ↦ hM j (Nat.zero_le j))
  | succ k ih =>
    intro M hM
    obtain ⟨Y, p, hY, hp⟩ := hepi M
    have hS := kernelSequence_shortExact p
    exact .succ _ k hS hY <|
      ih (kernel p) fun j hj ↦
        extLeftOrthogonal_prop_X₁_of_shortExact hS
          (positiveExtLeftOrthogonal_iff.1 hY j)
          (hM (j + 1) (Nat.succ_le_succ hj))

/-- If every object has a length-`n` coresolution by objects satisfying `W`, then each object
in the positive left Ext orthogonal of `W` has projective dimension at most `n`. -/
theorem hasProjectiveDimensionLE_of_hasFiniteCoresolutionOfLength
    (h : ∀ M : C, W.op.hasFiniteResolutionOfLength n (op M))
    {X : C} (hX : W.positiveExtLeftOrthogonal.{w} X) : HasProjectiveDimensionLE X n := by
  have hExt {k : ℕ} {M : Cᵒᵖ} (hM : W.op.hasFiniteResolutionOfLength k M) :
      ∀ (j : ℕ) (e : Ext.{w} X M.unop (j + k + 1)), e = 0 := by
    induction hM with
    | zero M hM =>
      exact fun j e ↦ extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hX j) hM e
    | succ S k hS h₂ _ ih =>
      intro j e
      obtain ⟨e', rfl⟩ := Ext.covariant_sequence_exact₁ X hS.unop e
        (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hX (j + k + 1)) h₂ _) rfl
      rw [ih j e', Ext.zero_comp]
  refine .mk fun j hj M e ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact hExt (h M) d e

/-- If every object has a length-`n` resolution by objects satisfying `W`, then each object
in the positive right Ext orthogonal of `W` has injective dimension at most `n`. -/
theorem hasInjectiveDimensionLE_of_hasFiniteResolutionOfLength
    (h : ∀ M : C, W.hasFiniteResolutionOfLength n M)
    {X : C} (hX : W.positiveExtRightOrthogonal.{w} X) : HasInjectiveDimensionLE X n := by
  have hExt {k : ℕ} {M : C} (hM : W.hasFiniteResolutionOfLength k M) :
      ∀ (j : ℕ) (e : Ext.{w} M X (j + k + 1)), e = 0 := by
    induction hM with
    | zero M hM =>
      exact fun j e ↦ extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 hX j) hM e
    | succ S k hS h₂ _ ih =>
      intro j e
      obtain ⟨e', rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
        (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 hX (j + k + 1)) h₂ _)
        (Nat.one_add (j + k + 1))
      rw [ih j e', Ext.comp_zero]
  refine .mk fun j hj M e ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact hExt (h M) d e

end CategoryTheory.ObjectProperty
