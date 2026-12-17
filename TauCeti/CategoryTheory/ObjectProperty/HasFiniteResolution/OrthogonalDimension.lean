/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic

/-!
# Finite resolutions by Ext orthogonals and homological dimension

Suppose each object of `W` has projective dimension at most `n` and every object embeds in
an object of the positive right Ext orthogonal of `W`. Then every object admits a length-`n`
coresolution by objects of that orthogonal.

If every object admits a length-`n` coresolution by `W`, then every object in the positive
left Ext orthogonal of `W` has projective dimension at most `n`. We also prove the dual
statements for injective dimension and resolutions.
-/

public section

open CategoryTheory.Limits Opposite TauCeti

universe w v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (W : ObjectProperty C) {n : ℕ}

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

/-- If objects satisfying `W` have projective dimension at most `n` and every object embeds in
the positive right Ext orthogonal of `W`, then every object has a length-`n` coresolution in that
orthogonal. -/
theorem hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal
    (hmono : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y), W.positiveExtRightOrthogonal.{w} Y ∧ Mono i)
    (hd : ∀ X : C, W X → HasProjectiveDimensionLE X n) (M : C) :
    W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength n (op M) := by
  let := HasExt.standard Cᵒᵖ
  rw [← W.positiveExtLeftOrthogonal_op.{w}]
  refine W.op.hasFiniteResolutionOfLength_positiveExtLeftOrthogonal ?_ ?_ (op M)
  · intro X
    obtain ⟨Y, i, hY, hi⟩ := hmono X.unop
    refine ⟨op Y, i.op, ?_, inferInstance⟩
    rwa [W.positiveExtLeftOrthogonal_op.{w}, op_iff, Opposite.unop_op]
  · exact fun X hX ↦ (hasInjectiveDimensionLE_op_iff X.unop n).2 (hd X.unop hX)

/-- If every object has a length-`n` resolution by objects satisfying `W`, then each object
in the positive right Ext orthogonal of `W` has injective dimension at most `n`. -/
theorem hasInjectiveDimensionLE_of_hasFiniteResolutionOfLength
    (h : ∀ M : C, W.hasFiniteResolutionOfLength n M)
    {X : C} (hX : W.positiveExtRightOrthogonal.{w} X) : HasInjectiveDimensionLE X n :=
  .mk fun _ hj M e ↦ extLeftOrthogonal_iff.1
    (W.positiveExtRightOrthogonal.extLeftOrthogonal_of_hasFiniteResolutionOfLength (h M)
      W.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal hj) hX e

/-- If every object has a length-`n` coresolution by objects satisfying `W`, then each object
in the positive left Ext orthogonal of `W` has projective dimension at most `n`. -/
theorem hasProjectiveDimensionLE_of_hasFiniteCoresolutionOfLength
    (h : ∀ M : C, W.op.hasFiniteResolutionOfLength n (op M))
    {X : C} (hX : W.positiveExtLeftOrthogonal.{w} X) : HasProjectiveDimensionLE X n := by
  let := HasExt.standard Cᵒᵖ
  refine (hasInjectiveDimensionLE_op_iff X n).1 <|
    W.op.hasInjectiveDimensionLE_of_hasFiniteResolutionOfLength (fun M ↦ h M.unop) ?_
  rwa [W.positiveExtRightOrthogonal_op.{w}, op_iff, Opposite.unop_op]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The right perpendicular of `add T` supplies length-`n` coresolutions if
`T` has projective dimension at most `n` and every object embeds into that class. -/
theorem hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal_additiveClosure
    {T : C} (hmono : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y),
      (additiveClosure T).positiveExtRightOrthogonal.{w} Y ∧ Mono i)
    (hd : HasProjectiveDimensionLE T n) (M : C) :
    (additiveClosure T).positiveExtRightOrthogonal.{w}.op.hasFiniteResolutionOfLength n (op M) := by
  refine (additiveClosure T).hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal
    hmono (fun X hX ↦ ?_) M
  exact (projectiveDimension_le_iff X n).1
    ((projectiveDimension_le_of_additiveClosure hX).trans ((projectiveDimension_le_iff T n).2 hd))

/-- The left perpendicular of `add T` supplies length-`n` resolutions if
`T` has injective dimension at most `n` and every object is a quotient of that class. -/
theorem hasFiniteResolutionOfLength_positiveExtLeftOrthogonal_additiveClosure
    {T : C} (hepi : ∀ M : C, ∃ (Y : C) (p : Y ⟶ M),
      (additiveClosure T).positiveExtLeftOrthogonal.{w} Y ∧ Epi p)
    (hd : HasInjectiveDimensionLE T n) (M : C) :
    (additiveClosure T).positiveExtLeftOrthogonal.{w}.hasFiniteResolutionOfLength n M := by
  refine (additiveClosure T).hasFiniteResolutionOfLength_positiveExtLeftOrthogonal
    hepi (fun X hX ↦ ?_) M
  exact (injectiveDimension_le_iff X n).1
    ((injectiveDimension_le_of_additiveClosure hX).trans ((injectiveDimension_le_iff T n).2 hd))

end CategoryTheory.ObjectProperty
