/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Duality

/-!
# Ext and the additive closure of an object

Vanishing of Ext against one object tests vanishing against all retracts of its finite
powers. Thus self-orthogonality passes to the whole additive closure, and replacing a
generator of that closure preserves both homological dimensions.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] {T M : C}

section Ext

variable [HasExt.{w} C] {i : ℕ}

/-- Right orthogonality to `add T` in one degree can be tested on `T`. -/
@[simp]
theorem extRightOrthogonal_additiveClosure_iff :
    (additiveClosure T).extRightOrthogonal.{w} i M ↔ Subsingleton (Ext.{w} T M i) := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 (extRightOrthogonal_iff.1 h
    (additiveClosure_self T)), fun h ↦ ?_⟩
  have hT : additiveClosure T ≤ (ObjectProperty.singleton M).extLeftOrthogonal.{w} i := by
    refine additiveClosure_le_iff.2 (extLeftOrthogonal_iff.2 ?_)
    intro Y hY e
    obtain rfl := (singleton_iff M Y).1 hY
    exact h.elim _ _
  exact extRightOrthogonal_iff.2 fun X hX ↦
    extLeftOrthogonal_iff.1 (hT X hX) ((singleton_iff M M).2 rfl)

/-- Left orthogonality to `add T` in one degree can be tested on `T`. -/
@[simp]
theorem extLeftOrthogonal_additiveClosure_iff :
    (additiveClosure T).extLeftOrthogonal.{w} i M ↔ Subsingleton (Ext.{w} M T i) := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 (extLeftOrthogonal_iff.1 h
    (additiveClosure_self T)), fun h ↦ ?_⟩
  have hT : additiveClosure T ≤ (ObjectProperty.singleton M).extRightOrthogonal.{w} i := by
    refine additiveClosure_le_iff.2 (extRightOrthogonal_iff.2 ?_)
    intro Y hY e
    obtain rfl := (singleton_iff M Y).1 hY
    exact h.elim _ _
  exact extLeftOrthogonal_iff.2 fun X hX ↦
    extRightOrthogonal_iff.1 (hT X hX) ((singleton_iff M M).2 rfl)

/-- Positive self-Ext vanishes on the whole additive closure exactly when it vanishes
on its generator. -/
theorem additiveClosure_le_positiveExtRightOrthogonal_iff :
    additiveClosure T ≤ (additiveClosure T).positiveExtRightOrthogonal.{w} ↔
      ∀ i : ℕ, Subsingleton (Ext.{w} T T (i + 1)) := by
  simp only [additiveClosure_le_iff, positiveExtRightOrthogonal_iff,
    extRightOrthogonal_additiveClosure_iff]

/-- The additive closure of `T` is left orthogonal to itself in positive degrees
exactly when the positive self-Ext groups of `T` vanish. -/
theorem additiveClosure_le_positiveExtLeftOrthogonal_iff :
    additiveClosure T ≤ (additiveClosure T).positiveExtLeftOrthogonal.{w} ↔
      ∀ i : ℕ, Subsingleton (Ext.{w} T T (i + 1)) := by
  simp only [additiveClosure_le_iff, positiveExtLeftOrthogonal_iff,
    extLeftOrthogonal_additiveClosure_iff]

end Ext

/-- A summand of a finite power has projective dimension bounded by that of the generator. -/
theorem projectiveDimension_le_of_additiveClosure (h : additiveClosure T M) :
    projectiveDimension M ≤ projectiveDimension T := by
  let := HasExt.standard C
  refine projectiveDimension_le_projectiveDimension_iff.2 fun n hn ↦ ?_
  refine HasProjectiveDimensionLT.mk ?_
  intro i hi Y
  exact extRightOrthogonal_iff.1 (extRightOrthogonal_additiveClosure_iff.2
    (HasProjectiveDimensionLT.subsingleton T n i hi Y)) h

/-- A summand of a finite power has injective dimension bounded by that of the generator. -/
theorem injectiveDimension_le_of_additiveClosure (h : additiveClosure T M) :
    injectiveDimension M ≤ injectiveDimension T := by
  rw [← projectiveDimension_op, ← projectiveDimension_op T]
  exact projectiveDimension_le_of_additiveClosure
    ((𝟭 Cᵒᵖ).additiveClosure_obj_op_iff.2 h)

/-- A projective dimension bound on an object holds throughout its additive closure. -/
theorem hasProjectiveDimensionLE_of_additiveClosure {n : ℕ} (hd : HasProjectiveDimensionLE T n)
    (X : C) (hX : additiveClosure T X) : HasProjectiveDimensionLE X n :=
  (projectiveDimension_le_iff X n).1
    ((projectiveDimension_le_of_additiveClosure hX).trans ((projectiveDimension_le_iff T n).2 hd))

/-- An injective dimension bound on an object holds throughout its additive closure. -/
theorem hasInjectiveDimensionLE_of_additiveClosure {n : ℕ} (hd : HasInjectiveDimensionLE T n)
    (X : C) (hX : additiveClosure T X) : HasInjectiveDimensionLE X n :=
  (injectiveDimension_le_iff X n).1
    ((injectiveDimension_le_of_additiveClosure hX).trans ((injectiveDimension_le_iff T n).2 hd))

/-- Equal additive closures give equal projective dimensions. -/
theorem projectiveDimension_eq_of_additiveClosure_eq (h : additiveClosure T = additiveClosure M) :
    projectiveDimension T = projectiveDimension M :=
  le_antisymm (projectiveDimension_le_of_additiveClosure (additiveClosure_le_iff.1 h.le))
    (projectiveDimension_le_of_additiveClosure (additiveClosure_le_iff.1 h.ge))

/-- Equal additive closures give equal injective dimensions. -/
theorem injectiveDimension_eq_of_additiveClosure_eq (h : additiveClosure T = additiveClosure M) :
    injectiveDimension T = injectiveDimension M :=
  le_antisymm (injectiveDimension_le_of_additiveClosure (additiveClosure_le_iff.1 h.le))
    (injectiveDimension_le_of_additiveClosure (additiveClosure_le_iff.1 h.ge))

/-- A projective dimension bound passes to any generator of the same additive closure. -/
theorem hasProjectiveDimensionLE_of_additiveClosure_eq {n : ℕ} (hd : HasProjectiveDimensionLE T n)
    (h : additiveClosure T = additiveClosure M) : HasProjectiveDimensionLE M n :=
  hasProjectiveDimensionLE_of_additiveClosure hd M (additiveClosure_le_iff.1 h.ge)

/-- An injective dimension bound passes to any generator of the same additive closure. -/
theorem hasInjectiveDimensionLE_of_additiveClosure_eq {n : ℕ} (hd : HasInjectiveDimensionLE T n)
    (h : additiveClosure T = additiveClosure M) : HasInjectiveDimensionLE M n :=
  hasInjectiveDimensionLE_of_additiveClosure hd M (additiveClosure_le_iff.1 h.ge)

end TauCeti
