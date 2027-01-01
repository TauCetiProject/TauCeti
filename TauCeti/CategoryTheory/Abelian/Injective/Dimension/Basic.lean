/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Opposite
public import TauCeti.CategoryTheory.ObjectProperty.OfObjOn

import TauCeti.Algebra.Homology.Ext.Opposite

/-!
# Global symmetry of projective and injective dimension bounds

In an abelian category `C`, `HasProjectiveDimensionLT X n` fixes `X` and expresses the vanishing
of `Abelian.Ext X Y i` for every `Y` and `n ≤ i`, while `HasInjectiveDimensionLT Y n` fixes `Y`
and expresses the vanishing of `Abelian.Ext X Y i` for every `X` and `n ≤ i`. Quantifying
universally over all objects of `C` therefore identifies uniform bounds on projective and
injective dimension.

## Main results

* `TauCeti.hasInjectiveDimensionLE_of_forall_hasProjectiveDimensionLE` and
  `TauCeti.hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE`: a uniform projective
  (resp. injective) dimension bound on all objects implies the same injective (resp. projective)
  dimension bound.
* `TauCeti.forall_hasProjectiveDimensionLT_iff_forall_hasInjectiveDimensionLT` and
  `TauCeti.forall_hasProjectiveDimensionLE_iff_forall_hasInjectiveDimensionLE`: uniform projective
  and injective dimension bounds on all objects of `C` are equivalent.
* `CategoryTheory.hasProjectiveDimensionLT_op_iff`, `CategoryTheory.projectiveDimension_op`,
  `CategoryTheory.hasInjectiveDimensionLT_op_iff`, `CategoryTheory.hasProjectiveDimensionLE_op_iff`,
  `CategoryTheory.hasInjectiveDimensionLE_op_iff`, and `CategoryTheory.injectiveDimension_op`:
  opposite duality between projective and injective dimensions.
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C]

/-- If every object of an abelian category has projective dimension `< n`, then every object has
injective dimension `< n`. -/
theorem hasInjectiveDimensionLT_of_forall_hasProjectiveDimensionLT {n : ℕ}
    (hn : ∀ X : C, HasProjectiveDimensionLT X n) (Y : C) : HasInjectiveDimensionLT Y n := by
  let := HasExt.standard C
  exact .mk fun i hi X e ↦ have := hn X; e.eq_zero_of_hasProjectiveDimensionLT n hi

/-- If every object of an abelian category has injective dimension `< n`, then every object has
projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_forall_hasInjectiveDimensionLT {n : ℕ}
    (hn : ∀ Y : C, HasInjectiveDimensionLT Y n) (X : C) : HasProjectiveDimensionLT X n := by
  let := HasExt.standard C
  exact .mk fun i hi Y e ↦ have := hn Y; e.eq_zero_of_hasInjectiveDimensionLT n hi

/-- Every object of an abelian category has projective dimension `< n` iff every object has
injective dimension `< n`. -/
theorem forall_hasProjectiveDimensionLT_iff_forall_hasInjectiveDimensionLT (n : ℕ) :
    (∀ X : C, HasProjectiveDimensionLT X n) ↔ ∀ Y : C, HasInjectiveDimensionLT Y n :=
  ⟨hasInjectiveDimensionLT_of_forall_hasProjectiveDimensionLT,
    hasProjectiveDimensionLT_of_forall_hasInjectiveDimensionLT⟩

/-- If every object of an abelian category has projective dimension `≤ n`, then every object has
injective dimension `≤ n`. -/
theorem hasInjectiveDimensionLE_of_forall_hasProjectiveDimensionLE {n : ℕ}
    (hn : ∀ X : C, HasProjectiveDimensionLE X n) (Y : C) : HasInjectiveDimensionLE Y n :=
  hasInjectiveDimensionLT_of_forall_hasProjectiveDimensionLT hn Y

/-- If every object of an abelian category has injective dimension `≤ n`, then every object has
projective dimension `≤ n`. -/
theorem hasProjectiveDimensionLE_of_forall_hasInjectiveDimensionLE {n : ℕ}
    (hn : ∀ Y : C, HasInjectiveDimensionLE Y n) (X : C) : HasProjectiveDimensionLE X n :=
  hasProjectiveDimensionLT_of_forall_hasInjectiveDimensionLT hn X

/-- Every object of an abelian category has projective dimension `≤ n` iff every object has
injective dimension `≤ n`. -/
theorem forall_hasProjectiveDimensionLE_iff_forall_hasInjectiveDimensionLE (n : ℕ) :
    (∀ X : C, HasProjectiveDimensionLE X n) ↔ ∀ Y : C, HasInjectiveDimensionLE Y n :=
  forall_hasProjectiveDimensionLT_iff_forall_hasInjectiveDimensionLT (n + 1)

end TauCeti

namespace CategoryTheory

open Opposite Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- Opposite objects have the same projective dimension bounds as the original objects have
injective dimension bounds. -/
@[simp]
theorem hasProjectiveDimensionLT_op_iff (X : C) (n : ℕ) :
    HasProjectiveDimensionLT (op X) n ↔ HasInjectiveDimensionLT X n := by
  let := HasExt.standard C
  let := HasExt.standard Cᵒᵖ
  simp only [hasProjectiveDimensionLT_iff, hasInjectiveDimensionLT_iff]
  constructor
  · intro h i hi Y a
    apply (Ext.opAddEquiv Y X i).injective
    rw [map_zero]
    exact h i hi _
  · intro h i hi Y a
    apply (Ext.opAddEquiv Y.unop X i).symm.injective
    rw [map_zero]
    exact h i hi _

/-- The projective dimension of the opposite object is the injective dimension of the object. -/
@[simp]
theorem projectiveDimension_op (X : C) :
    projectiveDimension (op X) = injectiveDimension X := by
  simp only [projectiveDimension, injectiveDimension, hasProjectiveDimensionLT_op_iff]

/-- Opposite objects have the same injective dimension bounds as the original objects have
projective dimension bounds. -/
@[simp]
theorem hasInjectiveDimensionLT_op_iff (X : C) (n : ℕ) :
    HasInjectiveDimensionLT (op X) n ↔ HasProjectiveDimensionLT X n := by
  let := HasExt.standard C
  let := HasExt.standard Cᵒᵖ
  simp only [hasInjectiveDimensionLT_iff, hasProjectiveDimensionLT_iff]
  refine ⟨fun h i hi Y e ↦ ?_, fun h i hi Y e ↦ ?_⟩
  · apply (Ext.opAddEquiv X Y i).injective
    rw [map_zero]
    exact h i hi _
  · apply (Ext.opAddEquiv X Y.unop i).symm.injective
    rw [map_zero]
    exact h i hi _

/-- Opposite objects have the same projective dimension bounds `≤ n` as the original objects have
injective dimension bounds `≤ n`. -/
theorem hasProjectiveDimensionLE_op_iff (X : C) (n : ℕ) :
    HasProjectiveDimensionLE (op X) n ↔ HasInjectiveDimensionLE X n :=
  hasProjectiveDimensionLT_op_iff X (n + 1)

/-- Opposite objects have the same injective dimension bounds `≤ n` as the original objects have
projective dimension bounds `≤ n`. -/
theorem hasInjectiveDimensionLE_op_iff (X : C) (n : ℕ) :
    HasInjectiveDimensionLE (op X) n ↔ HasProjectiveDimensionLE X n :=
  hasInjectiveDimensionLT_op_iff X (n + 1)

/-- The injective dimension of the opposite object is the projective dimension of the object. -/
@[simp]
theorem injectiveDimension_op (X : C) :
    injectiveDimension (op X) = projectiveDimension X := by
  simp only [injectiveDimension, projectiveDimension, hasInjectiveDimensionLT_op_iff]

end CategoryTheory

namespace CategoryTheory.ObjectProperty

/-- An injective dimension bound on a subfamily holds on its entire isomorphism closure. -/
theorem forall_hasInjectiveDimensionLT_ofObjOn_iff
    {C : Type*} [Category* C] [Abelian C] {I : Type*} (F : I → C) (s : Set I) (d : ℕ) :
    (∀ i ∈ s, HasInjectiveDimensionLT (F i) d) ↔
      ∀ M, ofObjOn F s M → HasInjectiveDimensionLT M d := by
  refine ⟨fun h M hM ↦ ?_, fun h i hi ↦ h _ (ofObjOn_apply F hi)⟩
  obtain ⟨i, hi, ⟨e⟩⟩ := (ofObjOn_iff F).mp hM
  have := h i hi
  exact hasInjectiveDimensionLT_of_iso e.symm d

end CategoryTheory.ObjectProperty
