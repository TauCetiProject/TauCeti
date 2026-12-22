/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.ProjectiveCover.Support
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext

/-!
# Detecting extensions on the support of a finite-length module

A module of finite length supported on a set of labels admits a finite flag
by the corresponding simples. Detection on the factors of this flag gives a
nonzero extension in the same degree from a simple in the support. The target
module need not have finite length.
-/

public section

open CategoryTheory CategoryTheory.Abelian

/-- Bound the projective dimension by checking every natural degree above the bound. -/
theorem CategoryTheory.projectiveDimension_le_of_forall_lt {C : Type*} [Category* C] [Abelian C]
    {X : C} {m : WithBot ℕ∞} (h : ∀ n : ℕ, m < n → HasProjectiveDimensionLT X n) :
    projectiveDimension X ≤ m := by
  unfold projectiveDimension
  exact sInf_le h

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  {s : Set I} {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

section

variable [HasExt.{t} (ModuleCat.{v} R)] {N : ModuleCat.{v} R} {n : ℕ}

/-- A nonzero extension from a finite-length module yields a nonzero extension
in the same degree from a simple at an allowed label. -/
theorem exists_simple_ext_ne_zero_of_supportedOn (hM : D.supportedOn s M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (D.L i) N n, y ≠ 0 := by
  let P : ObjectProperty (ModuleCat.{v} R) := fun Z ↦ ∃ i ∈ s, D.L i = Z
  let E := ExactStructure.abelian (ModuleCat.{v} R)
  have hflag := D.prop_of_supportedOn hM (E.hasFiniteFlag P)
    fun i hi ↦ E.le_hasFiniteFlag P _ ⟨i, hi, rfl⟩
  obtain ⟨_, ⟨i, hi, rfl⟩, y, hy⟩ := ExactStructure.hasFiniteFlag.exists_ext_ne_zero hflag hx
  exact ⟨i, hi, y, hy⟩

end

/-- A common projective dimension bound on the allowed simples bounds every
finite-length module supported on those labels. -/
theorem hasProjectiveDimensionLT_of_supportedOn (hM : D.supportedOn s M) {d : ℕ}
    (hb : ∀ i ∈ s, HasProjectiveDimensionLT (D.L i) d) : HasProjectiveDimensionLT M d := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [hasProjectiveDimensionLT_iff]
  intro n hn N x
  by_contra hx
  obtain ⟨i, hi, y, hy⟩ := D.exists_simple_ext_ne_zero_of_supportedOn hM hx
  have := hb i hi
  exact hy (y.eq_zero_of_hasProjectiveDimensionLT d hn)

end TauCeti.LabelledCovers
