/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Splitting conflations by vanishing of first extensions

For the abelian exact structure the extension class of a conflation detects whether
it splits. This allows splitting criteria to be applied using only the two end terms.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C]

/-- If the first-extension group vanishes, every conflation of the canonical
abelian exact structure with these end terms splits. -/
theorem splitting_of_ext_eq_zero {S : ShortComplex C}
    (h : (ExactStructure.abelian C).Conflation S)
    (he : ∀ x : Ext.{t} S.X₃ S.X₁ 1, x = 0) : Nonempty S.Splitting := by
  have hS := (ExactStructure.abelian_conflation _).mp h
  obtain ⟨s, hs⟩ := hS.extClass_eq_zero_iff_exists_section.mp (he hS.extClass)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f⟩

end TauCeti.ExactStructure
