/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Resolving
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Ext orthogonals of resolving and coresolving subcategories

For an Auslander–Reiten resolving subcategory, dimension shifting along projective
presentations shows that its degree-one right orthogonal is its positive right orthogonal.
The dual statement for coresolving subcategories uses injective copresentations.
Each argument only needs that objects in the subcategory admit such presentations with
kernel or cokernel still in the subcategory.
Positive left and right orthogonals of any object property are resolving and coresolving,
respectively.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

instance : P.positiveExtLeftOrthogonal.IsARResolving where
  contains_projectives X := P.positiveExtLeftOrthogonal_of_projective X
  kernels hS h₂ h₃ := positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS h₂ h₃

instance : P.positiveExtRightOrthogonal.IsARCoresolving :=
  IsARCoresolving.mk' _ (fun Y ↦ P.positiveExtRightOrthogonal_of_injective Y)
    (fun {_} hS h₁ h₂ ↦ positiveExtRightOrthogonal_prop_X₃_of_shortExact hS h₁ h₂)

/-- If each object satisfying `P` admits a projective presentation whose kernel satisfies `P`,
its degree-one right orthogonal is its positive right orthogonal. -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_projectivePresentations
    (hP : ∀ X, P X → ∃ p : ProjectivePresentation X, P (kernel p.f)) :
    P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  apply le_antisymm
  · intro Y hY
    refine positiveExtRightOrthogonal_iff.2 fun n ↦ ?_
    induction n with
    | zero => exact hY
    | succ n ih =>
      rw [extRightOrthogonal_iff] at ih ⊢
      intro X hX e
      obtain ⟨p, hp⟩ := hP X hX
      have : Projective (ShortComplex.kernelSequence p.f).X₂ := p.projective
      exact (TauCeti.kernelSequence_shortExact p.f).ext_X₃_eq_zero_of_ext_X₁_eq_zero (ih hp) e
  · exact fun Y hY ↦ positiveExtRightOrthogonal_iff.1 hY 0

/-- If each object satisfying `P` admits an injective presentation whose cokernel satisfies `P`,
its degree-one left orthogonal is its positive left orthogonal. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_injectivePresentations
    (hP : ∀ Y, P Y → ∃ p : InjectivePresentation Y, P (cokernel p.f)) :
    P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  apply le_antisymm
  · intro X hX
    refine positiveExtLeftOrthogonal_iff.2 fun n ↦ ?_
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [extLeftOrthogonal_iff] at ih ⊢
      intro Y hY e
      obtain ⟨p, hp⟩ := hP Y hY
      have hp' : P (ShortComplex.cokernelSequence p.f).X₃ := hp
      have h := TauCeti.subsingleton_ext_succ_of_comp_extClass_eq_zero
        (TauCeti.cokernelSequence_shortExact p.f) X (n + 1) fun e' ↦ by
          rw [ih hp' e', Ext.zero_comp]
      exact h.elim e 0
  · exact fun X hX ↦ positiveExtLeftOrthogonal_iff.1 hX 0

/-- For a resolving subcategory in a category with enough projectives, degree-one right
orthogonality is equivalent to right orthogonality in every positive degree. -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal [P.IsARResolving]
    [EnoughProjectives C] : P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  refine P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_projectivePresentations
    fun X hX ↦ ?_
  obtain ⟨p⟩ := EnoughProjectives.presentation X
  exact ⟨p, IsARResolving.kernels (TauCeti.kernelSequence_shortExact p.f)
    (IsARResolving.contains_projectives p.p) hX⟩

/-- For a coresolving subcategory in a category with enough injectives, degree-one left
orthogonality is equivalent to left orthogonality in every positive degree. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal [P.IsARCoresolving]
    [EnoughInjectives C] : P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  refine P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_injectivePresentations
    fun Y hY ↦ ?_
  obtain ⟨p⟩ := EnoughInjectives.presentation Y
  exact ⟨p, IsARCoresolving.cokernels (TauCeti.cokernelSequence_shortExact p.f)
    hY (IsARCoresolving.contains_injectives p.J)⟩

end CategoryTheory.ObjectProperty
