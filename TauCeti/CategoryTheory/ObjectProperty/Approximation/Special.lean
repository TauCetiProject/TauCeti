/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Approximation

/-!
# Special approximations and double Ext orthogonals

A short exact sequence whose middle term satisfies an object property gives a right
approximation when its first term lies in the degree-one right Ext orthogonal. Dually, an
orthogonal last term gives a left approximation.

Special epimorphisms recover a retract-closed object property as the left orthogonal of its
positive right orthogonal. The dual assertion uses special monomorphisms. These statements
require neither enough projectives nor enough injectives in the ambient abelian category.

## References

* Henning Krause, *Homological Theory of Representations* (2021), Lemma 7.1.14.
-/

public section

namespace CategoryTheory

open Abelian Limits TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {P : ObjectProperty C} {S : ShortComplex C}

namespace ShortComplex.ShortExact

open ObjectProperty

/-- A short exact sequence with middle term in a property and first term in its degree-one
right orthogonal gives a right approximation. -/
theorem isRightApproximation (hS : S.ShortExact) (h₂ : P S.X₂)
    (h₁ : P.extRightOrthogonal.{w} 1 S.X₁) : P.IsRightApproximation S.g := by
  refine IsRightApproximation.mk h₂ fun Y hY ψ ↦ ?_
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ Y hS (Ext.mk₀ ψ) (n₁ := 1) rfl
    (extRightOrthogonal_iff.1 h₁ hY _)
  refine ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact hx

/-- A short exact sequence with middle term in a property and last term in its degree-one
left orthogonal gives a left approximation. -/
theorem isLeftApproximation (hS : S.ShortExact) (h₂ : P S.X₂)
    (h₃ : P.extLeftOrthogonal.{w} 1 S.X₃) : P.IsLeftApproximation S.f :=
  IsLeftApproximation.mk h₂ fun _ hY ψ ↦
    hS.exists_f_comp_eq_of_ext_eq_zero (extLeftOrthogonal_iff.1 h₃ hY) ψ

end ShortComplex.ShortExact

namespace ObjectProperty

variable (P : ObjectProperty C) [P.IsStableUnderRetracts]

/-- Special epimorphisms recover a retract-closed object property as the degree-one left
orthogonal of its positive right orthogonal. -/
theorem extLeftOrthogonal_one_positiveExtRightOrthogonal_eq_of_exists_epi
    (h : ∀ M : C, ∃ (X : C) (p : X ⟶ M),
      P X ∧ Epi p ∧ P.positiveExtRightOrthogonal.{w} (kernel p)) :
    P.positiveExtRightOrthogonal.extLeftOrthogonal 1 = P := by
  apply le_antisymm
  · intro M hM
    obtain ⟨X, p, hX, _, hK⟩ := h M
    obtain ⟨r, hr⟩ := (kernelSequence_shortExact p).exists_f_comp_eq_of_ext_eq_zero
      (extLeftOrthogonal_iff.1 hM hK) (𝟙 (kernel p))
    have : IsSplitMono (kernel.ι p) := IsSplitMono.mk' ⟨r, hr⟩
    have : IsSplitEpi p :=
      (kernelSequence_shortExact p).isSplitMono_f_iff_isSplitEpi_g.1 this
    exact P.prop_of_retract ⟨section_ p, p, IsSplitEpi.id p⟩ hX
  · exact P.le_extLeftOrthogonal_positiveExtRightOrthogonal 0

/-- Special epimorphisms recover a retract-closed object property as its positive double
Ext orthogonal. -/
theorem positiveExtLeftOrthogonal_positiveExtRightOrthogonal_eq_of_exists_epi
    (h : ∀ M : C, ∃ (X : C) (p : X ⟶ M),
      P X ∧ Epi p ∧ P.positiveExtRightOrthogonal.{w} (kernel p)) :
    P.positiveExtRightOrthogonal.positiveExtLeftOrthogonal = P := by
  apply le_antisymm
  · intro M hM
    rw [← P.extLeftOrthogonal_one_positiveExtRightOrthogonal_eq_of_exists_epi h]
    exact positiveExtLeftOrthogonal_iff.1 hM 0
  · exact P.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal

/-- Special monomorphisms recover a retract-closed object property as the degree-one right
orthogonal of its positive left orthogonal. -/
theorem extRightOrthogonal_one_positiveExtLeftOrthogonal_eq_of_exists_mono
    (h : ∀ M : C, ∃ (X : C) (i : M ⟶ X),
      P X ∧ Mono i ∧ P.positiveExtLeftOrthogonal.{w} (cokernel i)) :
    P.positiveExtLeftOrthogonal.extRightOrthogonal 1 = P := by
  apply le_antisymm
  · intro M hM
    obtain ⟨X, i, hX, _, hK⟩ := h M
    obtain ⟨p, hp⟩ := (cokernelSequence_shortExact i).exists_f_comp_eq_of_ext_eq_zero
      (extRightOrthogonal_iff.1 hM hK) (𝟙 M)
    exact P.prop_of_retract ⟨i, p, hp⟩ hX
  · exact P.le_extRightOrthogonal_positiveExtLeftOrthogonal 0

/-- Special monomorphisms recover a retract-closed object property as its positive double
Ext orthogonal. -/
theorem positiveExtRightOrthogonal_positiveExtLeftOrthogonal_eq_of_exists_mono
    (h : ∀ M : C, ∃ (X : C) (i : M ⟶ X),
      P X ∧ Mono i ∧ P.positiveExtLeftOrthogonal.{w} (cokernel i)) :
    P.positiveExtLeftOrthogonal.positiveExtRightOrthogonal = P := by
  apply le_antisymm
  · intro M hM
    rw [← P.extRightOrthogonal_one_positiveExtLeftOrthogonal_eq_of_exists_mono h]
    exact positiveExtRightOrthogonal_iff.1 hM 0
  · exact P.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal

end ObjectProperty

end CategoryTheory
