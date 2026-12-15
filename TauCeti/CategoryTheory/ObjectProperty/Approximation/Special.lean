/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Special approximations and double Ext orthogonals

A short exact sequence whose middle term satisfies an object property gives a right
approximation when its first term lies in the degree-one right Ext orthogonal. Dually, an
orthogonal last term gives a left approximation.

Special epimorphisms recover a retract-closed object property as the left orthogonal of its
positive right orthogonal. The dual assertion uses special monomorphisms. These statements
require neither enough projectives nor enough injectives in the ambient abelian category.

A retract-closed relative generator of a class contains its Ext-projectives. For a
self-orthogonal relative generator of its positive right orthogonal, this identifies the
intersection of the two orthogonals. The dual statements concern relative cogenerators.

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
  refine ⟨Ext.addEquiv₀ x, (Ext.mk₀_bijective _ _).1 ?_⟩
  rwa [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx

/-- A short exact sequence with middle term in a property and last term in its degree-one
left orthogonal gives a left approximation. -/
theorem isLeftApproximation (hS : S.ShortExact) (h₂ : P S.X₂)
    (h₃ : P.extLeftOrthogonal.{w} 1 S.X₃) : P.IsLeftApproximation S.f :=
  IsLeftApproximation.mk h₂ fun _ hY ψ ↦
    hS.exists_f_comp_eq_of_ext_eq_zero (extLeftOrthogonal_iff.1 h₃ hY) ψ

end ShortComplex.ShortExact

namespace ObjectProperty

section Relative

variable (W : ObjectProperty C) [W.IsStableUnderRetracts]

/-- A relative generator contains the Ext-projectives of the class it generates when it
is closed under retracts. Only degree one is needed. -/
theorem extLeftOrthogonal_one_inf_le_of_exists_epi {P : ObjectProperty C}
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ P (kernel p)) :
    P.extLeftOrthogonal.{w} 1 ⊓ P ≤ W := by
  rintro Y ⟨hX, hY⟩
  obtain ⟨B, p, hB, _, hK⟩ := hstep hY
  obtain ⟨s, hs⟩ := (kernelSequence_shortExact p).extClass_eq_zero_iff_exists_section.1
    (extLeftOrthogonal_iff.1 hX hK _)
  exact W.prop_of_retract ⟨s, p, hs⟩ hB

/-- A relative cogenerator closed under retracts contains the Ext-injectives of the class
it cogenerates. -/
theorem extRightOrthogonal_one_inf_le_of_exists_mono {P : ObjectProperty C}
    (hstep : ∀ ⦃Y⦄, P Y → ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ P (cokernel i)) :
    P.extRightOrthogonal.{w} 1 ⊓ P ≤ W := by
  rintro Y ⟨hX, hY⟩
  obtain ⟨B, i, hB, _, hK⟩ := hstep hY
  obtain ⟨r, hr⟩ := (cokernelSequence_shortExact i).exists_f_comp_eq_of_ext_eq_zero
    (extRightOrthogonal_iff.1 hX hK) (𝟙 Y)
  exact W.prop_of_retract ⟨i, r, hr⟩ hB

/-- The double orthogonal and the right orthogonal intersect in a retract-closed,
self-orthogonal relative generator, independently of any dimension bound. -/
theorem positiveExtLeftOrthogonal_inf_positiveExtRightOrthogonal_eq
    (hstep : ∀ ⦃Y⦄, W.positiveExtRightOrthogonal.{w} Y →
      ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ W.positiveExtRightOrthogonal.{w} (kernel p))
    (hW : W ≤ W.positiveExtRightOrthogonal.{w}) :
    W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal ⊓
      W.positiveExtRightOrthogonal = W := by
  refine le_antisymm ?_ (le_inf W.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal hW)
  rintro M ⟨hX, hY⟩
  exact W.extLeftOrthogonal_one_inf_le_of_exists_epi hstep M
    ⟨positiveExtLeftOrthogonal_iff.1 hX 0, hY⟩

/-- The double orthogonal and the left orthogonal intersect in a retract-closed,
self-orthogonal relative cogenerator, independently of any dimension bound. -/
theorem positiveExtRightOrthogonal_inf_positiveExtLeftOrthogonal_eq
    (hstep : ∀ ⦃Y⦄, W.positiveExtLeftOrthogonal.{w} Y →
      ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ W.positiveExtLeftOrthogonal.{w} (cokernel i))
    (hW : W ≤ W.positiveExtLeftOrthogonal.{w}) :
    W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal ⊓
      W.positiveExtLeftOrthogonal = W := by
  refine le_antisymm ?_ (le_inf W.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal hW)
  rintro M ⟨hX, hY⟩
  exact W.extRightOrthogonal_one_inf_le_of_exists_mono hstep M
    ⟨positiveExtRightOrthogonal_iff.1 hX 0, hY⟩

end Relative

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
