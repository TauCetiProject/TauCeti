/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.Algebra.Homology.Ext.Efface
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Vanishing of `Ext` on a class of objects closed under subobjects

Let `P` be a class of objects of an abelian category which is closed under subobjects, and such that
every object is a quotient of an object of `P`. Let `Y` be an object such that every morphism to `Y`
from the kernel of an epimorphism `Z ⟶ X` between objects of `P` extends to `Z`. Then
`Extⁿ(X, Y) = 0` for all `X` in `P` and all `n > 0`.

The assumption on `Y` is weaker than injectivity. For example, the abelian group underlying an
injective module over a ring satisfies it for the class of torsion-free groups. The proof is a
dimension shift along short exact sequences in `P`
(`ObjectProperty.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi`),
starting from the fact that a class of positive degree is killed by some epimorphism.

## Main declarations

* `CategoryTheory.Abelian.Ext.subsingleton_of_forall_exists_extension`: the vanishing statement.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Vanishing of `Ext` on a class closed under subobjects.** Let `P` be a class of objects closed
under subobjects, of which every object is a quotient. If for every short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `P` every morphism `X₁ ⟶ Y` extends to `X₂`, then `Extⁿ⁺¹(X, Y) = 0` for
every `X` in `P`. -/
theorem subsingleton_of_forall_exists_extension (P : ObjectProperty C)
    [P.IsClosedUnderSubobjects] (hP : ∀ X : C, ∃ (Z : C) (f : Z ⟶ X), Epi f ∧ P Z) {Y : C}
    (hY : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₂ → P S.X₃ →
      ∀ φ : S.X₁ ⟶ Y, ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = φ)
    {X : C} (hX : P X) (n : ℕ) : Subsingleton (Ext.{w} X Y (n + 1)) := by
  -- A class of positive degree is killed by an epimorphism from an object of `P`.
  have key {X Y : C} {n : ℕ} (e : Ext.{w} X Y (n + 1)) :
      ∃ (Z : C) (p : Z ⟶ X), Epi p ∧ P Z ∧ (mk₀ p).comp e (zero_add _) = 0 := by
    obtain ⟨Z, f, _, hfe⟩ := e.exists_epi_mk₀_comp_eq_zero
    obtain ⟨Z', g, _, hZ'⟩ := hP Z
    exact ⟨Z', g ≫ f, inferInstance, hZ', by rw [← mk₀_comp_mk₀_assoc, hfe, comp_zero]⟩
  have h₁ : P.extRightOrthogonal.{w} 1 Y := by
    refine ObjectProperty.extRightOrthogonal_iff.2 fun X hX e ↦ ?_
    obtain ⟨Z, p, _, hZ, hpe⟩ := key e
    have hS := TauCeti.kernelSequence_shortExact p
    obtain ⟨x, rfl⟩ := contravariant_sequence_exact₃ hS Y e hpe (add_zero 1)
    obtain ⟨φ, rfl⟩ := (mk₀_bijective _ _).2 x
    obtain ⟨ψ, rfl⟩ := hY hS hZ hX φ
    rw [← mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc (mk₀ ψ)
  rw [P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi fun n X Y _ e ↦
    have ⟨Z, p, hp, hZ, hpe⟩ := key e
    ⟨Z, p, hp, P.prop_of_mono (kernel.ι p) hZ, hpe⟩] at h₁
  have h₂ := ObjectProperty.positiveExtRightOrthogonal_iff.1 h₁ n
  exact subsingleton_of_forall_eq 0 (ObjectProperty.extRightOrthogonal_iff.1 h₂ hX)

end CategoryTheory.Abelian.Ext
