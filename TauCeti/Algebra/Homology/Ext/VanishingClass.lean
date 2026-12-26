/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.Algebra.Homology.Ext.Efface
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Vanishing of `Ext` on a class of objects closed under subobjects

Let `P` be a class of objects of an abelian category which is closed under subobjects, and such that
every object is a quotient of an object of `P`. Let `Y` be an object such that every morphism to `Y`
from the kernel of an epimorphism `Z ⟶ X` between objects of `P` extends to `Z`. Then
`Extⁿ(X, Y) = 0` for all `X` in `P` and all `n > 0`.

The assumption on `Y` is weaker than injectivity. For example, the abelian group underlying an
injective module over a ring satisfies it for the class of torsion-free groups. The proof is a
dimension shift along short exact sequences in `P`, starting from the fact that a class of positive
degree is killed by some epimorphism.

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
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  -- In both cases `e` is the image of a class of degree `n` on the kernel of an epimorphism in `P`.
  have key {X : C} {n : ℕ} (e : Ext.{w} X Y (n + 1)) : ∃ (Z : C) (p : Z ⟶ X) (_ : Epi p), P Z ∧
      ∃ (hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact)
        (x : Ext.{w} (kernel p) Y n), hS.extClass.comp x (add_comm 1 n) = e := by
    obtain ⟨Z, f, hf, hfe⟩ := e.exists_epi_mk₀_comp_eq_zero
    obtain ⟨Z', g, hg, hZ'⟩ := hP Z
    have hS : (ShortComplex.mk (kernel.ι (g ≫ f)) (g ≫ f) (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_kernel _ }
    refine ⟨Z', g ≫ f, inferInstance, hZ', hS, contravariant_sequence_exact₃ hS Y e ?_ _⟩
    rw [← mk₀_comp_mk₀_assoc, hfe, comp_zero]
  induction n generalizing X with
  | zero =>
    obtain ⟨Z, p, _, hZ, hS, x, rfl⟩ := key e
    obtain ⟨φ, rfl⟩ := (mk₀_bijective _ _).2 x
    obtain ⟨ψ, rfl⟩ := hY hS hZ hX φ
    rw [← mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc (mk₀ ψ)
  | succ n ih =>
    obtain ⟨Z, p, _, hZ, hS, x, rfl⟩ := key e
    rw [ih (P.prop_of_mono (kernel.ι p) hZ) x, comp_zero]

end CategoryTheory.Abelian.Ext
