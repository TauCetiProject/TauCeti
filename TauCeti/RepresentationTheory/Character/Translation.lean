/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Translates of characters and their differences

Left translates of the difference of two characters lie in a space of dimension
at most the sum of the squares of the two dimensions. This also applies after
division by a fixed scalar, as used to normalize a nonzero difference.

For a group, the finite-dimensional space containing the translates of a single character
shows that a nonzero `finsum` of its values forces the group to be finite
(`Representation.finite_of_finsum_character_ne_zero`).
-/

public section

open Module

namespace Representation

variable {G K V W : Type*} [Monoid G] [Field K]
  [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (ρ : Representation K G V) (σ : Representation K G W)

/-- Vary the left multiplier in the trace of the action. -/
private noncomputable def traceSpaceMap : End K V →ₗ[K] (G → K) where
  toFun a x := LinearMap.trace K V (a * ρ x)
  map_add' a b := by
    funext x
    simp only [add_mul, map_add, Pi.add_apply]
  map_smul' t a := by
    funext x
    simp only [smul_mul_assoc, map_smul, Pi.smul_apply, RingHom.id_apply]

@[simp]
private theorem traceSpaceMap_apply (a : End K V) (x : G) :
    traceSpaceMap ρ a x = LinearMap.trace K V (a * ρ x) := rfl

/-- All left translates of a character lie in a space of dimension at most the
square of the representation dimension. -/
theorem exists_submodule_translate_character :
    ∃ U : Submodule K (G → K), FiniteDimensional K U ∧ finrank K U ≤ finrank K V ^ 2 ∧
      ∀ g : G, (fun x ↦ ρ.character (g * x)) ∈ U := by
  by_cases h : FiniteDimensional K V
  · refine ⟨(traceSpaceMap ρ).range, inferInstance, ?_, ?_⟩
    · refine (traceSpaceMap ρ).finrank_range_le.trans ?_
      rw [finrank_linearMap, pow_two]
    intro g
    refine ⟨ρ g, ?_⟩
    funext x
    rw [traceSpaceMap_apply, character, map_mul ρ]
  refine ⟨⊥, inferInstance, by simp, fun g ↦ ?_⟩
  rw [ρ.character_eq_zero_of_not_finite h]
  exact Submodule.zero_mem _

/-- The left translates of a scaled character difference lie in a common subspace of
dimension at most the sum of the squares of the representation dimensions. -/
theorem exists_submodule_translate_sub_character_div (c : K) :
    ∃ U : Submodule K (G → K), FiniteDimensional K U ∧
      finrank K U ≤ finrank K V ^ 2 + finrank K W ^ 2 ∧
      ∀ g : G, (fun x ↦ (ρ.character (g * x) - σ.character (g * x)) / c) ∈ U := by
  obtain ⟨U, _, hu, hρ⟩ := ρ.exists_submodule_translate_character
  obtain ⟨S, _, hs, hσ⟩ := σ.exists_submodule_translate_character
  refine ⟨U ⊔ S, inferInstance, ?_, fun g ↦ ?_⟩
  · exact (Submodule.finrank_add_le_finrank_add_finrank U S).trans (Nat.add_le_add hu hs)
  simp_rw [div_eq_inv_mul]
  exact (U ⊔ S).smul_mem c⁻¹ ((U ⊔ S).sub_mem
    (Submodule.mem_sup_left (hρ g)) (Submodule.mem_sup_right (hσ g)))

/-- A group is finite if the `finsum` of the character of one of its representations is nonzero.
The character then has finite support, and finitely many evaluations detect whether a translate
vanishes. Every left translate of this finite test set must therefore meet the support. -/
theorem finite_of_finsum_character_ne_zero {H : Type*} [Group H] (τ : Representation K H V)
    (h : ∑ᶠ g, τ.character g ≠ 0) : Finite H := by
  have hfin : (Function.support τ.character).Finite := hasFiniteSupport_of_finsum_ne_zero h
  obtain ⟨U, hU, -, hτ⟩ := τ.exists_submodule_translate_character
  obtain ⟨S, hS⟩ :=
    Submodule.exists_finset_eq_zero_of_apply_eq_zero (R := K) (M := K) (ι := H) U
  refine Set.finite_univ_iff.mp
    ((hfin.image2 (fun y x ↦ y * x⁻¹) S.finite_toSet).subset fun g _ ↦ ?_)
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ S, τ.character (g * x) ≠ 0 := by
    by_contra! hall
    have hz := hS _ (hτ g) hall
    refine h (finsum_eq_zero_of_forall_eq_zero fun y ↦ ?_)
    simpa only [mul_inv_cancel_left, Pi.zero_apply] using congrFun hz (g⁻¹ * y)
  exact ⟨g * x, hne, x, hx, mul_inv_cancel_right g x⟩

end Representation
