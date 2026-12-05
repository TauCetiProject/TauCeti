/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic

/-!
# Finiteness of Hecke characters with prescribed ray restriction

Two extensions of a fixed function on a ray subgroup differ by a character of the finite
ray class group. In particular a finite collection of restrictions allows only finitely many
Hecke characters, even when the restrictions have infinite order.
-/

public section

open NumberField Set

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- Only finitely many Hecke characters can agree with a given function on a ray subgroup. -/
theorem finite_setOf_eqOn_raySubgroup (𝔪 : Modulus K) (f : raySubgroup 𝔪 → ℂˣ) :
    {χ : HeckeCharacter K | ∀ c : raySubgroup 𝔪, χ c = f c}.Finite := by
  by_cases h : {χ : HeckeCharacter K | ∀ c : raySubgroup 𝔪, χ c = f c}.Nonempty
  · obtain ⟨ψ, hψ⟩ := h
    refine (finite_range (fun η : RayClassCharacter 𝔪 ↦ ofRayClassCharacter 𝔪 η * ψ)).subset ?_
    intro χ hχ
    have hratio : χ / ψ ∈ (ofRayClassCharacter 𝔪).range :=
      mem_range_ofRayClassCharacter_iff.mpr fun c hc ↦ by
        have he : χ c = ψ c := (hχ ⟨c, hc⟩).trans (hψ ⟨c, hc⟩).symm
        -- The group law on continuous homomorphisms is pointwise.
        change χ c / ψ c = 1
        rw [he, div_self']
    obtain ⟨η, hη⟩ := hratio
    exact ⟨η, (congrArg (· * ψ) hη).trans (div_mul_cancel _ _)⟩
  · exact (not_nonempty_iff_eq_empty.mp h).symm ▸ finite_empty

end TauCeti.GlobalNumberFields.HeckeCharacter
