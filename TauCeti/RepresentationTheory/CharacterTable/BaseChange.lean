/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.BaseChange.Descent
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange

/-!
# Irreducible characters under extension of a splitting field

Let `K` be a splitting field for a finite group `G`: every simple finite-dimensional representation
of `G` over `K` has a one-dimensional endomorphism space. For every extension `L` of `K`, reading
`K`-valued functions in `L` is a bijection from the irreducible characters of `G` over `K` onto
those over `L` (`TauCeti.bijOn_algebraMap_comp_irreducibleCharacters`). For `K = ℚ(ζ_e)`, with `e`
the exponent of `G`, this identifies the irreducible characters of `G` over any two extensions of
`K`, for instance over `ℂ` and over a completion of `K`.

The splitting hypothesis is needed: over `ℚ` the group `C₃` has an irreducible character of degree
`2`, which over `ℂ` is the sum of two irreducible characters.

## Main results

* `TauCeti.bijOn_algebraMap_comp_irreducibleCharacters`: extension of scalars is a bijection on
  irreducible characters.
* `TauCeti.algebraMap_comp_mem_irreducibleCharacters_iff`: a `K`-valued function is an irreducible
  character over `K` exactly when it is one over `L`.
-/

public section

open CategoryTheory

namespace TauCeti

variable {K G : Type*} [Field K] [Group G] [Finite G] (L : Type*) [Field L] [Algebra K L]

/-- **Irreducible characters over an extension of a splitting field.** If `K` is a splitting field
for the finite group `G`, then for every extension `L` of `K`, reading functions `G → K` in `L` is a
bijection from the irreducible characters of `G` over `K` onto those over `L`. -/
theorem bijOn_algebraMap_comp_irreducibleCharacters
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) :
    Set.BijOn (fun f : G → K ↦ algebraMap K L ∘ f) (irreducibleCharacters K G)
      (irreducibleCharacters L G) := by
  have hchar {n : ℕ} (ρ : Representation K G (Fin n → K)) :
      algebraMap K L ∘ ρ.character = (ρ.baseChange L).character :=
    funext fun g ↦ (ρ.character_baseChange g).symm
  refine ⟨fun f hf ↦ ?_, (algebraMap K L).injective.comp_left.injOn, fun χ hχ ↦ ?_⟩
  · obtain ⟨m, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hf
    have := (Representation.isAbsolutelyIrreducible_baseChange_iff (K := L)).mpr
      (hρ.isAbsolutelyIrreducible_of_scalarSchur hK) |>.isIrreducible
    simp only [hchar, character_mem_irreducibleCharacters]
  · obtain ⟨m, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    obtain ⟨n, ρ, hρ, ⟨e⟩⟩ := Representation.exists_equiv_baseChange_of_isIrreducible
      (fun _ _ hτ ↦ hτ.isAbsolutelyIrreducible_of_scalarSchur hK) σ
    exact ⟨ρ.character, mem_irreducibleCharacters_iff.mpr ⟨n, ρ, hρ.isIrreducible, rfl⟩,
      (hchar ρ).trans (Representation.char_iso e)⟩

/-- If `K` is a splitting field for the finite group `G` and `L` is an extension of `K`, a
`K`-valued function is an irreducible character over `K` exactly when it is one over `L`. -/
theorem algebraMap_comp_mem_irreducibleCharacters_iff
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) {f : G → K} :
    algebraMap K L ∘ f ∈ irreducibleCharacters L G ↔ f ∈ irreducibleCharacters K G := by
  rw [← (bijOn_algebraMap_comp_irreducibleCharacters L hK).image_eq]
  exact (algebraMap K L).injective.comp_left.mem_set_image

end TauCeti
