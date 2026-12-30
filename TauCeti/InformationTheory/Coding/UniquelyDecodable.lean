/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import TauCeti.Computability.Language

/-!
# Uniquely decodable languages under a change of alphabet

## Main statements

* `InformationTheory.IsUniquelyDecodable.comap`: the preimage of a uniquely decodable language
  under a map of alphabets is uniquely decodable. The map need not be injective.
-/

public section

namespace InformationTheory

variable {α β : Type*}

/-- The preimage of a uniquely decodable language under a map of alphabets is uniquely decodable.
The map need not be injective. -/
theorem IsUniquelyDecodable.comap {C : Language β} (hC : IsUniquelyDecodable C) (f : α → β) :
    IsUniquelyDecodable (Language.comap f C) := by
  intro L₁ L₂ h₁ h₂ h
  have hmap : L₁.map (List.map f) = L₂.map (List.map f) :=
    hC _ _ (List.forall_mem_map.2 fun w hw ↦ Language.mem_comap.1 (h₁ w hw))
      (List.forall_mem_map.2 fun w hw ↦ Language.mem_comap.1 (h₂ w hw))
      (by simp only [← List.map_flatten, h])
  refine List.eq_iff_flatten_eq.2 ⟨h, ?_⟩
  simpa [Function.comp_def] using congrArg (List.map List.length) hmap

end InformationTheory
