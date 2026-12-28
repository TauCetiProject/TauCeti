/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Language
import Mathlib.Data.Set.Finite.List

/-!
# The factor complexity of an infinite word

An infinite word over an alphabet `β` is a function `u : ℕ → β`. Its *factor* of length `n` at
position `i` is the list `[u i, …, u (i + n - 1)]`, written `(List.range n).map fun k ↦ u (i + k)`.
The *factor complexity* `Function.complexity u n` is the number of distinct factors of length `n`.

It is counted by `Set.ncard`, which is `0` on infinite sets. A word with finitely many letters has
finitely many factors of each length (`Function.finite_range_factor`), so for such a word the
count is the number of factors.

The complexity of `u` is the word count `TauCeti.languageCount` of the set of shifts of `u`
(`Function.complexity_eq_languageCount`), where words are functions on `Fin n` in place of lists.

## Main statements

* `Function.complexity_zero`: there is one factor of length `0`.
* `Function.monotone_complexity`: over finitely many letters the complexity is monotone.
* `Function.complexity_comp`: an injective change of letters does not change the complexity.

## References

* M. Morse and G. A. Hedlund, *Symbolic dynamics*, Amer. J. Math. 60 (1938), 815–866.
-/

public section

open Set

namespace Function

variable {β γ : Type*}

/-- The **factor complexity** of the infinite word `u`: the number of distinct factors
`[u i, …, u (i + n - 1)]` of length `n`. -/
noncomputable def complexity (u : ℕ → β) (n : ℕ) : ℕ :=
  (range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)).ncard

theorem complexity_def (u : ℕ → β) (n : ℕ) :
    complexity u n = (range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)).ncard :=
  (rfl)

/-- The complexity of `u` counts the words of length `n` read off the shifts of `u`. -/
theorem complexity_eq_languageCount (u : ℕ → β) (n : ℕ) :
    complexity u n = TauCeti.languageCount (range fun i k : ℕ ↦ u (i + k)) n := by
  have h : (range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)) =
      List.ofFn '' TauCeti.wordsOf (range fun i k : ℕ ↦ u (i + k)) n := by
    ext w
    simp only [mem_image, TauCeti.mem_wordsOf, exists_range_iff, ← funext_iff]
    simp [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, comp_def]
  rw [complexity_def, h, ncard_image_of_injective _ List.ofFn_injective,
    TauCeti.languageCount_def]

/-- An infinite word with finitely many letters has finitely many factors of each length. -/
theorem finite_range_factor {u : ℕ → β} (hu : (range u).Finite) (n : ℕ) :
    (range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k)).Finite := by
  have := hu.to_subtype
  refine ((List.finite_length_eq (range u) n).image (List.map (↑))).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨(List.range n).map fun k ↦ ⟨u (i + k), mem_range_self _⟩, by simp, by simp⟩

/-- The empty word is the only factor of length `0`. -/
@[simp]
theorem complexity_zero (u : ℕ → β) : complexity u 0 = 1 := by
  simp [complexity_def]

/-- Over finitely many letters, a longer length has at least as many factors. -/
theorem monotone_complexity {u : ℕ → β} (hu : (range u).Finite) : Monotone (complexity u) := by
  intro m n hmn
  have h : (range fun i : ℕ ↦ (List.range m).map fun k ↦ u (i + k)) =
      List.take m '' range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k) := by
    simp [← range_comp, comp_def, ← List.map_take, List.take_range, hmn]
  rw [complexity_def, complexity_def, h]
  exact ncard_image_le (finite_range_factor hu n)

/-- An injective change of letters does not change the complexity. -/
theorem complexity_comp {f : β → γ} (hf : Injective f) (u : ℕ → β) :
    complexity (f ∘ u) = complexity u := by
  ext n
  have h : (range fun i : ℕ ↦ (List.range n).map fun k ↦ (f ∘ u) (i + k)) =
      List.map f '' range fun i : ℕ ↦ (List.range n).map fun k ↦ u (i + k) := by
    simp [← range_comp, comp_def]
  rw [complexity_def, complexity_def, h, ncard_image_of_injective _ hf.list_map]

end Function
