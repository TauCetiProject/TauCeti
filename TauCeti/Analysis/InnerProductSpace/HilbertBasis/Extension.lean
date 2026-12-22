/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Unit vectors belong to Hilbert bases

By Zorn's lemma, every orthonormal set of a Hilbert space extends to a Hilbert basis
(`Orthonormal.exists_hilbertBasis_extension`). Applied to a single unit vector `x`, this gives a
Hilbert basis containing `x` (`TauCeti.exists_hilbertBasis_apply_eq`).
-/

public section

namespace TauCeti

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Every unit vector belongs to a Hilbert basis. -/
theorem exists_hilbertBasis_apply_eq {x : E} (hx : ‖x‖ = 1) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (i : w), b i = x := by
  have hs : Orthonormal 𝕜 ((↑) : ({x} : Set E) → E) :=
    ⟨by rintro ⟨_, rfl⟩; exact hx, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨w, b, hw, hb⟩ := hs.exists_hilbertBasis_extension
  exact ⟨w, b, ⟨x, hw rfl⟩, by rw [hb]⟩

end TauCeti
