/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent

/-!
# Word kernels of commuting sums of families of endomorphisms

For a family `f : ι → Module.End R M` of endomorphisms, `Module.End.wordKer f d` is the submodule
of vectors killed by all composites of length `d` in `f`. This file bounds the word kernels of a
sum of two families `f` and `g` such that every `f i` commutes with every `g j`:
`wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1)`.

This is the algebraic part of the bound `Nilp^{ν₁} ⊗ Nilp^{ν₂} ⊆ Nilp^{ν₁ + ν₂ - 1}` for nilpotent
`p`-curvature connections (Katz, Proposition 5.7). The corresponding bound for tensor products is
`Module.End.wordKer_rTensor_add_lTensor_eq_top`.

## Main results

* `Module.End.map_wordKer_le_of_commute`: an endomorphism commuting with every `f i` preserves
  `wordKer f d`.
* `Module.End.wordKer_inf_wordKer_le_wordKer_add_of_commute`: word kernel of a commuting sum.
* `Module.End.wordKer_add_eq_top_of_commute`: nilpotence exponent bound for a commuting sum.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Proposition 5.7.
-/

public section

namespace Module.End

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An endomorphism commuting with every member of the family `f` preserves `wordKer f d`. -/
theorem map_wordKer_le_of_commute {f : ι → Module.End R M} {g : Module.End R M}
    (hcomm : ∀ i, Commute (f i) g) (d : ℕ) : (wordKer f d).map g ≤ wordKer f d :=
  map_wordKer_le (fun i ↦ by simpa only [Module.End.mul_eq_comp] using (hcomm i).symm.eq) d

/-- **Commuting sum bound for `wordKer`.** If every `f i` commutes with every `g j`, then
`wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1)`. -/
theorem wordKer_inf_wordKer_le_wordKer_add_of_commute {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) :
    ∀ m n : ℕ, wordKer f m ⊓ wordKer g n ≤ wordKer (fun i ↦ f i + g i) (m + n - 1)
  | 0, n => by simp
  | m + 1, 0 => by simp
  | m + 1, n + 1 => by
    intro x ⟨hf, hg⟩
    rw [show m + 1 + (n + 1) - 1 = m + n + 1 by omega, mem_wordKer_succ]
    intro i
    have h₁ := wordKer_inf_wordKer_le_wordKer_add_of_commute hcomm m (n + 1)
      ⟨(mem_wordKer_succ f).mp hf i,
        map_wordKer_le_of_commute (fun j ↦ (hcomm i j).symm) (n + 1) (Submodule.mem_map_of_mem hg)⟩
    have h₂ := wordKer_inf_wordKer_le_wordKer_add_of_commute hcomm (m + 1) n
      ⟨map_wordKer_le_of_commute (fun j ↦ hcomm j i) (m + 1) (Submodule.mem_map_of_mem hf),
        (mem_wordKer_succ g).mp hg i⟩
    rw [show m + (n + 1) - 1 = m + n by omega] at h₁
    rw [show m + 1 + n - 1 = m + n by omega] at h₂
    exact add_mem h₁ h₂

/-- If every `f i` commutes with every `g j`, `wordKer f m = ⊤` and `wordKer g n = ⊤`, then
`wordKer (fun i ↦ f i + g i) (m + n - 1) = ⊤`. -/
theorem wordKer_add_eq_top_of_commute {f g : ι → Module.End R M}
    (hcomm : ∀ i j, Commute (f i) (g j)) {m n : ℕ} (hf : wordKer f m = ⊤)
    (hg : wordKer g n = ⊤) : wordKer (fun i ↦ f i + g i) (m + n - 1) = ⊤ :=
  top_le_iff.mp <| by
    simpa only [hf, hg, inf_top_eq] using
      wordKer_inf_wordKer_le_wordKer_add_of_commute hcomm m n

end Module.End
