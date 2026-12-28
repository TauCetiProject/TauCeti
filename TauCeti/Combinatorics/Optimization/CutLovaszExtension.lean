/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.LovaszExtension
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-!
# The Lovász extension of a cut function

For capacities `c : Sym2 α → ℝ` on the unordered pairs of a finite type `α`, the cut function
`TauCeti.pairCutCapacity c` sends a set `S` to the total capacity of the pairs with one end in `S`
and the other outside. Its Lovász extension at `w : α → ℝ` is the total variation of `w` along
the pairs, `∑ c s(x, y) * |w x - w y|` (`TauCeti.lovaszExtension_pairCutCapacity`).

For nonnegative capacities the cut function is submodular, and this formula exhibits its Lovász
extension as a sum of convex functions, in accordance with Lovász's theorem. Diagonal pairs never
cross a cut, and they contribute `|w x - w x| = 0`.

## References

* F. Bach, *Learning with submodular functions: a convex optimization perspective*,
  Section 6.2 (cut functions and total variation).
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [Fintype α]

open Classical in
/-- The Lovász extension of the indicator of the cuts crossed by one pair `s(x, y)` is
`|w x - w y|`. -/
private theorem lovaszExtension_ite_crosses (x y : α) (w : α → ℝ) :
    lovaszExtension (fun S ↦ if s(x, y).Crosses (S : Set α) then 1 else 0) w = |w x - w y| := by
  wlog hxy : w x ≤ w y generalizing x y
  · rw [Sym2.eq_swap, this y x (le_of_not_ge hxy), abs_sub_comm]
  rw [lovaszExtension_def]
  -- only the values `w x` and `w y` contribute
  have hsub : ({w x, w y} : Finset ℝ) ⊆ univ.image w := by
    intro t ht
    rcases mem_insert.1 ht with rfl | ht
    · exact mem_image_of_mem w (mem_univ x)
    · rw [mem_singleton.1 ht]
      exact mem_image_of_mem w (mem_univ y)
  rw [← sum_subset hsub]
  · rcases hxy.lt_or_eq with hlt | heq
    · rw [sum_pair hlt.ne, abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
      simp [hlt, hlt.not_ge, hlt.asymm]
      ring
    · simp [heq]
  · intro t _ ht
    simp only [mem_insert, mem_singleton, not_or] at ht
    have hx : t ≤ w x ↔ t < w x := ⟨fun h ↦ h.lt_of_ne ht.1, le_of_lt⟩
    have hy : t ≤ w y ↔ t < w y := ⟨fun h ↦ h.lt_of_ne ht.2, le_of_lt⟩
    simp [hx, hy]

/-- **The Lovász extension of a cut function** is the total variation of `w` weighted by the
capacities: the sum over unordered pairs `s(x, y)` of `c s(x, y) * |w x - w y|`. No sign condition
on the capacities is needed. -/
theorem lovaszExtension_pairCutCapacity (c : Sym2 α → ℝ) (w : α → ℝ) :
    lovaszExtension (pairCutCapacity c) w =
      ∑ p : Sym2 α, c p *
        Sym2.lift ⟨fun x y ↦ |w x - w y|, fun x y ↦ abs_sub_comm (w x) (w y)⟩ p := by
  classical
  have hcut : pairCutCapacity c =
      ∑ p : Sym2 α, c p • fun S : Finset α ↦ if p.Crosses (S : Set α) then (1 : ℝ) else 0 := by
    funext S
    rw [pairCutCapacity_def, Finset.sum_apply]
    refine sum_congr rfl fun p _ ↦ ?_
    simp
  rw [hcut, lovaszExtension_sum_left]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [lovaszExtension_smul_left]
  induction p using Sym2.inductionOn with
  | _ x y => rw [lovaszExtension_ite_crosses, Sym2.lift_mk]

end TauCeti
