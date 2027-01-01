/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Finite families of predicates without zero sums

Let `p i` be finitely many predicates on an additive commutative monoid `G`. This file is about the
condition that `0 = ∑ i, g i`, with each `g i` either `0` or satisfying `p i`, only for `g = 0`. It
passes to subfamilies (`TauCeti.forall_eq_zero_of_sum_eq_zero_comp`), and for two predicates on a
group it says that no nonzero `g` satisfies `p 0` while `-g` satisfies `p 1`
(`TauCeti.forall_eq_zero_of_sum_eq_zero_fin_two_iff`).

The wave front conditions for products of finitely many distributions have this form, with `p i` the
membership in the fiber of the wave front set of the `i`-th factor.
-/

public section

namespace TauCeti

variable {ι κ G : Type*} [Fintype ι] [Fintype κ]

/-- If `0 = ∑ i, g i`, with each `g i` either `0` or satisfying `p i`, only for `g = 0`, then the
same holds for each subfamily `p ∘ f` of the predicates. -/
theorem forall_eq_zero_of_sum_eq_zero_comp [AddCommMonoid G] {p : ι → G → Prop}
    (h : ∀ g : ι → G, (∀ i, g i = 0 ∨ p i (g i)) → ∑ i, g i = 0 → g = 0) {f : κ → ι}
    (hf : Function.Injective f) (g : κ → G) (hg : ∀ k, g k = 0 ∨ p (f k) (g k))
    (hsum : ∑ k, g k = 0) : g = 0 := by
  have h0 := h (Function.extend f g 0) (fun i ↦ ?_) ?_
  · ext k
    simpa [hf.extend_apply] using congrFun h0 (f k)
  · by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi
      simpa [hf.extend_apply] using hg k
    · exact Or.inl (Function.extend_apply' _ _ _ hi)
  · rwa [Finset.sum_extend_zero_of_injective g hf fun _ ↦ Finset.mem_univ _]

/-- For two predicates `p 0` and `p 1` on a group, `0 = g 0 + g 1`, with each `g i` either `0` or
satisfying `p i`, only for `g = 0`, exactly when no `a ≠ 0` satisfies `p 0` while `-a` satisfies
`p 1`. -/
theorem forall_eq_zero_of_sum_eq_zero_fin_two_iff [AddCommGroup G] {p : Fin 2 → G → Prop} :
    (∀ g : Fin 2 → G, (∀ i, g i = 0 ∨ p i (g i)) → ∑ i, g i = 0 → g = 0) ↔
      ∀ a, a ≠ 0 → p 0 a → ¬ p 1 (-a) := by
  refine ⟨fun h a ha h₀ h₁ ↦ ha ?_, fun h g hg hsum ↦ ?_⟩
  · exact congrFun (h ![a, -a] (Fin.forall_fin_two.2 ⟨Or.inr h₀, Or.inr h₁⟩) (by simp)) 0
  · rw [Fin.sum_univ_two] at hsum
    have h1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hsum
    have h0 : g 0 = 0 := by
      by_contra h0
      exact h _ h0 ((hg 0).resolve_left h0) (h1 ▸ (hg 1).resolve_left (by simpa [h1] using h0))
    ext i
    fin_cases i <;> simp [h0, h1]

end TauCeti
