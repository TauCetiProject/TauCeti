/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring

/-!
# Bounds that propagate along a dilation

Let `K` be an Archimedean linearly ordered semifield, `C > 1` and `x₁ > 0`. If a function `g` on `K`
satisfies `g (C * x) ≤ g x` for every `x ≥ x₁` and `g ≤ M` on the interval `[x₁, C * x₁]`, then
`g ≤ M` on the whole half-line `[x₁, ∞)`. The intervals `[x₁, C ^ (n + 1) * x₁]` exhaust this
half-line, and the bound passes from one of them to the next by the dilation.

## Main statements

* `TauCeti.le_of_mem_Ici_of_map_mul_le`: the bound on `[x₁, C * x₁]` extends to `[x₁, ∞)`.
-/

public section

open Set

namespace TauCeti

variable {K β : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [ExistsAddOfLE K] [Preorder β] {g : K → β} {C x₁ x : K} {M : β}

/-- A function that does not increase under the dilation `x ↦ C * x` on `[x₁, ∞)`, with
`C > 1` and `x₁ > 0`, and that is bounded above by `M` on `[x₁, C * x₁]`, is bounded above by
`M` on `[x₁, ∞)`. -/
theorem le_of_mem_Ici_of_map_mul_le (hC : 1 < C) (hx₁ : 0 < x₁)
    (hg : ∀ y ∈ Ici x₁, g (C * y) ≤ g y) (hM : ∀ y ∈ Icc x₁ (C * x₁), g y ≤ M)
    (hx : x ∈ Ici x₁) : g x ≤ M := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have key : ∀ n : ℕ, ∀ y ∈ Icc x₁ (C ^ (n + 1) * x₁), g y ≤ M := by
    intro n
    induction n with
    | zero => simpa only [zero_add, pow_one] using hM
    | succ n ih =>
      intro y hy
      by_cases hle : y ≤ C ^ (n + 1) * x₁
      · exact ih y ⟨hy.1, hle⟩
      have hCn : C * x₁ ≤ C ^ (n + 1) * x₁ :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hC.le n.succ_ne_zero) hx₁.le
      have hlow : x₁ ≤ y / C := by
        rw [le_div_iff₀ hC0, mul_comm]
        exact hCn.trans (not_le.mp hle).le
      have hup : y / C ≤ C ^ (n + 1) * x₁ := by
        rw [div_le_iff₀ hC0]
        calc y ≤ C ^ (n + 1 + 1) * x₁ := hy.2
          _ = C ^ (n + 1) * x₁ * C := by rw [pow_succ]; ring
      calc g y = g (C * (y / C)) := by rw [mul_div_cancel₀ y hC0.ne']
        _ ≤ g (y / C) := hg _ hlow
        _ ≤ M := ih _ ⟨hlow, hup⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / x₁) hC
  refine key n x ⟨hx, ?_⟩
  rw [div_lt_iff₀ hx₁] at hn
  exact hn.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC.le n.le_succ) hx₁.le)

end TauCeti

end
