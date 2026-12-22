/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Limits along the even and the odd indices

A sequence `f : ℕ → α` tends to a limit along `atTop` as soon as both its even terms `f (2 n)` and
its odd terms `f (2 n + 1)` tend to it
(`TauCeti.tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one`). This splits the limit of a
sequence given by different formulas at even and at odd indices into two limits.
-/

public section

open Filter

namespace TauCeti

/-- A sequence tends to `l` along `atTop` if its even terms `f (2 n)` and its odd terms
`f (2 n + 1)` both tend to `l`. -/
theorem tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one {α : Type*} {f : ℕ → α}
    {l : Filter α} (h₀ : Tendsto (fun n ↦ f (2 * n)) atTop l)
    (h₁ : Tendsto (fun n ↦ f (2 * n + 1)) atTop l) : Tendsto f atTop l := fun s hs ↦ by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h₀.eventually_mem hs)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h₁.eventually_mem hs)
  refine eventually_atTop.2 ⟨2 * (N₀ + N₁), fun n hn ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN₀ k (by omega)
  · exact hN₁ k (by omega)

end TauCeti
