/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Induction in steps of a fixed length

Let `f` assign to the points of a set `K` values `≥ t₀` in an Archimedean linearly ordered additive
group, for example times. A property which holds at the points with the value `t₀`, and which
holds at a point `q` as soon as it holds at the points with values up to some `τ ∈ [t₀, f q)` with
`f q - τ ≤ h`, holds on all of `K`, for a fixed step `h > 0`. Sweeping arguments for evolution
equations use this to advance in time steps of a fixed length.

## Main results

* `TauCeti.forall_of_forall_le_sub`: induction in steps of a fixed length `h > 0`.
-/

public section

namespace TauCeti

variable {α G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Archimedean G]

/-- **Induction in steps of a fixed length.** Let `f ≥ t₀` on a set `K`, and let `h > 0`. A property
holds on `K` if it holds at the points `q ∈ K` with `f q = t₀`, and holds at `q ∈ K` whenever it
holds at the points `z ∈ K` with `f z ≤ τ`, for some `τ ∈ [t₀, f q)` with `f q - τ ≤ h`. -/
theorem forall_of_forall_le_sub {K : Set α} {f : α → G} {P : α → Prop} {t₀ h : G} (hh : 0 < h)
    (hK : ∀ q ∈ K, t₀ ≤ f q) (h₀ : ∀ q ∈ K, f q = t₀ → P q)
    (hstep : ∀ q ∈ K, ∀ τ, t₀ ≤ τ → τ < f q → f q - τ ≤ h → (∀ z ∈ K, f z ≤ τ → P z) → P q) :
    ∀ q ∈ K, P q := by
  have key (k : ℕ) : ∀ q ∈ K, f q ≤ t₀ + k • h → P q := by
    induction k with
    | zero => exact fun q hq hqt ↦ h₀ q hq (le_antisymm (by simpa using hqt) (hK q hq))
    | succ k ih =>
      intro q hq hqt
      by_cases hqk : f q ≤ t₀ + k • h
      · exact ih q hq hqk
      refine hstep q hq _ (le_add_of_nonneg_right (nsmul_nonneg hh.le k)) (not_le.1 hqk) ?_ ih
      rwa [sub_le_iff_le_add, add_left_comm, ← succ_nsmul']
  intro q hq
  obtain ⟨k, hk⟩ := Archimedean.arch (f q - t₀) hh
  exact key k q hq (by rwa [sub_le_iff_le_add, add_comm] at hk)

end TauCeti
