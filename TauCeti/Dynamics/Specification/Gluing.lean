/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Gluing orbit segments into a pseudo-orbit

Given orbit segments of a map `f` and connecting orbits between them, one can run through the
segments one after the other, following a connecting orbit from the end of each segment to the start
of the next. The result is a pseudo-orbit of `f`: a sequence `ξ` with `dist (f (ξ t)) (ξ (t + 1))`
small for all `t`. With a shadowing lemma this gives specification properties.

## Main results

* `TauCeti.exists_pseudoOrbit_of_transitions`: if for every `i < k` any two points are connected, up
  to `α`, by an orbit segment whose length lies in the set `S i`, then `k + 1` orbit segments are
  glued into a `2 α`-pseudo-orbit in which the gap after the `i`-th segment lies in `S i`.
-/

public section

open Function

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {f : X → X} {α : ℝ}

/-- From the time `T` on, a pseudo-orbit `ξ` can be replaced by a connecting orbit of length `n` and
then the orbit of `z`. The connecting orbit starts at a point `w` that is close to the point that
the orbit reaches from the time `T - 1`, and arrives close to `z`. -/
private theorem exists_splice (hα : 0 < α) {ξ : ℕ → X}
    (hξ : ∀ t, dist (f (ξ t)) (ξ (t + 1)) < 2 * α) {T n : ℕ} {w z : X}
    (hw : ∀ s, T = s + 1 → dist w (f (ξ s)) < α) (hz : dist (f^[n] w) z < α) :
    ∃ ζ : ℕ → X, (∀ t, dist (f (ζ t)) (ζ (t + 1)) < 2 * α) ∧ (∀ t < T, ζ t = ξ t) ∧
      ∀ t, ζ (T + n + t) = f^[t] z := by
  obtain ⟨ζ, h₁, h₂, h₃⟩ : ∃ ζ : ℕ → X, (∀ t < T, ζ t = ξ t) ∧ (∀ t < n, ζ (T + t) = f^[t] w) ∧
      ∀ t, ζ (T + n + t) = f^[t] z := by
    refine ⟨fun t ↦ if t < T then ξ t else if t < T + n then f^[t - T] w else f^[t - (T + n)] z,
      fun t ht ↦ by simp [ht], fun t ht ↦ by simp [ht], fun t ↦ ?_⟩
    simp only [show ¬ T + n + t < T by omega, show ¬ T + n + t < T + n by omega, ite_false,
      Nat.add_sub_cancel_left]
  have hα₂ : α < 2 * α := by linarith
  refine ⟨ζ, fun t ↦ ?_, h₁, h₃⟩
  rcases lt_trichotomy (t + 1) T with ht | ht | ht
  · rw [h₁ t (by omega), h₁ (t + 1) ht]
    exact hξ t
  · -- the jump onto the connecting orbit, or onto the orbit of `z` if `n = 0`
    rw [h₁ t (by omega), ht]
    have hw' := hw t ht.symm
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [show ζ T = z by simpa using h₃ 0]
      rw [iterate_zero, id_eq] at hz
      linarith [dist_triangle_left (f (ξ t)) z w]
    · rw [show ζ T = w by simpa using h₂ 0 hn, dist_comm]
      exact hw'.trans hα₂
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 ht)
    rcases lt_trichotomy (s + 1) n with hs | hs | hs
    · rw [h₂ s (by omega), add_assoc, h₂ (s + 1) hs, iterate_succ_apply', dist_self]
      linarith
    · -- the jump onto the orbit of `z`
      rw [h₂ s (by omega), add_assoc, hs, show ζ (T + n) = z by simpa using h₃ 0,
        ← iterate_succ_apply' f, Nat.succ_eq_add_one, hs]
      exact hz.trans hα₂
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hs)
      rw [← add_assoc, h₃ r, add_assoc _ r 1, h₃ (r + 1), iterate_succ_apply', dist_self]
      linarith

/-- **Gluing orbit segments.** Suppose that for every `i < k` any two points `u` and `z` are
connected, up to `α`, by an orbit segment with a length in `S i`. Let the segments
`x i, …, f^[length i - 1] (x i)`, `i ≤ k`, be given. Then there are a `2 α`-pseudo-orbit `ξ` of `f`
and start times `start i`, with `start 0 = 0` and `start (i + 1) - (start i + length i) ∈ S i`,
such that `ξ` runs through the `i`-th segment from the time `start i` on. -/
theorem exists_pseudoOrbit_of_transitions (hα : 0 < α) {S : ℕ → Set ℕ} {k : ℕ}
    (hS : ∀ i < k, ∀ u z : X, ∃ n ∈ S i, ∃ w, dist w u < α ∧ dist (f^[n] w) z < α)
    (x : ℕ → X) (length : ℕ → ℕ) :
    ∃ (ξ : ℕ → X) (start : ℕ → ℕ), (∀ t, dist (f (ξ t)) (ξ (t + 1)) < 2 * α) ∧ start 0 = 0 ∧
      (∀ i < k, ∃ n ∈ S i, start (i + 1) = start i + length i + n) ∧
      ∀ i ≤ k, ∀ t < length i, ξ (start i + t) = f^[t] (x i) := by
  -- the induction also keeps track of the order of the segments
  suffices h : ∃ (ξ : ℕ → X) (start : ℕ → ℕ), (∀ t, dist (f (ξ t)) (ξ (t + 1)) < 2 * α) ∧
      start 0 = 0 ∧ (∀ i < k, ∃ n ∈ S i, start (i + 1) = start i + length i + n) ∧
      (∀ i ≤ k, ∀ t < length i, ξ (start i + t) = f^[t] (x i)) ∧
      ∀ i ≤ k, start i + length i ≤ start k + length k by
    obtain ⟨ξ, start, h₁, h₂, h₃, h₄, -⟩ := h
    exact ⟨ξ, start, h₁, h₂, h₃, h₄⟩
  induction k with
  | zero =>
    refine ⟨fun t ↦ f^[t] (x 0), fun _ ↦ 0, fun t ↦ ?_, rfl, by simp, fun i hi t _ ↦ ?_,
      fun i hi ↦ ?_⟩
    · simp only [iterate_succ_apply', dist_self]
      positivity
    · rw [Nat.le_zero.1 hi, zero_add]
    · rw [Nat.le_zero.1 hi]
  | succ k ih =>
    obtain ⟨ξ, start, hξ, h0, hstep, hseg, hle⟩ := ih fun i hi ↦ hS i (by omega)
    -- connect the point reached at the end of the `k`-th segment to `x (k + 1)`
    obtain ⟨n, hn, w, hw, hwz⟩ := hS k k.lt_succ_self (f (ξ (start k + length k - 1))) (x (k + 1))
    obtain ⟨ζ, hζ, hζξ, hζx⟩ := exists_splice hα hξ (T := start k + length k) (w := w)
      (fun s hs ↦ by rwa [hs, Nat.add_sub_cancel] at hw) hwz
    refine ⟨ζ, update start (k + 1) (start k + length k + n), hζ, ?_, fun i hi ↦ ?_,
      fun i hi t ht ↦ ?_, fun i hi ↦ ?_⟩
    · rwa [update_of_ne (Nat.succ_ne_zero k).symm]
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
      · rw [update_of_ne (by omega), update_of_ne (by omega)]
        exact hstep i hi
      · rw [update_self, update_of_ne (by omega)]
        exact ⟨n, hn, rfl⟩
    · rcases hi.lt_or_eq with hi | rfl
      · rw [update_of_ne hi.ne, hζξ _ (by have := hle i (by omega); omega)]
        exact hseg i (by omega) t ht
      · rw [update_self, hζx]
    · rcases hi.lt_or_eq with hi | rfl
      · rw [update_of_ne hi.ne, update_self]
        have := hle i (by omega)
        omega
      · rfl

end TauCeti
