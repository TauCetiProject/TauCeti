/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Linear growth of functions with bounded oscillation

If a function `g : ℝ → E` into a seminormed group oscillates by at most `K` on every interval
`[t, t + δ]` with `t ≥ a`, then it moves by at most `K` on each step of length `δ`, so
`‖g(t)‖ ≤ ‖g(a)‖ + K ⌈(t - a)/δ⌉`, and `g` grows at most linearly. Tauberian theorems use this to
see that a function of slowly decaying oscillation has an absolutely convergent Laplace integral
on the open right half-line.

## Main results

* `TauCeti.isBigO_id_of_forall_norm_sub_le`: a function whose oscillation on intervals of a fixed
  length beyond some point is bounded is `O(t)` as `t → ∞`.
* `TauCeti.isBigO_id_of_forall_mul_norm_sub_le`: the same when the oscillation on `[t, t + δ]` is
  at most `M / t`, the hypothesis of Tauberian theorems for the function itself.
-/

public section

open Asymptotics Filter Set

namespace TauCeti

variable {E : Type*} [SeminormedAddGroup E] {g : ℝ → E} {a δ K : ℝ}

/-- A function whose oscillation on every interval `[t, t + δ]` with `t ≥ a` is at most `K` moves
by at most `n K` on `[a, a + n δ]`. -/
private theorem norm_sub_le_natCast_mul_of_forall_norm_sub_le
    (hK : ∀ t ≥ a, ∀ u ∈ Icc t (t + δ), ‖g u - g t‖ ≤ K) (n : ℕ) :
    ∀ t ∈ Icc a (a + n * δ), ‖g t - g a‖ ≤ n * K := by
  induction n with
  | zero =>
    intro t ht
    obtain rfl : t = a := le_antisymm (by simpa using ht.2) ht.1
    simp
  | succ n ih =>
    intro t ⟨hat, htn⟩
    push_cast at htn ⊢
    have hδ : 0 ≤ δ := by nlinarith [n.cast_nonneg (α := ℝ)]
    have hK0 : 0 ≤ K := by simpa using hK a le_rfl a ⟨le_rfl, by linarith⟩
    by_cases h : t ≤ a + δ
    · exact (hK a le_rfl t ⟨hat, h⟩).trans (by nlinarith [n.cast_nonneg (α := ℝ)])
    · have h1 : t - δ ∈ Icc a (a + n * δ) := ⟨by linarith, by linarith⟩
      calc ‖g t - g a‖ ≤ ‖g t - g (t - δ)‖ + ‖g (t - δ) - g a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K + n * K := add_le_add (hK (t - δ) h1.1 t ⟨by linarith, by linarith⟩) (ih _ h1)
        _ = (n + 1) * K := by ring

/-- **Bounded oscillation gives linear growth.** If `‖g(u) - g(t)‖ ≤ K` whenever
`a ≤ t ≤ u ≤ t + δ`, for some `δ > 0`, then `g(t) = O(t)` as `t → ∞`. -/
theorem isBigO_id_of_forall_norm_sub_le (hδ : 0 < δ)
    (hK : ∀ t ≥ a, ∀ u ∈ Icc t (t + δ), ‖g u - g t‖ ≤ K) :
    g =O[atTop] id := by
  -- Work beyond `b = max a 1`, where `t ≥ 1` and `(t - b) / δ ≤ t / δ`.
  set b : ℝ := max a 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hKb : ∀ t ≥ b, ∀ u ∈ Icc t (t + δ), ‖g u - g t‖ ≤ K := fun t ht ↦
    hK t ((le_max_left _ _).trans ht)
  have hK0 : 0 ≤ K := by simpa using hKb b le_rfl b ⟨le_rfl, by linarith⟩
  refine IsBigO.of_bound (‖g b‖ + (δ⁻¹ + 1) * K) ?_
  filter_upwards [eventually_ge_atTop b] with t hbt
  have ht1 : 1 ≤ t := hb1.trans hbt
  set n : ℕ := ⌈(t - b) / δ⌉₊
  have hn : t ∈ Icc b (b + n * δ) := by
    refine ⟨hbt, ?_⟩
    have := Nat.le_ceil ((t - b) / δ)
    rw [div_le_iff₀ hδ] at this
    linarith
  have hn' : (n : ℝ) ≤ t * δ⁻¹ + t := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hbt) hδ.le)).le
    have h' : (t - b) / δ ≤ t * δ⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
      linarith
    linarith
  rw [id, Real.norm_of_nonneg (by linarith)]
  calc ‖g t‖ ≤ ‖g b‖ + ‖g t - g b‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖g b‖ * t + (t * δ⁻¹ + t) * K := by
      gcongr
      · exact le_mul_of_one_le_right (norm_nonneg _) ht1
      · exact (norm_sub_le_natCast_mul_of_forall_norm_sub_le hKb n t hn).trans
          (mul_le_mul_of_nonneg_right hn' hK0)
    _ = (‖g b‖ + (δ⁻¹ + 1) * K) * t := by ring

/-- **Decaying oscillation gives linear growth.** If `t ‖g(u) - g(t)‖ ≤ M` whenever
`τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`, then `g(t) = O(t)` as `t → ∞`. -/
theorem isBigO_id_of_forall_mul_norm_sub_le {τ M : ℝ} (hδ : 0 < δ)
    (hM : ∀ t ≥ τ, ∀ u ∈ Icc t (t + δ), t * ‖g u - g t‖ ≤ M) :
    g =O[atTop] id :=
  isBigO_id_of_forall_norm_sub_le (a := max τ 1) hδ fun t ht u hu ↦
    (le_mul_of_one_le_left (norm_nonneg _) ((le_max_right _ _).trans ht)).trans
      (hM t ((le_max_left _ _).trans ht) u hu)

end TauCeti
