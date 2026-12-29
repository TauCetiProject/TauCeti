/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic

/-!
# Hartogs' dichotomy needs a subsequence: the constants `0, 1, 0, 2, 0, 3, …`

Hartogs' dichotomy (`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`) says that
superharmonic functions `s k` on a connected open set `Ω`, locally uniformly bounded below,
either tend to `⊤` locally uniformly or have a *subsequence* whose ball means are locally
bounded above. This file checks on the simplest example that the passage to a subsequence cannot
be avoided.

Let `s k` be the constant `0` for even `k` and the constant `(k + 1) / 2` for odd `k`, so that the
sequence of constants is `0, 1, 0, 2, 0, 3, …` (`TauCeti.Examples.HartogsConstants.constant`).
Each `s k` is superharmonic on every set (`TauCeti.isSuperharmonicOn_const`) and the family is
bounded below by `0` (`TauCeti.Examples.HartogsConstants.constant_nonneg`), so the dichotomy
applies. On any ball of positive radius:

* the means of `s k` are the constants themselves, so they do not tend to `⊤`
  (`TauCeti.Examples.HartogsConstants.not_tendsto_ballMean_top`) and are not eventually bounded
  above (`TauCeti.Examples.HartogsConstants.not_exists_eventually_ballMean_le`);
* the sequence does not tend to `⊤` locally uniformly on any nonempty set, which is the failure
  of the first alternative (`TauCeti.Examples.HartogsConstants.not_forall_eventually_lt`);
* the subsequence of zeros `s (2 j) = 0` has locally bounded means, which is the second
  alternative with the subsequence `j ↦ 2 j`
  (`TauCeti.Examples.HartogsConstants.exists_strictMono_ballMean_le`).

In the sign convention of subharmonic functions `u = -s`, these are the constants
`0, -1, 0, -2, 0, -3, …`, whose means neither tend to `-∞` nor stay bounded below, while the
subsequence of zeros converges. The statements hold for any open set, in particular for the
unit disc of `ℂ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti.Examples.HartogsConstants

open MeasureTheory Metric Set Filter Topology

/-- The constants `0, 1, 0, 2, 0, 3, …`: zero at even indices, `(k + 1) / 2` at odd `k`. -/
def constant (k : ℕ) : ℝ := if Even k then 0 else ((k + 1) / 2 : ℕ)

@[simp]
theorem constant_two_mul (j : ℕ) : constant (2 * j) = 0 := by
  simp [constant]

@[simp]
theorem constant_two_mul_add_one (j : ℕ) : constant (2 * j + 1) = j + 1 := by
  have : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  simp [constant, this]

/-- The constants are nonnegative, so the sequence is uniformly bounded below, as Hartogs'
dichotomy requires. -/
theorem constant_nonneg (k : ℕ) : 0 ≤ constant k := by
  unfold constant
  split_ifs <;> positivity

/-- The constants vanish for infinitely many indices. -/
theorem frequently_constant_eq_zero : ∃ᶠ k in atTop, constant k = 0 :=
  frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, constant_two_mul N⟩

/-- The constants exceed every real bound for infinitely many indices. -/
theorem frequently_lt_constant (C : ℝ) : ∃ᶠ k in atTop, C < constant k := by
  refine frequently_atTop.2 fun N ↦ ⟨2 * (N + ⌈C⌉₊) + 1, by omega, ?_⟩
  rw [constant_two_mul_add_one]
  push_cast
  linarith [Nat.le_ceil C, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {Ω : Set E} {x : E} {r : ℝ}

/-- Along the whole sequence the ball means do not tend to `⊤`: infinitely many vanish. -/
theorem not_tendsto_ballMean_top (hr : 0 < r) :
    ¬ Tendsto (fun k ↦ ballMean (fun _ ↦ (constant k : EReal)) x r μ) atTop (𝓝 ⊤) := by
  intro h
  have hev := h.eventually (eventually_gt_nhds (EReal.zero_lt_top))
  obtain ⟨k, hk, hk0⟩ := (hev.and_frequently frequently_constant_eq_zero).exists
  rw [ballMean_const _ hr, hk0] at hk
  exact lt_irrefl _ hk

/-- Along the whole sequence the ball means are not eventually bounded above by any real
constant: infinitely many exceed it. -/
theorem not_exists_eventually_ballMean_le (hr : 0 < r) :
    ¬ ∃ C : ℝ, ∀ᶠ k in atTop, ballMean (fun _ ↦ (constant k : EReal)) x r μ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk, hCk⟩ := (hC.and_frequently (frequently_lt_constant C)).exists
  rw [ballMean_const _ hr, EReal.coe_le_coe_iff] at hk
  exact hk.not_gt hCk

omit [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The first alternative of Hartogs' dichotomy fails on every nonempty set: the sequence
does not tend to `⊤` uniformly on the compact set `{x}`. -/
theorem not_forall_eventually_lt (hΩ : Ω.Nonempty) :
    ¬ ∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ y ∈ K, (M : EReal) < constant k := by
  obtain ⟨x, hx⟩ := hΩ
  intro h
  obtain ⟨k, hk, hk0⟩ := ((h {x} (singleton_subset_iff.2 hx) isCompact_singleton 0).and_frequently
    frequently_constant_eq_zero).exists
  have := hk x rfl
  rw [hk0] at this
  exact lt_irrefl _ this

/-- The second alternative of Hartogs' dichotomy holds on every open set, along the
subsequence of zeros `j ↦ 2 j`: every point is the centre of a closed ball in `Ω` over which
the means of the subsequence are eventually bounded above by a real constant. -/
theorem exists_strictMono_ballMean_le (hΩ : IsOpen Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
      ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (fun _ ↦ (constant (φ j) : EReal)) x r μ ≤ C := by
  refine ⟨(2 * ·), strictMono_mul_left_of_pos two_pos, fun x hx ↦ ?_⟩
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨R / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hRΩ, 0,
    Eventually.of_forall fun j ↦ ?_⟩
  rw [ballMean_const _ (by positivity), constant_two_mul]

end TauCeti.Examples.HartogsConstants
