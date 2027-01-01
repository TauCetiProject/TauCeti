/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.RowStochastic
public import TauCeti.GameTheory.Regret.Matching.Basic
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz

/-!
# The Blum–Mansour reduction from swap regret to external regret

Let `A b` be online algorithms over the finite action type `ι`, one for each action `b`. The
Blum–Mansour master algorithm `TauCeti.OnlineAlgorithm.blumMansour A` runs all of them. At time
`t` the strategies of the copies are the rows of a matrix `Q t`, and the master plays the vector
`p t = Matrix.stationaryVector (Q t)`: a stationary distribution of `Q t` if there is one, and `0`
otherwise. Once the payoffs `u t` are revealed, the copy `b` receives its share `p t b • u t` of
them.

The plays are always stationary, `p t ᵥ* Q t = p t`, since `0` is a left fixed vector too. If `ι`
is nonempty and the copies play mixed strategies, then `Q t` is row-stochastic, so it has a
stationary distribution and `p t` is a mixed strategy. In that case playing `p t` is the same as
choosing a copy `b` with probability `p t b` and then an action from its strategy `Q t b`.

Stationarity alone, with or without this probabilistic interpretation, implies that a map `φ` of
the actions gains exactly the sum over `b` of the regrets of the copy `b` against the action
`φ b`. The copies can be compared with independently chosen actions, so the swap regret of the
master is the sum of the external regrets of the copies (`TauCeti.swapRegret_eq_sum_iSup_regret`).

If every copy is regret matching over `n` actions and the payoffs have range `Δ`, the payoffs of
the copy `b` have range `p t b * Δ` at time `t`, and the time-varying regret bound of regret
matching gives swap regret at most `Δ n √T`.

## Main definitions

* `TauCeti.OnlineAlgorithm.blumMansour A`: the master algorithm of the family `A`.

## Main results

* `TauCeti.sum_regret_smul_eq`, `TauCeti.swapRegret_eq_sum_iSup_regret`: for stationary plays, the
  gain of each map of the actions and the swap regret, as sums of regrets of the copies.
* `TauCeti.OnlineAlgorithm.blumMansour_play`, `TauCeti.OnlineAlgorithm.blumMansour_play_vecMul`:
  the play of the master is `Matrix.stationaryVector` of the matrix of strategies of the copies, and
  so it is always stationary for that matrix.
* `TauCeti.OnlineAlgorithm.blumMansour_mem_simplex`: if there is at least one action and the copies
  play mixed strategies, the master plays mixed strategies.
* `TauCeti.OnlineAlgorithm.swapRegret_blumMansour_play_le`: the swap regret of the master is at most
  the sum of bounds for the external regrets of the copies.
* `TauCeti.swapRegret_le_of_regretMatching`,
  `TauCeti.OnlineAlgorithm.swapRegret_blumMansour_regretMatching_play_le`: with regret matching for
  every copy, the swap regret is at most `Δ n √T`.

## References

* A. Blum and Y. Mansour, *From external to internal regret*, J. Mach. Learn. Res. **8** (2007),
  1307–1324, Section 3, Theorem 5, for the reduction. They state it for losses and for algorithms
  with an arbitrary external regret bound.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Swap regret of stationary plays -/

/-- If each play `p t` is stationary for the matrix `Q t`, the gain from the map `φ` of the actions
is the sum over `b` of the regrets of the plays `Q t b` against the action `φ b`, for the payoffs
`p t b • u t`. Neither `p t` nor the rows of `Q t` need to be mixed strategies. -/
theorem sum_regret_smul_eq {p : ℕ → ι → ℝ} {Q : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hstat : ∀ t < T, p t ᵥ* Q t = p t) (u : ℕ → ι → ℝ) (φ : ι → ι) :
    ∑ b, regret (fun t ↦ Q t b) (fun t ↦ p t b • u t) T (φ b) =
      ∑ t ∈ range T, ∑ a, p t a * (u t (φ a) - u t a) := by
  simp only [regret_def]
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  -- By stationarity, the strategies of the copies, weighted by `p t`, earn as much as `p t`.
  have h : ∑ b, p t b * (Q t b ⬝ᵥ u t) = p t ⬝ᵥ u t := by
    simpa only [hstat t (mem_range.1 ht), dotProduct, mulVec] using
      dotProduct_mulVec (p t) (Q t) (u t)
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul, mul_sub, sum_sub_distrib, h]
  rw [dotProduct]

/-- **The Blum–Mansour identity.** If each play `p t` is stationary for the matrix `Q t`, the swap
regret of `p` is the sum over `b` of the external regrets of the plays `Q t b` for the payoffs
`p t b • u t`. Neither `p t` nor the rows of `Q t` need to be mixed strategies. -/
theorem swapRegret_eq_sum_iSup_regret {p : ℕ → ι → ℝ} {Q : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hstat : ∀ t < T, p t ᵥ* Q t = p t) (u : ℕ → ι → ℝ) :
    swapRegret p u T = ∑ b, ⨆ a, regret (fun t ↦ Q t b) (fun t ↦ p t b • u t) T a := by
  apply le_antisymm
  · refine swapRegret_le_iff.2 fun φ ↦ ?_
    rw [← sum_regret_smul_eq hstat]
    exact sum_le_sum fun b _ ↦ le_ciSup (Finite.bddAbove_range _) (φ b)
  · -- Each copy has a best action `φ b`, and `φ` gains the sum of the external regrets.
    have hmax (b : ι) : ∃ a, regret (fun t ↦ Q t b) (fun t ↦ p t b • u t) T a =
        ⨆ a, regret (fun t ↦ Q t b) (fun t ↦ p t b • u t) T a :=
      have : Nonempty ι := ⟨b⟩
      exists_eq_ciSup_of_finite
    choose φ hφ using hmax
    simp only [← hφ]
    exact (sum_regret_smul_eq hstat u φ).trans_le (le_swapRegret p u T φ)

/-- If each play `p t` is stationary for the matrix `Q t` and the regrets of the plays `Q t b` for
the payoffs `p t b • u t` are at most `R b`, the swap regret of `p` is at most `∑ b, R b`. -/
theorem swapRegret_le_sum_of_regret_le {p : ℕ → ι → ℝ} {Q : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hstat : ∀ t < T, p t ᵥ* Q t = p t) {u : ℕ → ι → ℝ} {R : ι → ℝ}
    (hR : ∀ b a, regret (fun t ↦ Q t b) (fun t ↦ p t b • u t) T a ≤ R b) :
    swapRegret p u T ≤ ∑ b, R b :=
  (swapRegret_eq_sum_iSup_regret hstat u).trans_le <| sum_le_sum fun b _ ↦
    have : Nonempty ι := ⟨b⟩
    ciSup_le (hR b)

/-! ### Regret matching for every copy -/

/-- Let the plays `p t` be mixed strategies, stationary for the matrix whose row `b` is the
strategy of regret matching for the payoffs `p s b • u s` of the rounds `s < t`. If at each time
`t < T` any two payoffs differ by at most `Δ t`, the swap regret of `p` is at most
`n √(∑_{t<T} Δ t ^ 2)`, where `n` is the number of actions. -/
theorem swapRegret_le_of_regretMatching_of_ranges {p u : ℕ → ι → ℝ} {Δ : ℕ → ℝ} {T : ℕ}
    (hp : ∀ t < T, p t ∈ simplex ι)
    (hstat : ∀ t < T, p t ᵥ* of (fun b ↦ regretMatching.play (fun s ↦ p s b • u s) t) = p t)
    (hu : ∀ t < T, ∀ a b, u t a - u t b ≤ Δ t) :
    swapRegret p u T ≤ Fintype.card ι * √(∑ t ∈ range T, Δ t ^ 2) := by
  -- The payoffs of the copy `b` have range `p t b * Δ t` at time `t`.
  have hR (b a : ι) : regret (regretMatching.play fun s ↦ p s b • u s) (fun t ↦ p t b • u t) T a ≤
      √(Fintype.card ι * ∑ t ∈ range T, (p t b * Δ t) ^ 2) := by
    simpa only [← regretMatching_play] using
      regret_regretMatchingStrategy_regretMatchingRegret_le_of_ranges (fun t ↦ p t b • u t)
        (fun t ↦ p t b * Δ t) (fun t ht a c ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub] using
            mul_le_mul_of_nonneg_left (hu t ht a c) ((mem_simplex_iff.1 (hp t ht)).1 b)) a
  -- The squares of these ranges have sum at most `Δ t ^ 2` over the copies.
  have hsq : ∑ b, ∑ t ∈ range T, (p t b * Δ t) ^ 2 ≤ ∑ t ∈ range T, Δ t ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun t ht ↦ ?_
    obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 (hp t (mem_range.1 ht))
    have h1 : ∑ b, p t b ^ 2 ≤ 1 := by
      simpa [hp1] using sum_sq_le_sq_sum_of_nonneg (s := univ) fun b _ ↦ hp0 b
    simpa only [mul_pow, ← sum_mul, one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (Δ t))
  calc swapRegret p u T
      ≤ ∑ b, √(Fintype.card ι * ∑ t ∈ range T, (p t b * Δ t) ^ 2) :=
        swapRegret_le_sum_of_regret_le hstat hR
    _ ≤ √(Fintype.card ι) * √(∑ b, Fintype.card ι * ∑ t ∈ range T, (p t b * Δ t) ^ 2) :=
        sum_sqrt_le_sqrt_card_mul_sqrt_sum univ fun b _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun t _ ↦ sq_nonneg _)
    _ = Fintype.card ι * √(∑ b, ∑ t ∈ range T, (p t b * Δ t) ^ 2) := by
        rw [← mul_sum, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ Fintype.card ι * √(∑ t ∈ range T, Δ t ^ 2) := by gcongr

/-- Let the plays `p t` be mixed strategies, stationary for the matrix whose row `b` is the
strategy of regret matching for the payoffs `p s b • u s` of the rounds `s < t`. For payoffs of
range `Δ`, the swap regret of `p` is at most `Δ n √T`, where `n` is the number of actions. -/
theorem swapRegret_le_of_regretMatching {p u : ℕ → ι → ℝ} {Δ : ℝ} (hu : HasRange u Δ) {T : ℕ}
    (hp : ∀ t < T, p t ∈ simplex ι)
    (hstat : ∀ t < T, p t ᵥ* of (fun b ↦ regretMatching.play (fun s ↦ p s b • u s) t) = p t) :
    swapRegret p u T ≤ Δ * Fintype.card ι * √T := by
  cases isEmpty_or_nonempty ι
  · simp [swapRegret_def]
  · refine (swapRegret_le_of_regretMatching_of_ranges hp hstat fun t _ ↦ hu.sub_le t).trans_eq ?_
    have h := sqrt_mul_sum_range_const_sq hu.nonneg 1 T
    rw [Nat.cast_one, one_mul, one_mul] at h
    rw [h]
    ring

/-! ### The master algorithm -/

namespace OnlineAlgorithm

/-- The Blum–Mansour master algorithm of the online algorithms `A b`, one for each action `b`. At
time `t` it plays `Matrix.stationaryVector` of the matrix whose row `b` is the strategy of `A b`
for the payoffs `p s b • u s` of the rounds `s < t`, where `p s` is the play of the master at time
`s` and `u s` is the payoff vector: a stationary distribution of this matrix if there is one, and
`0` otherwise. A stationary distribution exists when there is at least one action and the
algorithms `A b` play mixed strategies. -/
noncomputable def blumMansour (A : ι → OnlineAlgorithm ι) : OnlineAlgorithm ι := fun t history ↦
  stationaryVector <| of fun b ↦ A b t fun s ↦
    blumMansour A s (fun r ↦ history (r.castLE s.isLt.le)) b • history s
termination_by t => t
decreasing_by exact s.isLt

variable {A : ι → OnlineAlgorithm ι}

/-- On a nonempty action type, the master algorithm of algorithms that play mixed strategies plays
mixed strategies. -/
theorem blumMansour_mem_simplex [Nonempty ι] (hA : ∀ b t h, A b t h ∈ simplex ι) (t : ℕ)
    (history : Fin t → ι → ℝ) : blumMansour A t history ∈ simplex ι := by
  classical
  rw [blumMansour, stationaryVector_mem_simplex_iff]
  exact rowStochastic.exists_stationary_distribution
    (mem_rowStochastic_iff_forall_mem_simplex.2 fun b ↦ hA b t _)

/-- Against the payoff sequence `u`, the play of the master algorithm at time `t` is
`Matrix.stationaryVector` of the matrix whose row `b` is the play of `A b` against the payoffs
`p s b • u s`, where `p s` is the play of the master at time `s`. This is a recursive equation, as
the right-hand side depends on the plays of the master at the times `s < t`. -/
theorem blumMansour_play (A : ι → OnlineAlgorithm ι) (u : ℕ → ι → ℝ) (t : ℕ) :
    (blumMansour A).play u t = stationaryVector
      (of fun b ↦ (A b).play (fun s ↦ (blumMansour A).play u s b • u s) t) := by
  rw [play_def, blumMansour]
  simp only [play_def, Fin.val_castLE]

/-- Against the payoff sequence `u`, the play of the master algorithm at time `t` is stationary for
the matrix whose row `b` is the play of `A b` against the payoffs `p s b • u s`, where `p s` is the
play of the master at time `s`. -/
@[simp]
theorem blumMansour_play_vecMul (A : ι → OnlineAlgorithm ι) (u : ℕ → ι → ℝ) (t : ℕ) :
    (blumMansour A).play u t ᵥ*
        of (fun b ↦ (A b).play (fun s ↦ (blumMansour A).play u s b • u s) t) =
      (blumMansour A).play u t := by
  rw [blumMansour_play A u t]
  exact stationaryVector_vecMul _

/-- **The Blum–Mansour reduction.** If `A b` has regret at most `R b` after `T` rounds against its
share `p t b • u t` of the payoffs, where `p t` is the play of the master algorithm, the swap
regret of the master algorithm is at most `∑ b, R b`. -/
theorem swapRegret_blumMansour_play_le {u : ℕ → ι → ℝ} {T : ℕ} {R : ι → ℝ}
    (hR : ∀ b a, regret ((A b).play fun t ↦ (blumMansour A).play u t b • u t)
      (fun t ↦ (blumMansour A).play u t b • u t) T a ≤ R b) :
    swapRegret ((blumMansour A).play u) u T ≤ ∑ b, R b :=
  swapRegret_le_sum_of_regret_le (fun t _ ↦ blumMansour_play_vecMul A u t) hR

/-- With regret matching for every copy, the master algorithm has swap regret at most `Δ n √T` after
`T` rounds against every payoff sequence of range `Δ`, where `n` is the number of actions. -/
theorem swapRegret_blumMansour_regretMatching_play_le {u : ℕ → ι → ℝ} {Δ : ℝ} (hu : HasRange u Δ)
    (T : ℕ) : swapRegret ((blumMansour fun _ ↦ regretMatching).play u) u T ≤
      Δ * Fintype.card ι * √T := by
  cases isEmpty_or_nonempty ι
  · simp [swapRegret_def]
  · refine swapRegret_le_of_regretMatching hu (fun t _ ↦ ?_)
      fun t _ ↦ blumMansour_play_vecMul _ u t
    rw [play_def]
    exact blumMansour_mem_simplex (fun _ ↦ regretMatching_mem_simplex) t _

/-- If all the algorithms `A b` play the fixed mixed strategy `q`, so does the master algorithm. -/
example {q : ι → ℝ} (hq : q ∈ simplex ι) (u : ℕ → ι → ℝ) (t : ℕ) :
    (blumMansour fun _ _ _ ↦ q).play u t = q := by
  have : Nonempty ι := nonempty_of_mem_simplex hq
  have hp := blumMansour_mem_simplex (A := fun _ _ _ ↦ q) (fun _ _ _ ↦ hq) t fun s ↦ u s
  rw [← blumMansour_play_vecMul]
  ext a
  simp [play_def _ _ t, vecMul, dotProduct, ← sum_mul, (mem_simplex_iff.1 hp).2]

end OnlineAlgorithm

end TauCeti
