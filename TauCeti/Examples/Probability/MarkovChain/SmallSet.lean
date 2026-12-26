/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.MarkovChain.SmallSet
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The rounding and the hypotheses in Doeblin's bound

The chain on `{0, 1, 2, 3}` that steps from `x` to `x - 1` and stays at `0` is at `0` after three
steps from every state. So the whole state space is `(3, δ₀)`-small, the invariant law is `δ₀`, and
Doeblin's bound at time `m` is `2 * 0 ^ ⌊m / 3⌋`.

From the state `3` the chain is not at `0` at the times `1` and `2`, so its distance to `δ₀` is `2`,
which is the value of the bound. Without the rounding the bound would be `2 * 0 ^ (m / 3) = 0`,
which is false.

The hypotheses of `ProbabilityTheory.Kernel.IsSmallSet.isUniformlyErgodicOn` are needed.

* **Full measure.** For the chain that never moves on two states, `{0}` is closed and
  `(1, δ₀)`-small, and `δ₁` is invariant. The distance of the chain from `0` to `δ₁` is always `2`.
* **A nonzero minorant.** For the same chain the whole space is closed and `(1, 0)`-small, with the
  same distance from `0` to `δ₁`.
* **Closedness.** The chain on `{0, 1, 2}` that stays at `0` and at `2`, and goes from `1` to one of
  them with probability `1/2` each, has the invariant law `δ₀`, and `{0, 1}` has full measure and is
  `(1, δ₀ / 2)`-small. From `1` the distance to `δ₀` is `1` at every time `m ≥ 1`.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples.SmallSet

/-- The chain on `{0, 1, 2, 3}` that counts down to `0` and stays there. -/
noncomputable def countdown : Kernel (Fin 4) (Fin 4) :=
  Kernel.deterministic (fun x => ⟨x - 1, by omega⟩) (measurable_of_finite _)

instance : IsMarkovKernel countdown := Kernel.isMarkovKernel_deterministic _

/-- After `m` steps from `x` the chain is at `x - m`. -/
theorem countdown_pow_apply (m : ℕ) (x : Fin 4) :
    (countdown ^ m) x = dirac ⟨x - m, by omega⟩ := by
  rw [countdown, Kernel.deterministic_pow, Kernel.deterministic_apply]
  congr 1
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, Fin.mk.injEq]
    dsimp only
    omega

/-- The law `δ₀` is invariant. -/
theorem invariant_countdown : countdown.Invariant (dirac 0) := by
  rw [Kernel.Invariant, dirac_bind (Kernel.measurable _), ← pow_one countdown, countdown_pow_apply]
  rfl

/-- The whole state space is `(3, δ₀)`-small. -/
theorem isSmallSet_countdown : countdown.IsSmallSet 3 (dirac 0) Set.univ := by
  refine Kernel.isSmallSet_iff.2 fun x _ => (countdown_pow_apply 3 x).ge.trans' (le_of_eq ?_)
  congr
  exact Fin.ext (by simp; omega)

/-- Doeblin's bound for the chain. -/
theorem tvDist_countdown_le (x : Fin 4) (m : ℕ) :
    tvDist ((countdown ^ m) x) (dirac 0) ≤ 2 * 0 ^ (m / 3) := by
  simpa using isSmallSet_countdown.tvDist_pow_le invariant_countdown .univ (by simp)
    ((Kernel.isClosedSet_def _ _).2 (by simp))
    (Set.mem_univ x) m

/-- From `3` the distance to `δ₀` is `2` at the times `m < 3`: the bound is attained. -/
theorem tvDist_countdown_three {m : ℕ} (hm : m < 3) :
    tvDist ((countdown ^ m) 3) (dirac 0) = 2 * 0 ^ (m / 3) := by
  have h0 : (⟨((3 : Fin 4) : ℕ) - m, by omega⟩ : Fin 4) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rw [countdown_pow_apply, tvDist_dirac_left, Nat.div_eq_of_lt hm, measureReal_def,
    dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem h0.symm]
  simp

/-- **Non-example: full measure is needed.** For the chain that never moves, `{0}` is closed and
`(1, δ₀)`-small and `δ₁` is invariant, but the chain from `0` stays at distance `2` from `δ₁`. -/
theorem isSmallSet_id_singleton_and_tvDist_eq_two :
    Kernel.id.IsSmallSet 1 (dirac (0 : Fin 2)) {0} ∧ Kernel.id.Invariant (dirac (1 : Fin 2)) ∧
      Kernel.id.IsClosedSet ({0} : Set (Fin 2)) ∧
      ∀ m : ℕ, tvDist ((Kernel.id ^ m) (0 : Fin 2)) (dirac 1) = 2 := by
  refine ⟨Kernel.isSmallSet_iff.2 ?_, Measure.id_comp, (Kernel.isClosedSet_def _ _).2 ?_,
    fun m => ?_⟩
  · rintro x rfl
    simp [Kernel.id_apply]
  · rintro x rfl
    simp [Kernel.id_apply]
  · rw [← Kernel.one_def, one_pow, Kernel.one_def, Kernel.id_apply, tvDist_dirac_left]
    simp

/-- **Non-example: a nonzero minorant is needed.** Every set is small for the measure `0`, and for
the chain that never moves the whole space is not uniformly ergodic with limit `δ₁`. -/
theorem isSmallSet_id_zero_and_not_isUniformlyErgodicOn :
    Kernel.id.IsSmallSet 1 (0 : Measure (Fin 2)) Set.univ ∧
      Kernel.id.IsClosedSet (Set.univ : Set (Fin 2)) ∧
      ¬ Kernel.id.IsUniformlyErgodicOn (dirac (1 : Fin 2)) Set.univ := by
  refine ⟨Kernel.isSmallSet_iff.2 fun _ _ => Measure.zero_le _, (Kernel.isClosedSet_def _ _).2
    (by simp), fun h => ?_⟩
  have h := h.tendsto_tvDist (Set.mem_univ 0)
  simp only [isSmallSet_id_singleton_and_tvDist_eq_two.2.2.2] at h
  exact two_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- The chain on `{0, 1, 2}` that stays at `0` and at `2`, and goes from `1` to `0` or to `2` with
probability `1/2` each. -/
noncomputable def fork : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable ![dirac 0, (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2, dirac 2]

/-- The rows of the chain `fork`. -/
theorem fork_apply (x : Fin 3) : fork x =
    ![dirac 0, (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2, dirac 2] x := (rfl)

instance : IsMarkovKernel fork where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    fin_cases x <;> simp [fork_apply, ENNReal.inv_two_add_inv_two]

private theorem fork_pow_succ (m : ℕ) : fork ^ (m + 1) = fork := by
  refine IsIdempotentElem.pow_succ_eq m (Kernel.ext fun x => ?_)
  rw [Kernel.mul_def, Kernel.comp_apply]
  fin_cases x <;>
    simp [fork_apply, dirac_bind (Kernel.measurable _), Measure.comp_add,
      Measure.comp_smul]

/-- **Non-example: closedness is needed.** The set `{0, 1}` has full measure for the invariant law
`δ₀` and is `(1, δ₀ / 2)`-small, but the chain from `1` keeps the distance `1` from `δ₀`. -/
theorem isSmallSet_fork_and_tvDist_eq_one :
    fork.IsSmallSet 1 ((2 : ℝ≥0∞)⁻¹ • dirac 0) {0, 1} ∧ fork.Invariant (dirac 0) ∧
      dirac 0 ({0, 1} : Set (Fin 3))ᶜ = 0 ∧
      ∀ m : ℕ, tvDist ((fork ^ (m + 1)) 1) (dirac 0) = 1 := by
  refine ⟨Kernel.isSmallSet_iff.2 ?_, ?_, by simp, fun m => ?_⟩
  · rintro x (rfl | rfl)
    · rw [pow_one, fork_apply]
      exact Measure.le_iff.2 fun s _ => mul_le_of_le_one_left' (by simp)
    · simpa [fork_apply] using Measure.le_add_right le_rfl
  · rw [Kernel.Invariant, dirac_bind (Kernel.measurable _), fork_apply]
    rfl
  · rw [fork_pow_succ, tvDist_comm, tvDist_dirac_left, fork_apply]
    norm_num [measureReal_def]

end TauCeti.Examples.SmallSet
