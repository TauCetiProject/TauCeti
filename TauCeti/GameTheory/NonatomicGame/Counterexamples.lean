/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.NonatomicGame.Pigou
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Wardrop equilibria for latencies that jump or decrease

The theorems on Wardrop equilibria in `TauCeti.GameTheory.NonatomicGame` assume that latencies are
continuous, nondecreasing, strictly increasing, or affine with nonnegative coefficients. The
networks `TauCeti.NonatomicGame.pigou ℓ` show that these assumptions are needed. One unit of demand
chooses between a link of latency `1` and a link of latency `ℓ x` at load `x`. The flow `(u, v)`
sends `u` along the first link and `v` along the second.

* **Continuity.** `TauCeti.NonatomicGame.jumpLatency` is `x` at loads `x < 1` and `2` from load `1`
  on. It is nondecreasing, and it is continuous at every load below the demand. The network has no
  Wardrop equilibrium (`TauCeti.NonatomicGame.not_isWardrop_pigou_jumpLatency`), so
  `TauCeti.NonatomicGame.exists_isWardrop` needs continuity up to the aggregate demand
  (`TauCeti.NonatomicGame.not_forall_exists_isWardrop_of_continuousOn_Ico`). The flow `(0, 1)`
  minimizes Beckmann's potential without being an equilibrium
  (`TauCeti.NonatomicGame.isMinOn_beckmann_pigou_jumpLatency`).
* **Monotonicity.** `TauCeti.NonatomicGame.decreasingLatency` is `2 - 2 * x`. The equilibria are
  `(1, 0)`, `(1/2, 1/2)` and `(0, 1)`
  (`TauCeti.NonatomicGame.isWardrop_pigou_decreasingLatency_iff`). The second one maximizes
  Beckmann's potential over the feasible flows and does not minimize it
  (`TauCeti.NonatomicGame.isMaxOn_beckmann_pigou_decreasingLatency`,
  `TauCeti.NonatomicGame.not_isMinOn_beckmann_pigou_decreasingLatency`). The equilibria disagree on
  the latency of the second link and on the total latency
  (`TauCeti.NonatomicGame.image_latency_load_setOf_isWardrop_pigou_decreasingLatency`,
  `TauCeti.NonatomicGame.image_totalLatency_setOf_isWardrop_pigou_decreasingLatency`).
* **Strict monotonicity.** If both links have latency `1`, every feasible flow is an equilibrium
  (`TauCeti.NonatomicGame.isWardrop_pigou_one_iff`), so equilibria do not determine the loads.
* **Signs of affine coefficients.** For the latency `2 - 2 * x`, of negative slope, and for the
  latency `4 * x - 3`, of negative intercept, no factor at all bounds the total latency of an
  equilibrium by that of every feasible flow
  (`TauCeti.NonatomicGame.not_exists_totalLatency_le_mul_pigou_decreasingLatency`,
  `TauCeti.NonatomicGame.not_exists_totalLatency_le_mul_pigou_four_mul_sub_three`). So neither
  sign condition can be dropped from `TauCeti.NonatomicGame.totalLatency_le_of_affine`, even with a
  factor larger than `4/3`.

## References

* T. Roughgarden, *Selfish Routing* (2002), Appendix B.1. Proposition B.1.1 uses the network with
  `jumpLatency`. Proposition B.1.4 gives a network of three links with continuous nonmonotone
  latencies that has equilibria of total latencies `1` and `0`. Equilibria there are defined by
  small shifts of flow, here by the least-latency condition.
-/

public section

open Set

namespace TauCeti.NonatomicGame

/-! ### A latency with a jump -/

/-- The latency equal to the load `x` for `x < 1`, with a jump to the constant `2` at load `1`. -/
noncomputable def jumpLatency (x : ℝ) : ℝ := if x < 1 then x else 2

/-- The value of `jumpLatency` at load `x`. -/
@[simp]
theorem jumpLatency_apply (x : ℝ) : jumpLatency x = if x < 1 then x else 2 := (rfl)

/-- The latency `jumpLatency` is nondecreasing. -/
theorem monotone_jumpLatency : Monotone jumpLatency := by
  intro x y hxy
  grind [jumpLatency_apply]

/-- The latency `jumpLatency` is continuous at the loads below `1`. -/
theorem continuousOn_jumpLatency : ContinuousOn jumpLatency (Iio 1) :=
  continuousOn_id.congr fun x hx ↦ by simp [mem_Iio.1 hx]

/-- Pigou's network with the latency `jumpLatency` has no Wardrop equilibrium. -/
theorem not_isWardrop_pigou_jumpLatency (f : Unit → Fin 2 → ℝ) :
    ¬ (pigou jumpLatency).IsWardrop f := by
  simp only [isWardrop_pigou_iff, isFeasible_pigou_iff, jumpLatency_apply]
  grind

/-- **Continuity at the aggregate demand is needed for the existence of Wardrop equilibria.**
A game with feasible flows whose latencies are nondecreasing, and continuous from load zero up to
but excluding the aggregate demand, need not have a Wardrop equilibrium. -/
theorem not_forall_exists_isWardrop_of_continuousOn_Ico :
    ¬ ∀ G : NonatomicGame Unit (Fin 2) (fun _ ↦ Fin 2), (∀ e, Monotone (G.latency e)) →
      (∀ e, ContinuousOn (G.latency e) (Ico 0 (∑ k, G.demand k))) →
      (∃ g, G.IsFeasible g) → ∃ f, G.IsWardrop f := by
  intro h
  have h0 : (pigou jumpLatency).latency 0 = fun _ ↦ 1 := by ext; simp
  have h1 : (pigou jumpLatency).latency 1 = jumpLatency := by ext; simp
  have hcont : ContinuousOn jumpLatency (Ico 0 (∑ k, (pigou jumpLatency).demand k)) :=
    continuousOn_jumpLatency.mono (by simpa using Ico_subset_Iio_self)
  obtain ⟨f, hf⟩ := h (pigou jumpLatency)
    (Fin.forall_fin_two.2
      ⟨by rw [h0]; exact monotone_const, by rw [h1]; exact monotone_jumpLatency⟩)
    (Fin.forall_fin_two.2 ⟨by rw [h0]; exact continuousOn_const, by rwa [h1]⟩)
    ⟨_, isFeasible_pigou_half _⟩
  exact not_isWardrop_pigou_jumpLatency f hf

/-- With the latency `jumpLatency`, Beckmann's potential of a flow `(u, v)` with `v ≤ 1` is
`u + v ^ 2 / 2`: the value of the latency at load `1` does not change the integral. -/
theorem beckmann_pigou_jumpLatency {f : Unit → Fin 2 → ℝ} (hf : f () 1 ≤ 1) :
    (pigou jumpLatency).beckmann f = f () 0 + f () 1 ^ 2 / 2 := by
  have h : EqOn jumpLatency (fun x ↦ x) (uIoo 0 (f () 1)) := fun x hx ↦ by
    simp [hx.2.trans_le (max_le zero_le_one hf)]
  rw [beckmann_pigou, intervalIntegral.integral_congr_uIoo h, integral_id]
  ring

/-- With the latency `jumpLatency`, the flow `(0, 1)` minimizes Beckmann's potential over the
feasible flows. By `not_isWardrop_pigou_jumpLatency` it is not a Wardrop equilibrium, so
`isWardrop_of_isMinOn` fails for nondecreasing latencies that are not continuous. -/
theorem isMinOn_beckmann_pigou_jumpLatency :
    IsMinOn (pigou jumpLatency).beckmann {f | (pigou jumpLatency).IsFeasible f}
      (fun _ ↦ ![0, 1]) := by
  refine isMinOn_iff.2 fun g hg ↦ ?_
  obtain ⟨h0, -, hsum⟩ := (isFeasible_pigou_iff _ _).1 hg
  rw [beckmann_pigou_jumpLatency (by simp), beckmann_pigou_jumpLatency (by linarith)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [sq_nonneg (1 - g () 1)]

/-! ### A decreasing latency -/

/-- The decreasing affine latency `2 - 2 * x` at load `x`. -/
def decreasingLatency (x : ℝ) : ℝ := 2 - 2 * x

/-- The value of `decreasingLatency` at load `x`. -/
@[simp]
theorem decreasingLatency_apply (x : ℝ) : decreasingLatency x = 2 - 2 * x := (rfl)

/-- With the latency `decreasingLatency`, the Wardrop equilibria are the flows `(1, 0)`,
`(1/2, 1/2)` and `(0, 1)`. -/
theorem isWardrop_pigou_decreasingLatency_iff (f : Unit → Fin 2 → ℝ) :
    (pigou decreasingLatency).IsWardrop f ↔
      f = (fun _ ↦ ![1, 0]) ∨ f = (fun _ _ ↦ 1 / 2) ∨ f = fun _ ↦ ![0, 1] := by
  simp only [isWardrop_pigou_iff, isFeasible_pigou_iff, decreasingLatency_apply, funext_iff,
    Unique.forall_iff, Fin.forall_fin_two, PUnit.default_eq_unit, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  grind

/-- With the latency `decreasingLatency`, Beckmann's potential of a flow `(u, v)` is
`u + 2 * v - v ^ 2`. -/
theorem beckmann_pigou_decreasingLatency (f : Unit → Fin 2 → ℝ) :
    (pigou decreasingLatency).beckmann f = f () 0 + 2 * f () 1 - f () 1 ^ 2 := by
  simp only [beckmann_pigou, decreasingLatency_apply]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- With the latency `decreasingLatency`, the equilibrium `(1/2, 1/2)` maximizes Beckmann's
potential over the feasible flows. -/
theorem isMaxOn_beckmann_pigou_decreasingLatency :
    IsMaxOn (pigou decreasingLatency).beckmann {f | (pigou decreasingLatency).IsFeasible f}
      (fun _ _ ↦ 1 / 2) := by
  refine isMaxOn_iff.2 fun g hg ↦ ?_
  obtain ⟨-, -, hsum⟩ := (isFeasible_pigou_iff _ _).1 hg
  simp only [beckmann_pigou_decreasingLatency]
  linarith [sq_nonneg (g () 1 - 1 / 2)]

/-- With the latency `decreasingLatency`, the equilibrium `(1/2, 1/2)` does not minimize Beckmann's
potential over the feasible flows, so `isMinOn_of_isWardrop` needs nondecreasing latencies. -/
theorem not_isMinOn_beckmann_pigou_decreasingLatency :
    ¬ IsMinOn (pigou decreasingLatency).beckmann {f | (pigou decreasingLatency).IsFeasible f}
      (fun _ _ ↦ 1 / 2) := by
  intro h
  have := isMinOn_iff.1 h (fun _ ↦ ![0, 1]) (by simp)
  rw [beckmann_pigou_decreasingLatency, beckmann_pigou_decreasingLatency] at this
  norm_num at this

private theorem setOf_isWardrop_pigou_decreasingLatency :
    {f | (pigou decreasingLatency).IsWardrop f} =
      {fun _ ↦ ![1, 0], fun _ _ ↦ 1 / 2, fun _ ↦ ![0, 1]} :=
  Set.ext isWardrop_pigou_decreasingLatency_iff

/-- With the latency `decreasingLatency`, the second link has the latencies `2`, `1` and `0` at the
Wardrop equilibria, so `latency_load_eq_of_isWardrop` needs nondecreasing latencies. -/
theorem image_latency_load_setOf_isWardrop_pigou_decreasingLatency :
    (fun f ↦ (pigou decreasingLatency).latency 1 ((pigou decreasingLatency).load f 1)) ''
      {f | (pigou decreasingLatency).IsWardrop f} = {2, 1, 0} := by
  rw [setOf_isWardrop_pigou_decreasingLatency, image_insert_eq, image_pair]
  norm_num

/-- With the latency `decreasingLatency`, the total latencies of the Wardrop equilibria are `1` and
`0`, so `totalLatency_eq_of_isWardrop` needs nondecreasing latencies. -/
theorem image_totalLatency_setOf_isWardrop_pigou_decreasingLatency :
    (pigou decreasingLatency).totalLatency '' {f | (pigou decreasingLatency).IsWardrop f} =
      {1, 0} := by
  rw [setOf_isWardrop_pigou_decreasingLatency, image_insert_eq, image_pair]
  norm_num

/-! ### Constant latencies -/

/-- If both links of Pigou's network have latency `1`, every feasible flow is a Wardrop
equilibrium. So `load_eq_of_isWardrop` needs strictly increasing latencies. -/
theorem isWardrop_pigou_one_iff (f : Unit → Fin 2 → ℝ) :
    (pigou fun _ ↦ 1).IsWardrop f ↔ (pigou fun _ ↦ 1).IsFeasible f := by
  simp

/-! ### Signs of affine coefficients -/

/-- **Nonnegative slopes are needed in the Roughgarden–Tardos bound.** With the affine latency
`2 - 2 * x` on the second link, no factor bounds the total latency of a Wardrop equilibrium by that
of every feasible flow. -/
theorem not_exists_totalLatency_le_mul_pigou_decreasingLatency :
    ¬ ∃ c : ℝ, ∀ f g : Unit → Fin 2 → ℝ, (pigou decreasingLatency).IsWardrop f →
      (pigou decreasingLatency).IsFeasible g →
        (pigou decreasingLatency).totalLatency f ≤
          c * (pigou decreasingLatency).totalLatency g := by
  rintro ⟨c, hc⟩
  have := hc (fun _ ↦ ![1, 0]) (fun _ ↦ ![0, 1]) (by simp) (by simp)
  norm_num at this

/-- **Nonnegative intercepts are needed in the Roughgarden–Tardos bound.** With the affine latency
`4 * x - 3` on the second link, no factor bounds the total latency of a Wardrop equilibrium by that
of every feasible flow. -/
theorem not_exists_totalLatency_le_mul_pigou_four_mul_sub_three :
    ¬ ∃ c : ℝ, ∀ f g : Unit → Fin 2 → ℝ, (pigou fun x ↦ 4 * x - 3).IsWardrop f →
      (pigou fun x ↦ 4 * x - 3).IsFeasible g →
        (pigou fun x ↦ 4 * x - 3).totalLatency f ≤
          c * (pigou fun x ↦ 4 * x - 3).totalLatency g := by
  rintro ⟨c, hc⟩
  have := hc _ _ ((isWardrop_pigou_zero_one_iff _).2 (by norm_num)) (isFeasible_pigou_half _)
  norm_num at this

end TauCeti.NonatomicGame
