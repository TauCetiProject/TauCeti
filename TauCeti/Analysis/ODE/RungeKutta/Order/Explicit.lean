/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
public import TauCeti.Analysis.ODE.RungeKutta.Order.Necessity
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.ODE.RungeKutta.StabilityFunction

/-!
# The order barrier for explicit Runge–Kutta methods

An explicit Runge–Kutta method with `s` stages has order at most `s`. The tall trees give
`bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p` for a method of order `p`, and the matrix `A` of an explicit
tableau is strictly lower triangular, so `A ^ s = 0` and the condition fails for `k = s`.

The barrier is visible on the scalar equation `u' = u` alone. One step of an explicit method from
`1` is the polynomial `1 + ∑ m < s, (bᵀ A ^ m 𝟙) h ^ (m + 1)` in the step `h`, of degree at most
`s`, so it does not reproduce the term `h ^ (s + 1) / (s + 1)!` of the exponential, not even for
positive steps only.

No relation between the nodes `c` and the row sums of `A` is assumed. Implicit methods are not bound
by the number of stages: they satisfy `p ≤ 2 s`
(`TauCeti.ButcherTableau.le_two_mul_of_treeConditions`).

## Main results

* `TauCeti.ButcherTableau.TreeConditions.le_of_pow_mulVec_one_eq_zero`: if `A ^ m 𝟙 = 0`, then the
  tree conditions through `p` imply `p ≤ m`.
* `TauCeti.ButcherTableau.TreeConditions.le_of_isExplicit`: for an explicit tableau with `s` stages
  the tree conditions through `p` imply `p ≤ s`.
* `TauCeti.ButcherTableau.not_hasAutonomousOrder_of_isExplicit`,
  `TauCeti.ButcherTableau.not_hasLocalOrder_of_isExplicit` and
  `TauCeti.ButcherTableau.not_hasOrder_of_isExplicit`: an explicit method with `s` stages does not
  have order `p > s`, for each of the three notions of order.
* `TauCeti.ButcherTableau.not_isBigO_exp_sub_increment_of_isExplicit`: for `p > s` the local error
  on `u' = u` is not `O(h ^ (p + 1))` as `h → 0` through positive steps.

## References

* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia 2 (2007), 3147, section "Explicit
  Runge–Kutta methods", Table 2 and the remark after it, for orders up to four.
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, 2nd ed.,
  Springer, 1993, Section II.5, for the sharper barriers of explicit methods from order five on.
-/

public section

open Asymptotics Filter Finset Matrix
open scoped Topology

namespace TauCeti

namespace ButcherTableau

variable {s p : ℕ} {T : ButcherTableau s}

/-- If `A ^ m 𝟙 = 0`, then a tableau that satisfies the tree conditions through `p` has `p ≤ m`. -/
theorem TreeConditions.le_of_pow_mulVec_one_eq_zero {m : ℕ} (hp : T.TreeConditions p)
    (hA : (T.A ^ m *ᵥ fun _ ↦ 1) = 0) : p ≤ m := by
  by_contra! h
  have hm := hp.dotProduct_pow_mulVec_one h
  rw [hA, dotProduct_zero] at hm
  exact (by positivity : (0 : ℝ) < 1 / (m + 1).factorial).ne hm

/-- An explicit tableau with `s` stages that satisfies the tree conditions through `p` has
`p ≤ s`. -/
theorem TreeConditions.le_of_isExplicit (hp : T.TreeConditions p) (hT : T.IsExplicit) : p ≤ s :=
  hp.le_of_pow_mulVec_one_eq_zero (by rw [hT.pow_eq_zero, zero_mulVec])

/-- **The order barrier for explicit methods**, on autonomous systems: an explicit method with `s`
stages does not have autonomous order `p > s`. -/
theorem not_hasAutonomousOrder_of_isExplicit (hT : T.IsExplicit) (hp : s < p) :
    ¬T.HasAutonomousOrder p :=
  fun h ↦ hp.not_ge (h.treeConditions.le_of_isExplicit hT)

/-- **The order barrier for explicit methods**: an explicit method with `s` stages does not have
local order `p > s`. -/
theorem not_hasLocalOrder_of_isExplicit (hT : T.IsExplicit) (hp : s < p) : ¬T.HasLocalOrder p :=
  fun h ↦ not_hasAutonomousOrder_of_isExplicit hT hp h.hasAutonomousOrder

/-! ### The equation `u' = u` -/

/-- **The order barrier on the equation `u' = u`**: for an explicit method with `s < p` stages, the
error `exp h - (1 + h Φ(h))` of one step from `1` is not `O(h ^ (p + 1))`, even when only positive
steps `h` are considered. -/
theorem not_isBigO_exp_sub_increment_of_isExplicit (hT : T.IsExplicit) (hp : s < p) (t : ℝ) :
    ¬(fun h : ℝ ↦ Real.exp h - (1 + h * T.increment (fun _ u ↦ u) t 1 h)) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1) := by
  intro H
  -- Up to `O(h ^ (s + 2))` the error is a polynomial with the coefficient `1 / (s + 1)!` at
  -- `h ^ (s + 1)`.
  set b : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else 1 / m.factorial - T.b ⬝ᵥ (T.A ^ (m - 1) *ᵥ fun _ ↦ 1) with hb
  have hb0 : b 0 = 0 := by simp [hb]
  have hbs (m : ℕ) : b (m + 1) = 1 / (m + 1).factorial - T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) := by
    simp [hb]
  have hinc (h : ℝ) : T.increment (fun _ u ↦ u) t (1 : ℝ) h =
      ∑ m ∈ range s, h ^ m * (T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1)) := by
    simpa using increment_linearMap_of_isExplicit hT 1 t h (1 : ℝ)
  have hpoly (h : ℝ) : ∑ m ∈ range (s + 2), h ^ m * b m =
      (Real.exp h - (1 + h * T.increment (fun _ u ↦ u) t 1 h)) -
        (Real.exp h - ∑ m ∈ range (s + 2), h ^ m / m.factorial) := by
    rw [hinc, sum_range_succ', sum_range_succ' _ (s + 1)]
    simp only [hb0, hbs, mul_sub, sum_sub_distrib]
    rw [sum_range_succ (fun m ↦ h ^ (m + 1) * (T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1))),
      hT.pow_eq_zero, zero_mulVec, dotProduct_zero]
    simp [mul_sum, pow_succ', mul_assoc, div_eq_mul_inv]
    ring
  have hle : (fun h : ℝ ↦ h ^ (p + 1)) =O[𝓝[>] 0] fun h ↦ h ^ (s + 2) := by
    refine isBigO_norm_norm.1 (IsBigO.mono ?_ nhdsWithin_le_nhds)
    simpa only [norm_pow] using isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℝ) (by omega)
  have hO := ((H.trans hle).sub ((Real.exp_sub_sum_range_isBigO_pow (s + 2)).mono
    nhdsWithin_le_nhds)).congr_left fun h ↦ (hpoly h).symm
  have h0 := eq_zero_of_isBigO_sum_pow_smul (nhdsGT_le_nhdsNE 0) hO _ (Nat.lt_succ_self (s + 1))
  rw [hbs, hT.pow_eq_zero, zero_mulVec, dotProduct_zero, sub_zero] at h0
  exact (by positivity : (0 : ℝ) < 1 / (s + 1).factorial).ne' h0

/-- **The order barrier for explicit methods**, with the uniform bound of the defect on intervals:
an explicit method with `s` stages does not have order `p > s`. The equation `u' = u` with the
solution `exp` is a counterexample. -/
theorem not_hasOrder_of_isExplicit (hT : T.IsExplicit) (hp : s < p) : ¬T.HasOrder p := by
  intro H
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨C, hC⟩ := hasOrder_iff.1 H 1 (fun _ u ↦ u) (fun t ↦ Real.exp t • v) 0 1 contDiff_snd
    fun t _ ↦ ((Real.hasDerivAt_exp t).smul_const v).hasDerivWithinAt
  refine not_isBigO_exp_sub_increment_of_isExplicit hT hp 0 (IsBigO.of_bound C ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with h hh
  have hinc : T.increment (fun _ u ↦ u) 0 v h = T.increment (fun _ u ↦ u) 0 (1 : ℝ) h • v := by
    have h1 := increment_linearMap_of_isExplicit hT 1 0 h v
    have h2 := increment_linearMap_of_isExplicit hT 1 0 h (1 : ℝ)
    simp only [one_pow, one_apply_eq_self, smul_eq_mul, mul_one] at h1 h2
    rw [h1, h2, sum_smul]
  have hd : oneStepDefect (T.increment fun _ u ↦ u) (fun t ↦ Real.exp t • v) 0 h =
      (Real.exp h - (1 + h * T.increment (fun _ u ↦ u) 0 (1 : ℝ) h)) • v := by
    rw [oneStepDefect_def, zero_add, Real.exp_zero, one_smul, hinc]
    module
  have hb := hC 0 h le_rfl hh.1.le (by simpa using hh.2)
  rwa [hd, norm_smul, hv, mul_one, ← Real.norm_of_nonneg (pow_nonneg hh.1.le (p + 1))] at hb

end ButcherTableau

end TauCeti
