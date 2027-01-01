/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Lipschitz
public import TauCeti.Analysis.ODE.RungeKutta.Order.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Order.Conditions
import TauCeti.Analysis.ODE.OneStep.UniformDefect
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.ODE.RungeKutta.Order.Bound
import TauCeti.Analysis.ODE.RungeKutta.Order.Necessity
import TauCeti.Analysis.ODE.RungeKutta.Order.Sufficiency
import TauCeti.Analysis.ODE.RungeKutta.Smoothness

/-!
# The order of explicit Runge–Kutta methods and the order conditions through `p ≤ 4`

An explicit Runge–Kutta method has order `p` when, along every solution `y` of a smooth equation
`y' = f(t, y)` on `[a, b]`, its defect satisfies

  `‖y (t + h) - y t - h • T.increment f t (y t) h‖ ≤ C h ^ (p + 1)`

with one constant `C` for all steps `h ≥ 0` from `t` to `t + h` inside `[a, b]`. This is the
hypothesis of the convergence theorem, which turns it into a global error `O(hmax ^ p)`.

This file proves that the order conditions through `p ≤ 4` imply such a bound under the row-sum
condition `c = A 𝟙`, for solutions in an arbitrary real normed space and a field that is only
`C^p`. The estimate at one time as `h → 0` is
`TauCeti.ButcherTableau.OrderConditions.isBigO`; it is uniform on `[a, b]`, because the increment
function of an explicit method is as smooth as the field
(`TauCeti.exists_norm_oneStepDefect_le_of_isBigO`).

Conversely, the uniform bound for the steps `h ≥ 0` gives the local error bound as `h → 0` from
both sides, since a step of size `h < 0` for `y' = f(t, y)` is a step of size `-h > 0` for the
reversed equation `w' = -f(-t, w)`, solved by `t ↦ y (-t)`
(`TauCeti.ButcherTableau.increment_neg_comp_neg`). So for explicit tableaux the uniform and the
local order coincide, and the necessity of the tree conditions for the local order makes the order
conditions through `p ≤ 4` necessary as well. It also bounds the order of an explicit method by its
number of stages, since an explicit tableau with `s` stages fails the tree condition of the tall
tree with `s + 1` vertices.

## Main declarations

* `TauCeti.ButcherTableau.HasOrder`: the uniform bound `C h ^ (p + 1)` of the defect along the
  solutions of smooth equations.

## Main results

* `TauCeti.ButcherTableau.HasOrder.mono`: the order is antitone in `p`.
* `TauCeti.ButcherTableau.HasLocalOrder.hasOrder`: for an explicit tableau the local order, which
  is a statement about one time and `h → 0`, implies the uniform one, for every `p`.
* `TauCeti.ButcherTableau.exists_norm_oneStepDefect_le_of_orderConditions`: for an explicit
  tableau with `c = A 𝟙` and a field of class `C^p`, the order conditions through `p ≤ 4` bound
  the defect by `C h ^ (p + 1)`.
* `TauCeti.ButcherTableau.OrderConditions.hasOrder`: under `c = A 𝟙`, an explicit tableau that
  satisfies the order conditions through `p ≤ 4` has order `p`.
* `TauCeti.ButcherTableau.exists_norm_sub_oneStepSeq_le_of_orderConditions`: for an explicit
  tableau with `c = A 𝟙` that satisfies the order conditions through `p ≤ 4`, and a field of
  class `C^p` that is Lipschitz in the state, one constant `C` bounds the defect by
  `C h ^ (p + 1)` and the global error of the method by a Grönwall bound that is `O(hmax ^ p)`
  when `y₀ = y a`.
* `TauCeti.ButcherTableau.hasOrder_iff_hasLocalOrder`: for an explicit tableau the uniform and the
  local order coincide.
* `TauCeti.ButcherTableau.HasOrder.treeConditions`: an explicit tableau of order `p` satisfies the
  tree conditions through `p`.
* `TauCeti.ButcherTableau.not_hasOrder_of_isExplicit`: an explicit tableau with `s` stages does not
  have order `p > s`.
* `TauCeti.ButcherTableau.hasOrder_iff_orderConditions`: an explicit tableau with `c = A 𝟙` has
  order `p ≤ 4` exactly when it satisfies the order conditions through `p`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Definition II.1.2, p. 134, and Theorems II.3.1 and II.3.4.
* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007, section Order
  conditions, for the necessity of the order conditions, and section Explicit Runge–Kutta
  methods, for the bound on the order of explicit methods.
-/

public section

open Asymptotics Filter Function Set
open scoped ContDiff NNReal Topology

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- A tableau has **order** at least `p` when, for every smooth field `f` on `ℝ^d`, of any
dimension `d`, and every solution `y` of `y' = f(t, y)` on an interval `[a, b]`, the defect of `y`
under one step of size `h ≥ 0` from `t` is at most `C h ^ (p + 1)`, with a constant `C` that does
not depend on the step, as long as `t` and `t + h` are in `[a, b]`. The increment function uses
`TauCeti.ButcherTableau.stages`, so the definition is meant for explicit tableaux. -/
def HasOrder (p : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
    ContDiff ℝ ∞ (uncurry f) → IsIntegralCurveOn y f (Icc a b) →
    ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment f) y t h‖ ≤ C * h ^ (p + 1)

variable {T} {p : ℕ}

/-- Unfolds `TauCeti.ButcherTableau.HasOrder`. -/
theorem hasOrder_iff :
    T.HasOrder p ↔
      ∀ (d : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (y : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ),
        ContDiff ℝ ∞ (uncurry f) → IsIntegralCurveOn y f (Icc a b) →
        ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
          ‖oneStepDefect (T.increment f) y t h‖ ≤ C * h ^ (p + 1) :=
  Iff.rfl

/-- The order is antitone in `p`. -/
theorem HasOrder.mono {q : ℕ} (hT : T.HasOrder p) (hqp : q ≤ p) : T.HasOrder q := by
  intro d f y a b hf hy
  obtain ⟨C, hC⟩ := hT d f y a b hf hy
  refine ⟨|C| * (b - a) ^ (p - q), fun t h ht hh hb ↦ (hC t h ht hh hb).trans ?_⟩
  calc C * h ^ (p + 1) ≤ |C| * (h ^ (p - q) * h ^ (q + 1)) := by
        rw [← pow_add, show p - q + (q + 1) = p + 1 by omega]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * ((b - a) ^ (p - q) * h ^ (q + 1)) := by
        gcongr
        linarith
    _ = |C| * (b - a) ^ (p - q) * h ^ (q + 1) := (mul_assoc _ _ _).symm

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {y : ℝ → E}
  {a b : ℝ}

/-- For an explicit tableau and a `C^p` field, a bound `O(h ^ (p + 1))` of the local error along the
stage branch `stages`, at every interior time, is uniform. -/
private theorem exists_norm_oneStepDefect_le_of_isBigO_stages (hT : T.IsExplicit)
    (hf : ContDiff ℝ p (uncurry f)) (hy : IsIntegralCurveOn y f (Icc a b))
    (hloc : ∀ t, (∀ᶠ r in 𝓝 t, HasDerivAt y (f r (y r)) r) →
      ContinuousAt (T.stages f t (y t)) 0 →
      (∀ᶠ h in 𝓝 0, T.IsStage f t (y t) h (T.stages f t (y t) h)) →
      (fun h ↦ y (t + h) - (y t + h • ∑ i, T.b i • T.stages f t (y t) h i)) =O[𝓝 0]
        fun h ↦ h ^ (p + 1)) :
    ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment f) y t h‖ ≤ C * h ^ (p + 1) := by
  refine exists_norm_oneStepDefect_le_of_isBigO (T.contDiff_increment_of_isExplicit hT hf)
    (hy.contDiffOn_succ (n := p) (by exact_mod_cast hf.contDiffOn)) fun t ht ↦ ?_
  refine ((hloc t ?_ ?_ (.of_forall fun h ↦ hT.isStage_stages)).mono
    nhdsWithin_le_nhds).congr_left fun h ↦ ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (hy r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  · exact ((T.continuous_stages_of_isExplicit hT hf.continuous).comp
      (f := fun h ↦ (t, y t, h)) (by fun_prop)).continuousAt
  · rw [oneStepDefect_def, increment_def, sub_sub]

/-- **The defect under the order conditions.** Let the explicit tableau satisfy `c = A 𝟙` and the
order conditions through `p ≤ 4`, let `f` be of class `C^p` in `(t, y)`, with values in any real
normed space, and let `y` solve `y' = f(t, y)` on `[a, b]`. Then there is a constant `C` such that
the defect of `y` is at most `C h ^ (p + 1)` for all steps `h ≥ 0` from `t` to `t + h` inside
`[a, b]`. -/
theorem exists_norm_oneStepDefect_le_of_orderConditions (hT : T.IsExplicit)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) (hp : p ≤ 4) (hord : T.OrderConditions p)
    (hf : ContDiff ℝ p (uncurry f)) (hy : IsIntegralCurveOn y f (Icc a b)) :
    ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment f) y t h‖ ≤ C * h ^ (p + 1) :=
  exists_norm_oneStepDefect_le_of_isBigO_stages hT hf hy fun _ ↦
    hord.isBigO hp hc hf.contDiffAt

/-- **Convergence of order `p`.** Let the explicit tableau satisfy `c = A 𝟙` and the order
conditions through `p ≤ 4`, let `f` be of class `C^p` in `(t, y)` and `L`-Lipschitz in `y`, and let
`y` solve `y' = f(t, y)` on `[a, b]`. Then there is a constant `C` that bounds the defect of `y` by
`C h ^ (p + 1)` for all steps `h ≥ 0` inside `[a, b]`, and such that, on every mesh from `a`
inside `[a, b]` with steps in `[0, hmax]`, the numerical solution from `y₀` satisfies
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ K (C hmax ^ p) (t_n - a)`, with the Lipschitz constant
`K = T.explicitLipschitzConst L hmax` of the increment function. For `y₀ = y a` the
right-hand side is `O(hmax ^ p)`. -/
theorem exists_norm_sub_oneStepSeq_le_of_orderConditions (hT : T.IsExplicit)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) (hp : p ≤ 4) (hord : T.OrderConditions p)
    (hf : ContDiff ℝ p (uncurry f)) {L : ℝ≥0} (hL : ∀ t, LipschitzWith L (f t))
    (hy : IsIntegralCurveOn y f (Icc a b)) :
    ∃ C : ℝ, (∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
        ‖oneStepDefect (T.increment f) y t h‖ ≤ C * h ^ (p + 1)) ∧
      ∀ (y₀ : E) (hmax : ℝ) (N : ℕ) (h : ℕ → ℝ), (∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) →
        meshNode a h N ≤ b → ∀ n ≤ N,
          ‖y (meshNode a h n) - oneStepSeq (T.increment f) a h y₀ n‖ ≤
            gronwallBound ‖y a - y₀‖ (T.explicitLipschitzConst L hmax) (C * hmax ^ p)
              (meshNode a h n - a) := by
  obtain ⟨C, hC⟩ := exists_norm_oneStepDefect_le_of_orderConditions hT hc hp hord hf hy
  exact ⟨C, hC, fun y₀ hmax N h hh hb n hn ↦ norm_sub_oneStepSeq_increment_le_of_isExplicit hT hL
    y₀ hh hb (fun t r ht hr _ hb ↦ hC t r ht hr hb) hn⟩

end NormedSpace

/-- **The local order of an explicit method is uniform.** If one step from `(t₀, u t₀)` has local
error `O(h ^ (p + 1))` as `h → 0`, for every smooth equation, solution and initial time, then the
defect of a solution on `[a, b]` is at most `C h ^ (p + 1)` for all steps inside `[a, b]`. -/
theorem HasLocalOrder.hasOrder (hT : T.IsExplicit) (hloc : T.HasLocalOrder p) : T.HasOrder p :=
  fun d f y _ _ hf hy ↦
    exists_norm_oneStepDefect_le_of_isBigO_stages hT (hf.of_le (by exact_mod_cast le_top)) hy
      fun t ↦ hasLocalOrder_iff.1 hloc d f y _ t hf

/-- Under the row-sum condition `c = A 𝟙`, an explicit tableau that satisfies the order conditions
through `p ≤ 4` has order `p`. -/
theorem OrderConditions.hasOrder (hord : T.OrderConditions p) (hp : p ≤ 4) (hT : T.IsExplicit)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) : T.HasOrder p :=
  (hord.hasLocalOrder hp hc).hasOrder hT

/-! ### Necessity -/

/-- **The uniform order of an explicit method is local.** If the defect along the solutions of
smooth equations on intervals is at most `C h ^ (p + 1)` for the steps `h ≥ 0`, then the local
error is `O(h ^ (p + 1))` as `h → 0` from both sides. The steps `h < 0` from `t₀` are the steps
`-h > 0` from `-t₀` of the reversed equation `w' = -f(-r, w)`, solved by `r ↦ u (-r)`. -/
theorem HasOrder.hasLocalOrder (hT : T.IsExplicit) (hord : T.HasOrder p) : T.HasLocalOrder p := by
  refine hasLocalOrder_iff.2 fun d f u k t₀ hf hu _ hstage ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hu
  have hderiv {r : ℝ} (h₁ : t₀ - ε / 2 ≤ r) (h₂ : r ≤ t₀ + ε / 2) :
      HasDerivAt u (f r (u r)) r :=
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  -- The bound for the steps `h ≥ 0` from `t₀`.
  obtain ⟨C, hC⟩ := hasOrder_iff.1 hord d f u t₀ (t₀ + ε / 2) hf fun r hr ↦
    (hderiv (by linarith [hr.1]) hr.2).hasDerivWithinAt
  -- The bound for the steps `h ≥ 0` from `-t₀` of the reversed equation.
  obtain ⟨C', hC'⟩ := hasOrder_iff.1 hord d (fun r v ↦ -f (-r) v) (fun r ↦ u (-r)) (-t₀)
    (-t₀ + ε / 2) (by simp only [uncurry_def]; fun_prop) fun r hr ↦ by
      have := (hderiv (r := -r) (by linarith [hr.2]) (by linarith [hr.1])).scomp r
        (hasDerivAt_neg r)
      simpa [comp_def] using this.hasDerivWithinAt
  have hrev (h : ℝ) : oneStepDefect (T.increment fun r v ↦ -f (-r) v) (fun r ↦ u (-r)) (-t₀) h =
      oneStepDefect (T.increment f) u t₀ (-h) := by
    simp only [oneStepDefect_def, increment_neg_comp_neg, neg_neg, neg_add, smul_neg, neg_smul,
      ← sub_eq_add_neg]
  refine IsBigO.of_bound (max C C') ?_
  filter_upwards [hstage, Icc_mem_nhds (show -(ε / 2) < 0 by linarith) (half_pos hε)]
    with h hk hh
  -- The stage vector of an explicit tableau is unique, so the branch is `stages`.
  have hks : T.stages f t₀ (u t₀) h = k h :=
    stages_eq_of_isStage hk fun _ hk' ↦
      (existsUnique_isStage_of_isExplicit hT _ _ _ _).unique hk' hk
  rw [← hks, ← sub_sub, ← increment_def, ← oneStepDefect_def, norm_pow, Real.norm_eq_abs]
  rcases le_total 0 h with h0 | h0
  · rw [abs_of_nonneg h0]
    exact (hC t₀ h le_rfl h0 (by linarith [hh.2])).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h0' : 0 ≤ -h := neg_nonneg.2 h0
    rw [abs_of_nonpos h0, ← neg_neg h, ← hrev, neg_neg]
    exact (hC' (-t₀) (-h) le_rfl h0' (by linarith [hh.1])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Uniform and local order coincide for explicit tableaux.** -/
theorem hasOrder_iff_hasLocalOrder (hT : T.IsExplicit) : T.HasOrder p ↔ T.HasLocalOrder p :=
  ⟨HasOrder.hasLocalOrder hT, HasLocalOrder.hasOrder hT⟩

/-- **Necessity of the tree conditions.** An explicit tableau of order `p` satisfies the tree
conditions through `p`: `Φ(t) = 1 / γ(t)` for every rooted tree `t` with at most `p` vertices. -/
theorem HasOrder.treeConditions (hT : T.IsExplicit) (hord : T.HasOrder p) : T.TreeConditions p :=
  (hord.hasLocalOrder hT).hasAutonomousOrder.treeConditions

/-- **The order barrier for explicit methods.** An explicit tableau with `s` stages does not have
order `p > s`. -/
theorem not_hasOrder_of_isExplicit (hT : T.IsExplicit) (hp : s < p) : ¬T.HasOrder p :=
  fun hord ↦ hp.not_ge (le_of_treeConditions_of_isExplicit hT (hord.treeConditions hT))

/-- **The order conditions characterise the order.** An explicit tableau with `c = A 𝟙` has order
`p ≤ 4` exactly when it satisfies the order conditions through `p`. -/
theorem hasOrder_iff_orderConditions (hT : T.IsExplicit) (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hp : p ≤ 4) : T.HasOrder p ↔ T.OrderConditions p := by
  rw [hasOrder_iff_hasLocalOrder hT, hasLocalOrder_iff_orderConditions hc hp]

end ButcherTableau

end TauCeti
