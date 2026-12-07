/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.ODE.OneStep.Basic
import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv

/-!
# Stiff error bounds for the implicit Euler method

The implicit Euler method for `y' = f (t, y)` advances from `Y n` at the node `t_n` to the
solution `Y (n + 1)` of `Y (n + 1) = Y n + h n • f (t_(n+1)) (Y (n + 1))`. This file bounds its
global error on a real inner product space when the field `f` satisfies a *one-sided Lipschitz
condition* `⟪f r u - f r v, u - v⟫ ≤ μ ‖u - v‖²`. The bound involves `μ`, which may be negative,
and the Lipschitz constant of the exact velocity, but no Lipschitz constant of `f` in the state.
For stiff problems every such Lipschitz constant is huge, while `μ` stays moderate, so this is the
error bound that applies to them (B-convergence). The iterates `Y n` are a hypothesis: neither
their existence nor their uniqueness is asserted.

* `TauCeti.one_sub_mul_mul_norm_sub_le_of_eq_add_smul`: two solutions `u'`, `v'` of
  implicit Euler equations `u' = u + h • g u'`, `v' = v + h • g v'` with `h ≥ 0` and a one-sided
  Lipschitz `g` satisfy `(1 - h μ) ‖u' - v'‖ ≤ ‖u - v‖`. For a dissipative `g` (`μ = 0`) the
  implicit Euler step is nonexpansive.
* `TauCeti.implicitEuler_error_succ_le`: one step of the error recursion. The exact solution
  satisfies the implicit Euler equation up to a defect of norm at most `M h² / 2` when its
  velocity is `M`-Lipschitz, so `(1 - h μ) ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M h² / 2`.
* `TauCeti.implicitEuler_error_le_of_oneSidedLipschitz`: the global error bound
  `‖y (t_n) - Y n‖ ≤ (∏ k < n, (1 - h k μ)⁻¹) ‖y a - Y 0‖ +
    ∑ k < n, (M h_k² / 2) ∏ k ≤ j < n, (1 - h j μ)⁻¹`
  for steps with `0 ≤ h k` and `h k μ < 1`.
* `TauCeti.implicitEuler_error_le_of_dissipative`: for a dissipative field (which covers every
  one-sided Lipschitz constant `μ ≤ 0`) and steps at most `hmax`, the error is at most
  `‖y a - Y 0‖ + M hmax (t_n - a) / 2`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, Definitions 15 and 16 (dissipative and one-sided Lipschitz fields).
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Section IV.15 (B-convergence).
-/

public section

open Finset Set
open scoped InnerProductSpace NNReal

namespace TauCeti

section Step

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Stability of one implicit Euler step.** If `u' = u + h • g u'` and `v' = v + h • g v'` with
`h ≥ 0`, and `g` satisfies the one-sided Lipschitz bound `⟪g u' - g v', u' - v'⟫ ≤ μ ‖u' - v'‖²`
at the pair `(u', v')`, then `(1 - h μ) ‖u' - v'‖ ≤ ‖u - v‖`. No sign of `μ` or of `1 - h μ` is
assumed. -/
theorem one_sub_mul_mul_norm_sub_le_of_eq_add_smul {g : F → F} {h μ : ℝ} {u v u' v' : F}
    (hh : 0 ≤ h) (hg : ⟪g u' - g v', u' - v'⟫_ℝ ≤ μ * ‖u' - v'‖ ^ 2)
    (hu : u' = u + h • g u') (hv : v' = v + h • g v') :
    (1 - h * μ) * ‖u' - v'‖ ≤ ‖u - v‖ := by
  have hw : u' - v' = (u - v) + h • (g u' - g v') := by
    calc u' - v' = (u + h • g u') - (v + h • g v') := by rw [← hu, ← hv]
      _ = (u - v) + h • (g u' - g v') := by rw [smul_sub]; abel
  -- Pair the equation for `u' - v'` with `u' - v'` itself.
  have key : ‖u' - v'‖ ^ 2 ≤ ‖u - v‖ * ‖u' - v'‖ + h * (μ * ‖u' - v'‖ ^ 2) := by
    calc ‖u' - v'‖ ^ 2 = ⟪u' - v', u' - v'⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u - v, u' - v'⟫_ℝ + h * ⟪g u' - g v', u' - v'⟫_ℝ := by
        nth_rewrite 1 [hw]
        rw [inner_add_left, real_inner_smul_left]
      _ ≤ ‖u - v‖ * ‖u' - v'‖ + h * (μ * ‖u' - v'‖ ^ 2) :=
        add_le_add (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hg hh)
  rcases (norm_nonneg (u' - v')).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

end Step

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : ℝ → F → F} {y : ℝ → F} {a b μ : ℝ} {M : ℝ≥0}

/-- **One step of the error recursion of the implicit Euler method.** Let `y` solve
`y' = f (t, y)` on `[a, b]` with `M`-Lipschitz velocity `r ↦ f r (y r)`, let `t` and `t + h` lie
in `[a, b]` with `h ≥ 0`, and let `f (t + h)` satisfy the one-sided Lipschitz bound with constant
`μ` at the pair `(y (t + h), Y')`. If `Y' = Y + h • f (t + h) Y'`, then
`(1 - h μ) ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M h² / 2`. -/
theorem implicitEuler_error_succ_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b)) {t h : ℝ} (ht : t ∈ Icc a b)
    (hth : t + h ∈ Icc a b) (hh : 0 ≤ h) {Y Y' : F}
    (hf : ⟪f (t + h) (y (t + h)) - f (t + h) Y', y (t + h) - Y'⟫_ℝ ≤
      μ * ‖y (t + h) - Y'‖ ^ 2)
    (hY : Y' = Y + h • f (t + h) Y') :
    (1 - h * μ) * ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M / 2 * h ^ 2 := by
  -- The exact solution satisfies the implicit Euler equation up to the defect `δ`, the backward
  -- Taylor residual of `y` at `t + h`.
  set δ := y (t + h) - y t - h • f (t + h) (y (t + h)) with hδ_def
  have hδ : ‖δ‖ ≤ M / 2 * h ^ 2 :=
    calc ‖δ‖ = ‖y t - y (t + h) - (t - (t + h)) • f (t + h) (y (t + h))‖ := by
          rw [← norm_neg, hδ_def]
          congr 1
          module
      _ ≤ M * (t - (t + h)) ^ 2 / 2 :=
        norm_sub_sub_smul_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hM hth ht
      _ = M / 2 * h ^ 2 := by ring
  have hexact : y (t + h) = (y t + δ) + h • f (t + h) (y (t + h)) := by
    rw [hδ_def]
    abel
  have hstep := one_sub_mul_mul_norm_sub_le_of_eq_add_smul hh hf hexact hY
  have htri : ‖y t + δ - Y‖ ≤ ‖y t - Y‖ + ‖δ‖ := by
    rw [add_sub_right_comm]
    exact norm_add_le _ _
  linarith

/-- **Discrete Grönwall inequality for the first `N` steps.** If `u (k + 1) ≤ c k * u k + b k`
and `0 ≤ c k` for `k < N`, then for `n ≤ N`
`u n ≤ u 0 * ∏ k < n, c k + ∑ k < n, b k * ∏ k < j < n, c j`. This is
`discrete_gronwall_prod_general` applied to the recursion frozen after step `N`. -/
private theorem discrete_gronwall_prod_of_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {u b c : ℕ → R} {N n : ℕ} (hu : ∀ k < N, u (k + 1) ≤ c k * u k + b k)
    (hc : ∀ k < N, 0 ≤ c k) (hn : n ≤ N) :
    u n ≤ u 0 * ∏ k ∈ range n, c k + ∑ k ∈ range n, b k * ∏ j ∈ Ico (k + 1) n, c j := by
  -- After step `N`, the frozen sequence is constant: `c' k = 1` and `b' k = 0`.
  let c' : ℕ → R := fun k ↦ if k < N then c k else 1
  let b' : ℕ → R := fun k ↦ if k < N then b k else 0
  let u' : ℕ → R := fun k ↦ u (min k N)
  have hrec : ∀ k ≥ 0, u' (k + 1) ≤ c' k * u' k + b' k := by
    intro k _
    by_cases hk : k < N
    · simpa only [u', c', b', hk, ↓reduceIte, min_eq_left hk.le,
        min_eq_left (Nat.succ_le_of_lt hk)] using hu k hk
    · have hNk : N ≤ k := not_lt.1 hk
      simp only [u', c', b', hk, ↓reduceIte, min_eq_right hNk, min_eq_right (hNk.trans k.le_succ),
        one_mul, add_zero, le_refl]
  have hc' : ∀ k ≥ 0, 0 ≤ c' k := by
    intro k _
    simp only [c']
    split_ifs with hk
    exacts [hc k hk, zero_le_one]
  have hgron := discrete_gronwall_prod_general hrec hc' (Nat.zero_le n)
  simp only [u', min_eq_left hn, Nat.zero_min, ← Finset.range_eq_Ico] at hgron
  refine hgron.trans_eq ?_
  -- Below step `n ≤ N` the frozen coefficients are the true ones.
  have hcc : ∀ j < n, c' j = c j := fun j hj ↦ ite_eq_left (hj.trans_le hn)
  congr 1
  · rw [prod_congr rfl fun j hj ↦ hcc j (Finset.mem_range.1 hj)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkn := Finset.mem_range.1 hk
    rw [show b' k = b k from ite_eq_left (hkn.trans_le hn),
      prod_congr rfl fun j hj ↦ hcc j (Finset.mem_Ico.1 hj).2]

/-- **B-convergence of the implicit Euler method.** Let `y` solve `y' = f (t, y)` on `[a, b]`
with `M`-Lipschitz velocity `r ↦ f r (y r)`, and let `f r` satisfy the one-sided Lipschitz
condition `⟪f r u - f r v, u - v⟫ ≤ μ ‖u - v‖²` for `r ∈ [a, b]`. Let the first `N` steps satisfy
`0 ≤ h k` and `h k μ < 1`, with `t_N ≤ b` for the nodes `t_k = meshNode a h k`, and let `Y`
satisfy the implicit Euler equations `Y (k + 1) = Y k + h k • f (t_(k+1)) (Y (k + 1))` for
`k < N`. Then for `n ≤ N`
`‖y (t_n) - Y n‖ ≤ (∏ k < n, (1 - h k μ)⁻¹) ‖y a - Y 0‖ +
  ∑ k < n, (M h_k² / 2) ∏ k ≤ j < n, (1 - h j μ)⁻¹`.
No Lipschitz constant of `f` in the state enters the bound. -/
theorem implicitEuler_error_le_of_oneSidedLipschitz (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2)
    {h : ℕ → ℝ} {Y : ℕ → F} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k * μ < 1)
    (hb : meshNode a h N ≤ b)
    (hY : ∀ k < N, Y (k + 1) = Y k + h k • f (meshNode a h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - Y n‖ ≤
      (∏ k ∈ range n, (1 - h k * μ)⁻¹) * ‖y a - Y 0‖ +
        ∑ k ∈ range n, M / 2 * h k ^ 2 * ∏ j ∈ Ico k n, (1 - h j * μ)⁻¹ := by
  have hh₀ : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  -- The error recursion `e (k + 1) ≤ c k * e k + β k` for `k < N`.
  have hstep (k : ℕ) (hk : k < N) :
      ‖y (meshNode a h (k + 1)) - Y (k + 1)‖ ≤
        (1 - h k * μ)⁻¹ * ‖y (meshNode a h k) - Y k‖ + M / 2 * h k ^ 2 * (1 - h k * μ)⁻¹ := by
    have hpos : 0 < 1 - h k * μ := sub_pos.2 (hh k hk).2
    have htk := meshNode_mem_Icc hh₀ hb hk.le
    have htk' := meshNode_mem_Icc hh₀ hb (Nat.succ_le_of_lt hk)
    have hYk := hY k hk
    rw [meshNode_succ] at htk' hYk ⊢
    have herr := implicitEuler_error_succ_le hy hM htk htk' (hh₀ k hk) (hf _ htk' _ _) hYk
    rw [show ∀ x z : ℝ, (1 - h k * μ)⁻¹ * x + z * (1 - h k * μ)⁻¹ = (x + z) / (1 - h k * μ)
      from fun x z ↦ by ring, le_div_iff₀ hpos]
    linarith
  have hgron := discrete_gronwall_prod_of_le (u := fun k ↦ ‖y (meshNode a h k) - Y k‖)
    (c := fun k ↦ (1 - h k * μ)⁻¹) (b := fun k ↦ M / 2 * h k ^ 2 * (1 - h k * μ)⁻¹) hstep
    (fun k hk ↦ inv_nonneg.2 (sub_pos.2 (hh k hk).2).le) hn
  simp only [meshNode_zero] at hgron
  refine hgron.trans_eq ?_
  rw [mul_comm ‖y a - Y 0‖]
  congr 1
  -- Move the step's own factor `(1 - h k μ)⁻¹` into the product.
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_eq_prod_Ico_succ_bot (Finset.mem_range.1 hk)]
  ring

/-- **The implicit Euler method on dissipative fields.** Let `y` solve `y' = f (t, y)` on
`[a, b]` with `M`-Lipschitz velocity, and let `f r` be dissipative,
`⟪f r u - f r v, u - v⟫ ≤ 0`, for `r ∈ [a, b]`; this holds for every field with a one-sided
Lipschitz constant `μ ≤ 0`. Let the first `N` steps lie in `[0, hmax]`, with `t_N ≤ b`, and let
`Y` satisfy the implicit Euler equations for `k < N`. Then for `n ≤ N` the error is at most
`‖y a - Y 0‖ + M hmax (t_n - a) / 2`, whatever the stiffness of `f`. -/
theorem implicitEuler_error_le_of_dissipative (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0)
    {h : ℕ → ℝ} {Y : ℕ → F} {hmax : ℝ} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax)
    (hb : meshNode a h N ≤ b)
    (hY : ∀ k < N, Y (k + 1) = Y k + h k • f (meshNode a h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - Y n‖ ≤ ‖y a - Y 0‖ + M * hmax / 2 * (meshNode a h n - a) := by
  have herr := implicitEuler_error_le_of_oneSidedLipschitz (μ := 0) hy hM
    (fun r hr u v ↦ by simpa only [zero_mul] using hf r hr u v)
    (fun k hk ↦ ⟨(hh k hk).1, by simp⟩) hb hY hn
  simp only [mul_zero, sub_zero, inv_one, prod_const_one, one_mul, mul_one] at herr
  refine herr.trans ((add_le_add_iff_left _).2 ?_)
  rw [meshNode_sub_self, mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have hk' := (hh k ((mem_range.1 hk).trans_le hn))
  calc (M : ℝ) / 2 * h k ^ 2 = M / 2 * (h k * h k) := by ring
    _ ≤ M / 2 * (hmax * h k) := by gcongr; exacts [hk'.1, hk'.2]
    _ = M * hmax / 2 * h k := by ring

end TauCeti
