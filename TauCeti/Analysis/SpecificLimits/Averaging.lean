/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Averaging iterations with step sizes of divergent sum

Let `α t ∈ [0, 1]` be step sizes with `∑ α t = ∞`. The averaging iteration

`z (t + 1) = (1 - α t) • z t + α t • r t`

moves `z` by the fraction `α t` of the way towards the input `r t`. If the inputs are eventually
of norm at most `c`, then so is `z` up to any `ε > 0`, whatever its initial value: the products
`∏_{s < t} (1 - α s)` tend to `0`, so the initial value is forgotten. In particular, if the
inputs tend to `0`, then so does `z`. Only the eventual behaviour of the steps matters, so the
statements assume `0 ≤ α t ≤ 1` only from some time on.

Summation by parts adds a noise to the inputs. If
`z (t + 1) = (1 - α t) • z t + α t • (g t + w t)` with inputs `g t` of norm at most `c` and the
series `∑ α t • w t` converges, then `z` is still eventually of norm at most `c + ε`, although the
terms `w t` themselves need not tend to `0`. For `g = 0` this says that the iteration
`W (t + 1) = (1 - α t) • W t + α t • w t` tends to `0`. For `α t = 1 / (t + 1)`, `W t` is the
running average of `w 0, …, w (t - 1)` and this is Kronecker's lemma. In stochastic
approximation the series is a martingale transform whose convergence comes from the martingale
convergence theorem.

## Main results

* `TauCeti.tendsto_prod_range_one_sub_of_not_summable`: `∏_{s < t} (1 - α s) → 0`.
* `TauCeti.eventually_le_add_of_succ_le_one_sub_mul_add_mul`: a real sequence with
  `u (t + 1) ≤ (1 - α t) * u t + α t * c` is eventually at most `c + ε`.
* `TauCeti.eventually_norm_le_add_of_tendsto_sum_range_smul`: the averaging iteration of inputs of
  norm at most `c` plus a noise `w` for which `∑ α t • w t` converges is eventually of norm at
  most `c + ε`.
* `TauCeti.tendsto_zero_of_succ_eq_one_sub_smul_add_smul`: the averaging iteration with inputs
  tending to `0` tends to `0`.
* `TauCeti.tendsto_zero_of_tendsto_sum_range_smul`: the averaging iteration of a sequence `w` for
  which `∑ α t • w t` converges tends to `0`.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, proofs of Lemma 1 and Theorem 3.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- If eventually `0 ≤ α t ≤ 1`, and `∑ α t = ∞`, the products `∏_{s < t} (1 - α s)` tend
to `0`. -/
theorem tendsto_prod_range_one_sub_of_not_summable {α : ℕ → ℝ} (h0 : ∀ᶠ t in atTop, 0 ≤ α t)
    (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α) :
    Tendsto (fun t ↦ ∏ s ∈ range t, (1 - α s)) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h0.and h1)
  -- From time `T` on, `0 ≤ 1 - α s ≤ exp (-α s)`, and the exponents sum to `-∞`.
  have htail : Tendsto (fun t ↦ ∏ s ∈ range t, (1 - α (T + s))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun t ↦ ∑ s ∈ range t, α (T + s)) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun s ↦ (hT _ (Nat.le_add_right T s)).1).1
        (by simpa only [add_comm _ T] using (summable_nat_add_iff T).not.2 hα)
    refine squeeze_zero
      (fun t ↦ prod_nonneg fun s _ ↦ sub_nonneg.2 (hT _ (Nat.le_add_right T s)).2) (fun t ↦ ?_)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
    calc ∏ s ∈ range t, (1 - α (T + s)) ≤ ∏ s ∈ range t, Real.exp (-α (T + s)) :=
          prod_le_prod₀ (fun s _ ↦ sub_nonneg.2 (hT _ (Nat.le_add_right T s)).2) fun s _ ↦
            Real.one_sub_le_exp_neg _
      _ = Real.exp (-∑ s ∈ range t, α (T + s)) := by rw [← Real.exp_sum, sum_neg_distrib]
  have h := htail.const_mul (∏ s ∈ range T, (1 - α s))
  rw [mul_zero] at h
  refine (tendsto_add_atTop_iff_nat T).1 (h.congr fun t ↦ ?_)
  rw [add_comm t T, prod_range_add]

/-- **Averaging with bounded inputs.** If eventually `0 ≤ α t ≤ 1`, `∑ α t = ∞` and
`u (t + 1) ≤ (1 - α t) * u t + α t * c`, then `u t ≤ c + ε` from some time on, for every
`ε > 0`. -/
theorem eventually_le_add_of_succ_le_one_sub_mul_add_mul {α u : ℕ → ℝ} {c ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α)
    (hu : ∀ᶠ t in atTop, u (t + 1) ≤ (1 - α t) * u t + α t * c) :
    ∀ᶠ t in atTop, u t ≤ c + ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((h0.and h1).and hu)
  have hT0 : ∀ s, 0 ≤ α (s + T) := fun s ↦ (hT (s + T) (Nat.le_add_left T s)).1.1
  have hT1 : ∀ s, α (s + T) ≤ 1 := fun s ↦ (hT (s + T) (Nat.le_add_left T s)).1.2
  -- From time `T` on, the excess of `u` over `c` decays at least like the products.
  have key : ∀ n, u (n + T) - c ≤ (∏ s ∈ range n, (1 - α (s + T))) * max (u T - c) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := (hT (n + T) (Nat.le_add_left T n)).2
      have hih := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hT1 n))
      rw [Nat.add_right_comm, prod_range_succ]
      linarith [show (1 - α (n + T)) * ((∏ s ∈ range n, (1 - α (s + T))) * max (u T - c) 0) =
        (∏ s ∈ range n, (1 - α (s + T))) * (1 - α (n + T)) * max (u T - c) 0 by ring]
  have hprod := (tendsto_prod_range_one_sub_of_not_summable (.of_forall hT0) (.of_forall hT1)
    (by rwa [summable_nat_add_iff T])).mul_const (max (u T - c) 0)
  rw [zero_mul] at hprod
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hprod.eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨N + T, fun t ht ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = n + T := ⟨t - T, by omega⟩
  linarith [key n, hN n (by omega)]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Averaging of bounded inputs with a summable noise.** If eventually `0 ≤ α t ≤ 1`,
`∑ α t = ∞`, the inputs `g t` are eventually of norm at most `c` and the series `∑ α t • w t`
converges, then the iteration `z (t + 1) = (1 - α t) • z t + α t • (g t + w t)` is eventually of
norm at most `c + ε`, for every `ε > 0` and from any initial value. -/
theorem eventually_norm_le_add_of_tendsto_sum_range_smul {α : ℕ → ℝ} {z g w : ℕ → E} {c ε : ℝ}
    {L : E} (hε : 0 < ε) (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1)
    (hα : ¬Summable α) (hg : ∀ᶠ t in atTop, ‖g t‖ ≤ c)
    (hsum : Tendsto (fun t ↦ ∑ s ∈ range t, α s • w s) atTop (𝓝 L))
    (hz : ∀ t, z (t + 1) = (1 - α t) • z t + α t • (g t + w t)) :
    ∀ᶠ t in atTop, ‖z t‖ ≤ c + ε := by
  -- With the tails `R t = L - ∑_{s < t} α s • w s`, the sum `z + R` follows the averaging
  -- iteration with the inputs `g + R`, which are eventually of norm at most `c + ε / 3`.
  set R : ℕ → E := fun t ↦ L - ∑ s ∈ range t, α s • w s with hR_def
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [hR_def] using (tendsto_const_nhds (x := L)).sub hsum
  have hRε : ∀ᶠ t in atTop, ‖R t‖ ≤ ε / 3 :=
    (Metric.tendsto_nhds.1 hR (ε / 3) (by positivity)).mono fun t ht ↦ by
      rw [dist_zero_right] at ht
      exact ht.le
  have hd : ∀ᶠ t in atTop,
      ‖z (t + 1) + R (t + 1)‖ ≤ (1 - α t) * ‖z t + R t‖ + α t * (c + ε / 3) := by
    filter_upwards [h0, h1, hg, hRε] with t h0t h1t hgt hRt
    have heq : z (t + 1) + R (t + 1) = (1 - α t) • (z t + R t) + α t • (g t + R t) := by
      simp only [hR_def, sum_range_succ, hz]
      module
    rw [heq]
    calc ‖(1 - α t) • (z t + R t) + α t • (g t + R t)‖
        ≤ ‖(1 - α t) • (z t + R t)‖ + ‖α t • (g t + R t)‖ := norm_add_le _ _
      _ = (1 - α t) * ‖z t + R t‖ + α t * ‖g t + R t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1t),
          Real.norm_of_nonneg h0t]
      _ ≤ (1 - α t) * ‖z t + R t‖ + α t * (c + ε / 3) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hgt hRt)
  filter_upwards [eventually_le_add_of_succ_le_one_sub_mul_add_mul
    (u := fun t ↦ ‖z t + R t‖) (by positivity : 0 < ε / 3) h0 h1 hα hd, hRε] with t ht hRt
  calc ‖z t‖ = ‖(z t + R t) - R t‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖z t + R t‖ + ‖R t‖ := norm_sub_le _ _
    _ ≤ c + ε := by linarith

/-- **Averaging with vanishing inputs.** If eventually `0 ≤ α t ≤ 1`, `∑ α t = ∞` and the inputs
`r t` tend to `0`, then the iteration `z (t + 1) = (1 - α t) • z t + α t • r t` tends to `0`, from
any initial value. -/
theorem tendsto_zero_of_succ_eq_one_sub_smul_add_smul {α : ℕ → ℝ} {z r : ℕ → E}
    (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α)
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ t, z (t + 1) = (1 - α t) • z t + α t • r t) :
    Tendsto z atTop (𝓝 0) := by
  -- The inputs are eventually of norm at most `ε / 2`, and there is no noise.
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hr' : ∀ᶠ t in atTop, ‖r t‖ ≤ ε / 2 :=
    (Metric.tendsto_nhds.1 hr (ε / 2) (half_pos hε)).mono fun t ht ↦ by
      rw [dist_zero_right] at ht
      exact ht.le
  filter_upwards [eventually_norm_le_add_of_tendsto_sum_range_smul (z := z) (w := fun _ ↦ (0 : E))
    (half_pos (half_pos hε)) h0 h1 hα hr' (by simpa using tendsto_const_nhds (x := (0 : E)))
    fun t ↦ by rw [hz, add_zero]] with t ht
  rw [dist_zero_right]
  linarith

/-- **Averaging of a summable noise.** If eventually `0 ≤ α t ≤ 1`, `∑ α t = ∞` and the series
`∑ α t • w t` converges, then the iteration `W (t + 1) = (1 - α t) • W t + α t • w t` tends to
`0`, from any initial value. -/
theorem tendsto_zero_of_tendsto_sum_range_smul {α : ℕ → ℝ} {w W : ℕ → E} {L : E}
    (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α)
    (hsum : Tendsto (fun t ↦ ∑ s ∈ range t, α s • w s) atTop (𝓝 L))
    (hW : ∀ t, W (t + 1) = (1 - α t) • W t + α t • w t) :
    Tendsto W atTop (𝓝 0) := by
  -- This is the averaging of bounded inputs with the inputs `0` and the bound `0`.
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [eventually_norm_le_add_of_tendsto_sum_range_smul (z := W) (g := fun _ ↦ (0 : E))
    (c := 0) (half_pos hε) h0 h1 hα (.of_forall fun _ ↦ norm_zero.le) hsum
    fun t ↦ by rw [hW, zero_add]] with t ht
  rw [dist_zero_right]
  linarith

end TauCeti
