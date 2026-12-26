/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic

/-!
# Averaging iterations with step sizes of divergent sum

Let `α t ∈ [0, 1]` be step sizes with `∑ α t = ∞`. The averaging iteration

`z (t + 1) = (1 - α t) • z t + α t • r t`

moves `z` by the fraction `α t` of the way towards the input `r t`. If the inputs tend to `0`,
then so does `z`, whatever its initial value: the products `∏_{s < t} (1 - α s)` tend to `0`,
so the initial value is forgotten, and the inputs of small norm can only keep `z` small. Only the
eventual behaviour of the steps matters, so the convergence statements assume `0 ≤ α t ≤ 1` only
from some time on.

Summation by parts turns this into a statement about noise. If `W` follows the iteration
`W (t + 1) = (1 - α t) • W t + α t • w t` and the series `∑ α t • w t` converges, then
`W t → 0`, although the terms `w t` themselves need not tend to `0`. For `α t = 1 / (t + 1)`,
`W t` is the running average of `w 0, …, w (t - 1)` and this is Kronecker's lemma. In stochastic
approximation the series is a martingale transform whose convergence comes from the martingale
convergence theorem.

The steps `(1 + b) / (n + 1 + θ)` arise from recursions with a forcing and a noise,

`u (n + 1) = (1 - b / (n + θ)) * u n + a n + (S (n + 1) - S n)`,

in which `a n → c` and the accumulated noise `S n` is `o(n)`. For `b > -1` the solutions grow
linearly at the rate `c / (1 + b)`. Counts in urn schemes and growing random graphs satisfy such
recursions, where `S` is a martingale.

## Main results

* `TauCeti.tendsto_prod_range_one_sub_of_not_summable`: `∏_{s < t} (1 - α s) → 0`.
* `TauCeti.tendsto_zero_of_succ_eq_one_sub_smul_add_smul`: the averaging iteration with inputs
  tending to `0` tends to `0`.
* `TauCeti.tendsto_zero_of_tendsto_sum_range_smul`: the averaging iteration of a sequence `w` for
  which `∑ α t • w t` converges tends to `0`.
* `TauCeti.tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add`: linear growth of the solutions of a
  recursion with steps of order `1 / n`, a convergent forcing and a noise of order `o(n)`.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, proof of Lemma 1.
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
  -- From time `T` on, all steps are in `[0, 1]` and their sum still diverges.
  have htail : Tendsto (fun t ↦ ∏ s ∈ range t, (1 - α (T + s))) atTop (𝓝 0) :=
    ((hasProd_one_sub_zero_iff (fun s ↦ (hT _ (Nat.le_add_right T s)).1)
      fun s ↦ (hT _ (Nat.le_add_right T s)).2).2 <| .inr <| by
        simpa only [add_comm _ T] using (summable_nat_add_iff T).not.2 hα).tendsto_prod_nat
  have h := htail.const_mul (∏ s ∈ range T, (1 - α s))
  rw [mul_zero] at h
  refine (tendsto_add_atTop_iff_nat T).1 (h.congr fun t ↦ ?_)
  rw [add_comm t T, prod_range_add]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Averaging with vanishing inputs.** If eventually `0 ≤ α t ≤ 1`, `∑ α t = ∞` and the inputs
`r t` tend to `0`, then the iteration `z (t + 1) = (1 - α t) • z t + α t • r t` tends to `0`, from
any initial value. -/
theorem tendsto_zero_of_succ_eq_one_sub_smul_add_smul {α : ℕ → ℝ} {z r : ℕ → E}
    (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α)
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ t, z (t + 1) = (1 - α t) • z t + α t • r t) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hr (ε / 2) (half_pos hε)).and
    (h0.and h1))
  have hT0 : ∀ s, 0 ≤ α (s + T) := fun s ↦ (hT (s + T) (Nat.le_add_left T s)).2.1
  have hT1 : ∀ s, α (s + T) ≤ 1 := fun s ↦ (hT (s + T) (Nat.le_add_left T s)).2.2
  -- From time `T` on, the excess of `‖z‖` over `ε / 2` decays at least like the products.
  have key : ∀ n, ‖z (n + T)‖ - ε / 2 ≤
      (∏ s ∈ range n, (1 - α (s + T))) * max (‖z T‖ - ε / 2) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hrn : ‖r (n + T)‖ ≤ ε / 2 := by
        simpa using (hT (n + T) (Nat.le_add_left T n)).1.le
      have hstep : ‖z (n + 1 + T)‖ ≤ (1 - α (n + T)) * ‖z (n + T)‖ + α (n + T) * ‖r (n + T)‖ := by
        rw [Nat.add_right_comm, hz]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hT1 n)),
          Real.norm_of_nonneg (hT0 n)]
      have hih := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hT1 n))
      have hr' := mul_le_mul_of_nonneg_left hrn (hT0 n)
      rw [prod_range_succ]
      linarith
  have hprod := (tendsto_prod_range_one_sub_of_not_summable (.of_forall hT0) (.of_forall hT1)
    (by rwa [summable_nat_add_iff T])).mul_const (max (‖z T‖ - ε / 2) 0)
  rw [zero_mul] at hprod
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hprod (ε / 2) (half_pos hε)
  refine ⟨N + T, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + T := ⟨m - T, by omega⟩
  have hn := hN n (by omega)
  rw [Real.dist_eq, sub_zero] at hn
  rw [dist_zero_right]
  linarith [key n, le_abs_self ((∏ s ∈ range n, (1 - α (s + T))) * max (‖z T‖ - ε / 2) 0)]

/-- **Averaging of a summable noise.** If eventually `0 ≤ α t ≤ 1`, `∑ α t = ∞` and the series
`∑ α t • w t` converges, then the iteration `W (t + 1) = (1 - α t) • W t + α t • w t` tends to
`0`, from any initial value. -/
theorem tendsto_zero_of_tendsto_sum_range_smul {α : ℕ → ℝ} {w W : ℕ → E} {L : E}
    (h0 : ∀ᶠ t in atTop, 0 ≤ α t) (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hα : ¬Summable α)
    (hsum : Tendsto (fun t ↦ ∑ s ∈ range t, α s • w s) atTop (𝓝 L))
    (hW : ∀ t, W (t + 1) = (1 - α t) • W t + α t • w t) :
    Tendsto W atTop (𝓝 0) := by
  -- With the tails `R t = L - ∑_{s < t} α s • w s`, the sum `W + R` follows the averaging
  -- iteration with inputs `R`.
  set R : ℕ → E := fun t ↦ L - ∑ s ∈ range t, α s • w s with hR_def
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [hR_def] using (tendsto_const_nhds (x := L)).sub hsum
  have hZ := tendsto_zero_of_succ_eq_one_sub_smul_add_smul (z := fun t ↦ W t + R t) h0 h1 hα hR
    fun t ↦ by simp only [hR_def, sum_range_succ, hW]; module
  simpa using hZ.sub hR

/-- Shifted harmonic steps `d / (t + N + θ + 1)`, `d ≠ 0`, are not summable. -/
private theorem not_summable_const_div_natCast_add {d : ℝ} (hd : d ≠ 0) (N : ℕ) (θ : ℝ)
    (hpos : ∀ t : ℕ, 0 < ((t + N : ℕ) : ℝ) + θ) :
    ¬Summable fun t : ℕ ↦ d / (((t + N : ℕ) : ℝ) + θ + 1) := by
  intro hs
  refine lt_irrefl (1 : ℝ) ((Real.summable_one_div_nat_add_rpow (N + θ + 1) 1).1
    ((hs.div_const d).congr fun t ↦ ?_))
  have h₁ : (t : ℝ) + (N + θ + 1) = ((t + N : ℕ) : ℝ) + θ + 1 := by push_cast; ring
  rw [Real.rpow_one, h₁, abs_of_pos (add_pos (hpos t) one_pos), div_right_comm, div_self hd]

/-- **Linear growth from a noisy recursion.** Suppose that eventually
`u (n + 1) = (1 - b / (n + θ)) * u n + a n + (S (n + 1) - S n)` with `b > -1`, where the forcing
`a n` tends to `c` and the accumulated noise `S n` is `o(n)`. Then `u n / n → c / (1 + b)`. -/
theorem tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add {u a S : ℕ → ℝ} {b c θ : ℝ}
    (hb : -1 < b) (ha : Tendsto a atTop (𝓝 c)) (hS : Tendsto (fun n : ℕ ↦ S n / n) atTop (𝓝 0))
    (hu : ∀ᶠ n : ℕ in atTop, u (n + 1) = (1 - b / (n + θ)) * u n + a n + (S (n + 1) - S n)) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (c / (1 + b))) := by
  have hb' : 0 < 1 + b := by linarith
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + θ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.and (hcast.eventually_gt_atTop 0))
  have hrec (t : ℕ) := (hN (t + N) (Nat.le_add_left N t)).1
  have hpos (t : ℕ) : 0 < ((t + N : ℕ) : ℝ) + θ := (hN (t + N) (Nat.le_add_left N t)).2
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + θ)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop θ
  have hSθ : Tendsto (fun n : ℕ ↦ S n / (n + θ)) atTop (𝓝 0) := by
    refine (by simpa using hS.mul hratio : Tendsto (fun n : ℕ ↦ S n / n * (n / (n + θ))) atTop
      (𝓝 0)).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [div_mul_div_cancel₀ this]
  -- After subtracting the noise and the drift, `u n / (n + θ)` is an averaging iteration.
  have hα : Tendsto (fun t : ℕ ↦ (1 + b) / (((t + N : ℕ) : ℝ) + θ + 1)) atTop (𝓝 0) :=
    ((tendsto_atTop_add_const_right _ 1 hcast).comp (tendsto_add_atTop_nat N)).const_div_atTop _
  have hz := tendsto_zero_of_succ_eq_one_sub_smul_add_smul
    (α := fun t : ℕ ↦ (1 + b) / (((t + N : ℕ) : ℝ) + θ + 1))
    (z := fun t : ℕ ↦ (u (t + N) - S (t + N)) / (((t + N : ℕ) : ℝ) + θ) - c / (1 + b))
    (r := fun t : ℕ ↦ (a (t + N) - c - b * (S (t + N) / (((t + N : ℕ) : ℝ) + θ))) / (1 + b))
    (.of_forall fun t ↦ div_nonneg hb'.le (by linarith [hpos t]))
    (hα.eventually (ge_mem_nhds one_pos)) ?_ ?_ fun t ↦ ?_
  · refine (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ u n / n) N).1 ?_
    have hlim := (((hz.add_const (c / (1 + b))).add
      (hSθ.comp (tendsto_add_atTop_nat N))).div (hratio.comp (tendsto_add_atTop_nat N)) one_ne_zero)
    simp only [zero_add, add_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    have h₁ : ((t + N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h₂ := (hpos t).ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
    ring
  · exact not_summable_const_div_natCast_add hb'.ne' N θ hpos
  · have := ((ha.comp (tendsto_add_atTop_nat N)).sub_const c).sub
      ((hSθ.comp (tendsto_add_atTop_nat N)).const_mul b)
    simpa using this.div_const (1 + b)
  · have h₁ := (hpos t).ne'
    have h₂ : ((t + N : ℕ) : ℝ) + θ + 1 ≠ 0 := (add_pos (hpos t) one_pos).ne'
    have h₃ : ((t + 1 + N : ℕ) : ℝ) + θ = ((t + N : ℕ) : ℝ) + θ + 1 := by push_cast; ring
    rw [h₃, show t + 1 + N = t + N + 1 by omega, hrec t]
    generalize ((t + N : ℕ) : ℝ) + θ = d at *
    simp only [smul_eq_mul]
    field_simp
    ring

end TauCeti
