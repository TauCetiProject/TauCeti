/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.PSeries.Shifted

/-!
# Averaging iterations with step sizes of divergent sum

Let `α t ∈ [0, 1]` be step sizes with `∑ α t = ∞`. The averaging iteration

`z (t + 1) = (1 - α t) • z t + α t • r t`

moves `z` by the fraction `α t` of the way towards the input `r t`. If the inputs are eventually
of norm at most `c`, then so is `z` up to any `ε > 0`, whatever its initial value: the products
`∏_{s < t} (1 - α s)` tend to `0`, so the initial value is forgotten. In particular, if the
inputs tend to `0`, then so does `z`. Only the eventual behaviour of the steps matters, so the
statements assume `0 ≤ α t ≤ 1` only from some time on.

Without inputs, `z t = ∏_{s < t} (1 - α s) • z 0`. For `z 0 ≠ 0` this tends to `0` if and only if
`∑ α t = ∞` or some step is equal to `1`.

Summation by parts adds a noise to the inputs. If
`z (t + 1) = (1 - α t) • z t + α t • (g t + w t)` with inputs `g t` of norm at most `c` and the
series `∑ α t • w t` converges, then `z` is still eventually of norm at most `c + ε`, although the
terms `w t` themselves need not tend to `0`. For `g = 0` this says that the iteration
`W (t + 1) = (1 - α t) • W t + α t • w t` tends to `0`. For `α t = 1 / (t + 1)`, `W t` is the
running average of `w 0, …, w (t - 1)` and this is Kronecker's lemma. In stochastic
approximation the series is a martingale transform whose convergence comes from the martingale
convergence theorem. Conversely, if the norms of the noise are eventually bounded below by some
`c > 0` and `W t → 0`, then `α t → 0`.

A noise that may grow with the iterates is written as `G t • w t` with a nondecreasing scale
`G t ≥ 0`, for instance the running maximum of the norms of `z`. If the steps lie in `[0, 1]`, the
inputs and the initial value are of norm at most `c` and the partial sums of `∑ α t • w t` stay
within `δ` of a point, then `z (t + 1)` is of norm at most `c + 2 * (G t * δ)`. For a fixed `δ` this
alone does not bound `z`, since `G` may grow with `z`. In asynchronous stochastic approximation of a
map `F` on a finite measure space, the normalized series `∑ α t • w t` converges almost surely, so
that `δ` is as small as desired from a late time on. If moreover `F` has at most linear growth with
a factor `β < 1` in a weighted max norm, then the inputs are at most `β` times the running maximum
plus a constant. For small `δ` this factor absorbs the error `2 * (G t * δ)`, and the iterates are
almost surely bounded.

The steps `(1 + b) / (n + 1 + θ)` arise from recursions with a forcing and a noise,

`u (n + 1) = (1 - b / (n + θ)) * u n + a n + (S (n + 1) - S n)`,

in which `a n → c` and the accumulated noise `S n` is `o(n)`. For `b > -1` the solutions grow
linearly at the rate `c / (1 + b)`. Counts in urn schemes and growing random graphs satisfy such
recursions, where `S` is a martingale.

## Main results

* `TauCeti.tendsto_prod_range_one_sub_of_not_summable`: `∏_{s < t} (1 - α s) → 0`.
* `TauCeti.tendsto_zero_iff_of_succ_eq_one_sub_smul`: the iteration `z (t + 1) = (1 - α t) • z t`
  from `z 0 ≠ 0` tends to `0` if and only if some step is `1` or `∑ α t = ∞`.
* `TauCeti.eventually_le_add_of_succ_le_one_sub_mul_add_mul`: a real sequence with
  `u (t + 1) ≤ (1 - α t) * u t + α t * c` is eventually at most `c + ε`.
* `TauCeti.eventually_norm_le_add_of_tendsto_sum_range_smul`: the averaging iteration of inputs of
  norm at most `c` plus a noise `w` for which `∑ α t • w t` converges is eventually of norm at
  most `c + ε`.
* `TauCeti.norm_succ_le_add_of_norm_sum_range_smul_sub_le`: a bound at a fixed time for the
  averaging iteration, with steps in `[0, 1]`, of bounded inputs plus a noise `G t • v t` with a
  nondecreasing scale `G t ≥ 0` and a series `∑ α t • v t` whose partial sums stay close to a point.
* `TauCeti.tendsto_zero_of_succ_eq_one_sub_smul_add_smul`: the averaging iteration with inputs
  tending to `0` tends to `0`.
* `TauCeti.tendsto_zero_of_tendsto_sum_range_smul`: the averaging iteration of a sequence `w` for
  which `∑ α t • w t` converges tends to `0`.
* `TauCeti.tendsto_step_zero_of_le_norm_noise`: if the averaging iteration of a noise whose norms
  are eventually at least `c > 0` tends to `0`, then so do the steps.
* `TauCeti.tendsto_div_natCast_of_succ_eq_one_sub_div_mul_add`: linear growth of the solutions of a
  recursion with steps of order `1 / n`, a convergent forcing and a noise of order `o(n)`.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, proofs of Lemma 1 and Theorems 1 and 3.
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

/-- **Averaging without inputs.** For steps that are eventually in `[0, 1]` and a nonzero initial
value, the iteration `z (t + 1) = (1 - α t) • z t` tends to `0` if and only if some step is equal to
`1` or the steps are not summable. -/
theorem tendsto_zero_iff_of_succ_eq_one_sub_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℕ → ℝ} {z : ℕ → F} (h0 : ∀ᶠ t in atTop, 0 ≤ α t)
    (h1 : ∀ᶠ t in atTop, α t ≤ 1) (hz0 : z 0 ≠ 0) (hz : ∀ t, z (t + 1) = (1 - α t) • z t) :
    Tendsto z atTop (𝓝 0) ↔ (∃ t, α t = 1) ∨ ¬Summable α := by
  have hprodz (t : ℕ) : z t = (∏ s ∈ range t, (1 - α s)) • z 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [hz, ih, smul_smul, prod_range_succ, mul_comm]
  refine ⟨fun h ↦ or_iff_not_imp_right.2 fun hα ↦ ?_, ?_⟩
  · -- For summable steps the partial products converge to the infinite product.
    have hα := not_not.1 hα
    have hprod := h.norm.mul_const ‖z 0‖⁻¹
    rw [norm_zero, zero_mul] at hprod
    refine (tprod_one_sub_eq_zero_iff hα.norm).1 <| tendsto_nhds_unique
      (multipliable_one_sub_of_summable hα.norm).hasProd.tendsto_prod_nat <|
        tendsto_zero_iff_norm_tendsto_zero.2 <| hprod.congr fun t ↦ ?_
    rw [hprodz t, norm_smul, mul_inv_cancel_right₀ (norm_ne_zero_iff.2 hz0)]
  · rintro (⟨T, hT⟩ | hα)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      rw [hprodz t, prod_eq_zero (mem_range.2 ht) (by rw [hT, sub_self]), zero_smul]
    · have hprod := (tendsto_prod_range_one_sub_of_not_summable h0 h1 hα).smul_const (z 0)
      rw [zero_smul] at hprod
      exact hprod.congr fun t ↦ (hprodz t).symm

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

/-- **Averaging of bounded inputs with a growing noise.** Consider the iteration
`z (t + 1) = (1 - α t) • z t + α t • (g t + G t • v t)`, whose noise terms `v t` are scaled by a
nondecreasing `G t ≥ 0`. If up to time `t` the steps lie in `[0, 1]`, the inputs and the initial
value are of norm at most `c` and the partial sums of the series `∑ α t • v t` stay within `δ` of
a point `L`, then `z (t + 1)` is of norm at most `c + 2 * (G t * δ)`. The hypotheses only concern
the times up to `t`, so the bound applies in an induction where `g` and `G` depend on the past
of `z`. -/
theorem norm_succ_le_add_of_norm_sum_range_smul_sub_le {α G : ℕ → ℝ} {z g v : ℕ → E} {c δ : ℝ}
    {L : E} {t : ℕ} (h0 : ∀ s ≤ t, 0 ≤ α s) (h1 : ∀ s ≤ t, α s ≤ 1) (hG0 : 0 ≤ G 0)
    (hG : MonotoneOn G (Set.Iic t)) (hg : ∀ s ≤ t, ‖g s‖ ≤ c) (hz0 : ‖z 0‖ ≤ c)
    (hsum : ∀ s ≤ t + 1, ‖∑ r ∈ range s, α r • v r - L‖ ≤ δ)
    (hz : ∀ s ≤ t, z (s + 1) = (1 - α s) • z s + α s • (g s + G s • v s)) :
    ‖z (t + 1)‖ ≤ c + 2 * (G t * δ) := by
  set R : ℕ → E := fun s ↦ ∑ r ∈ range s, α r • v r - L with hR_def
  have hGs (s : ℕ) (hs : s ≤ t) : 0 ≤ G s := hG0.trans (hG (Nat.zero_le t) hs (Nat.zero_le s))
  have hGR {a : ℝ} (ha : 0 ≤ a) (r : ℕ) (hr : r ≤ t + 1) : ‖a • R r‖ ≤ a * δ := by
    rw [norm_smul_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hsum r hr) ha
  -- `z (s + 1) - G s • R (s + 1)` is an average of `z s - G s • R s` and `g s - G s • R s`.
  have hstep (s : ℕ) (hs : s ≤ t) (hzs : ‖z s - G s • R s‖ ≤ c + G s * δ) :
      ‖z (s + 1) - G s • R (s + 1)‖ ≤ c + G s * δ := by
    have heq : z (s + 1) - G s • R (s + 1) =
        (1 - α s) • (z s - G s • R s) + α s • (g s - G s • R s) := by
      simp only [hR_def, sum_range_succ, hz s hs]
      module
    have hgs : ‖g s - G s • R s‖ ≤ c + G s * δ :=
      norm_sub_le_of_le (hg s hs) (hGR (hGs s hs) s (by omega))
    rw [heq]
    simpa only [AffineMap.lineMap_apply_module] using
      norm_lineMap_le_of_norm_le hzs hgs (t := α s) ⟨h0 s hs, h1 s hs⟩
  -- Raising the scale from `G s` to `G (s + 1)` costs at most `(G (s + 1) - G s) * δ`.
  have key (s : ℕ) (hs : s ≤ t) : ‖z s - G s • R s‖ ≤ c + G s * δ := by
    induction s with
    | zero => exact norm_sub_le_of_le hz0 (hGR hG0 0 (by omega))
    | succ s ih =>
      have hGm : 0 ≤ G (s + 1) - G s :=
        sub_nonneg.2 (hG (Nat.le_of_succ_le hs) hs s.le_succ)
      have heq : z (s + 1) - G (s + 1) • R (s + 1) =
          (z (s + 1) - G s • R (s + 1)) - (G (s + 1) - G s) • R (s + 1) := by module
      rw [heq]
      exact (norm_sub_le_of_le (hstep s (Nat.le_of_succ_le hs) (ih (Nat.le_of_succ_le hs)))
        (hGR hGm (s + 1) (by omega))).trans_eq (by ring)
  linarith [norm_sub_norm_le (z (t + 1)) (G t • R (t + 1)), hstep t le_rfl (key t le_rfl),
    hGR (hGs t le_rfl) (t + 1) le_rfl]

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

/-- **Noise bounded away from `0` needs steps that tend to `0`.** If eventually `‖w t‖ ≥ c` for some
`c > 0` and `W (t + 1) = (1 - α t) • W t + α t • w t`, and `W t` tends to `0`, then the steps `α t`
tend to `0`. -/
theorem tendsto_step_zero_of_le_norm_noise {α : ℕ → ℝ} {w W : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ t in atTop, c ≤ ‖w t‖)
    (hW : ∀ᶠ t in atTop, W (t + 1) = (1 - α t) • W t + α t • w t) (h : Tendsto W atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 0) := by
  -- The increment of `W` is `α t • (w t - W t)`, and eventually `w t - W t` has norm at least
  -- `c / 2`.
  have hinc : Tendsto (fun t ↦ ‖W (t + 1) - W t‖ / (c / 2)) atTop (𝓝 0) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).2 h).sub h).norm.div_const (c / 2)
  refine squeeze_zero_norm' ?_ hinc
  filter_upwards [hw, hW, h.norm.eventually_le_const (u := c / 2) (by simpa using hc)]
    with t hwt hWt ht
  have hsub : c / 2 ≤ ‖w t - W t‖ := by
    linarith [norm_sub_norm_le (w t) (W t)]
  rw [hWt, show (1 - α t) • W t + α t • w t - W t = α t • (w t - W t) by module, norm_smul,
    le_div_iff₀ (half_pos hc)]
  gcongr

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
  · simpa [add_assoc] using Real.not_summable_div_natCast_add hb'.ne' (N + (θ + 1))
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
