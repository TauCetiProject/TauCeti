/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Martingale.Convergence
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Conditional
import TauCeti.Probability.Process.Adapted

/-!
# Series of square-integrable martingale differences

A sequence `Y s` of functions with values in a real Banach space is a sequence of martingale
differences for a filtration `ℱ` if each `Y s` is `ℱ (s + 1)`-measurable with
`μ[Y s | ℱ s] = 0`; its partial sums `∑_{s < t} Y s` form a martingale. The conditional
differences `E_{s + 1} v_{s + 1} - E_s v_{s + 1}` of an arbitrary sequence `v` are martingale
differences, so their synthesis started at `E₀ v₀` is a martingale. When the `Y s` are
real-valued and square-integrable they are orthogonal in `L²`, so the second moment of a partial
sum is the sum of the second moments of its terms. If these second moments are summable, the
martingale is bounded in `L²`, hence in `L¹`, and the almost everywhere martingale convergence
theorem shows that the series `∑ Y s` converges almost everywhere.

## Main results

* `TauCeti.MeasureTheory.martingale_sum_range`: the partial sums of martingale differences form
  a martingale.
* `MeasureTheory.Martingale.sum_indicator_sub`: the martingale transform of a martingale by
  predictable events, `∑_{k < n} 1_{A k} (f_{k+1} - f_k)`, is a martingale.
* `TauCeti.MeasureTheory.martingale_condExp_add_sum_condExp_sub`: the synthesis
  `E₀ v₀ + ∑_{s < k} (E_{s + 1} - E_s) v_{s + 1}` of the conditional differences of any sequence
  `v` is a martingale.
* `MeasureTheory.Martingale.sum_map_sub_ae_eq_sum_condExp_sub`: conversely, the transform
  `∑_{k < N} φ_{k + 1} (g_{k + 1} - g_k)` of a martingale `g` by continuous linear maps is almost
  everywhere the synthesis of the conditional differences of `v_{k + 1} = φ_{k + 1} ∘ g_N`.
* `TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero`: the second moment of a
  partial sum of square-integrable martingale differences is the sum of their second moments.
* `TauCeti.MeasureTheory.integral_sq_sum_range_add_le_of_condExp_eq_zero`: the second moment of a
  sum of `n` consecutive martingale differences bounded by `C` is at most `n C ^ 2`.
* `TauCeti.MeasureTheory.exists_ae_tendsto_sum_range_of_summable_integral_sq`: if the second
  moments are summable, the series converges almost everywhere.
-/

public section

open MeasureTheory Filter Finset Topology
open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- A partial sum of a sequence whose `s`-th term is `ℱ (s + 1)`-measurable is measurable at the
time of its last term. -/
theorem stronglyMeasurable_sum_range_of_succ {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {Y : ℕ → Ω → M} (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (t : ℕ) :
    StronglyMeasurable[ℱ t] fun ω ↦ ∑ s ∈ range t, Y s ω :=
  Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
    (hY s).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hs)))

/-- The partial sums of integrable martingale differences form a martingale. The filtration
only needs to be σ-finite, so the measure may be infinite. -/
theorem martingale_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] {Y : ℕ → Ω → E}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hint : ∀ s, Integrable (Y s) μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) :
    Martingale (fun t ω ↦ ∑ s ∈ range t, Y s ω) ℱ μ := by
  refine (StronglyAdapted.martingale_iff_setIntegral_eq (stronglyMeasurable_sum_range_of_succ hY)
    fun t ↦ integrable_finsetSum _ fun s _ ↦ hint s).2 fun s t hst A hA ↦ ?_
  -- Each later difference has zero integral over the earlier event `A`.
  have hzero (r : ℕ) (hr : r ∈ Ico s t) : ∫ ω in A, Y r ω ∂μ = 0 := by
    rw [← setIntegral_condExp (ℱ.le r) (hint r) (ℱ.mono (mem_Ico.1 hr).1 A hA)]
    exact (integral_congr_ae (ae_restrict_of_ae (hc r))).trans (integral_zero _ _)
  rw [integral_finsetSum _ fun r _ ↦ (hint r).integrableOn,
    integral_finsetSum _ fun r _ ↦ (hint r).integrableOn, ← sum_range_add_sum_Ico _ hst,
    sum_eq_zero hzero, add_zero]

/-- **Synthesis of conditional differences.** For any sequence `v` of functions, the process

`k ↦ E₀ v₀ + ∑_{s < k} (E_{s + 1} - E_s) v_{s + 1}`

is a martingale: its differences are the conditional differences of the `v`s. -/
theorem martingale_condExp_add_sum_condExp_sub [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (v : ℕ → Ω → E) :
    Martingale (fun k ω ↦ μ[v 0 | ℱ 0] ω +
      ∑ s ∈ range k, (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · exact (stronglyMeasurable_condExp.mono (ℱ.mono k.zero_le)).add
      (stronglyMeasurable_sum_range_of_succ (fun s ↦ stronglyMeasurable_condExp.sub
        (stronglyMeasurable_condExp.mono (ℱ.mono s.le_succ))) k)
  · exact integrable_condExp.add
      (integrable_finsetSum _ fun s _ ↦ integrable_condExp.sub integrable_condExp)
  · have hdiff : ((fun ω ↦ μ[v 0 | ℱ 0] ω +
          ∑ s ∈ range (k + 1), (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) -
        fun ω ↦ μ[v 0 | ℱ 0] ω +
          ∑ s ∈ range k, (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) =
        μ[v (k + 1) | ℱ (k + 1)] - μ[v (k + 1) | ℱ k] := by
      ext ω
      simp only [Pi.sub_apply, sum_range_succ]
      abel
    rw [hdiff]
    filter_upwards [condExp_sub (m := ℱ k) (integrable_condExp (m := ℱ (k + 1)) (f := v (k + 1)))
      (integrable_condExp (m := ℱ k) (f := v (k + 1))),
      condExp_condExp_of_le (f := v (k + 1)) (μ := μ) (ℱ.mono k.le_succ) (ℱ.le (k + 1))]
      with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
      integrable_condExp, sub_self, Pi.zero_apply]

variable {Y : ℕ → Ω → ℝ}

/-- **Orthogonality of martingale differences.** The second moment of a partial sum of
square-integrable martingale differences is the sum of their second moments. -/
theorem integral_sq_sum_range_of_condExp_eq_zero [IsFiniteMeasure μ]
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hL2 : ∀ s, MemLp (Y s) 2 μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (t : ℕ) :
    ∫ ω, (∑ s ∈ range t, Y s ω) ^ 2 ∂μ = ∑ s ∈ range t, ∫ ω, Y s ω ^ 2 ∂μ := by
  -- The cross terms vanish: pull the `ℱ j`-measurable earlier term out of `μ[Y j | ℱ j]`
  -- (for real functions `f • g` is `f * g` by `smul_eq_mul`).
  have horth {i j : ℕ} (hij : i < j) : ∫ ω, Y i ω * Y j ω ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le j)]
    exact integral_eq_zero_of_ae (TauCeti.MeasureTheory.condExp_smul_eq_zero_of_condExp_eq_zero
      ((hY i).mono (ℱ.mono (Nat.succ_le_of_lt hij))).aestronglyMeasurable
      ((hL2 i).integrable_mul (hL2 j)) ((hL2 j).integrable one_le_two) (hc j))
  refine TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero (fun s _ ↦ hL2 s)
    fun i _ j _ hij ↦ ?_
  rcases hij.lt_or_gt with h | h
  · exact horth h
  · simpa only [mul_comm] using horth h

/-- The second moment of a sum of `n` consecutive martingale differences bounded by `C` is at most
`n C ^ 2`. -/
theorem integral_sq_sum_range_add_le_of_condExp_eq_zero [IsProbabilityMeasure μ] {C : ℝ}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hC : ∀ s, ∀ᵐ ω ∂μ, |Y s ω| ≤ C)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (m n : ℕ) :
    ∫ ω, (∑ l ∈ range n, Y (m + l) ω) ^ 2 ∂μ ≤ n * C ^ 2 := by
  have hL2 (s : ℕ) : MemLp (Y s) 2 μ :=
    .of_bound ((hY s).mono (ℱ.le _)).aestronglyMeasurable C (hC s)
  -- Orthogonality for the filtration started at the time `m`.
  rw [integral_sq_sum_range_of_condExp_eq_zero (Y := fun l ↦ Y (m + l))
    (ℱ := ⟨fun l ↦ ℱ (m + l), fun _ _ h ↦ ℱ.mono (by gcongr), fun _ ↦ ℱ.le _⟩)
    (fun l ↦ hY _) (fun l ↦ hL2 _) (fun l ↦ hc _)]
  refine (sum_le_sum fun l _ ↦ integral_mono_ae (hL2 _).integrable_sq
    (integrable_const (C ^ 2)) ?_).trans_eq (by simp)
  filter_upwards [hC (m + l)] with ω hω
  exact sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2

/-- **Convergence of square-summable martingale difference series.** If square-integrable
martingale differences have summable second moments, their series converges almost
everywhere. -/
theorem exists_ae_tendsto_sum_range_of_summable_integral_sq [IsFiniteMeasure μ]
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hL2 : ∀ s, MemLp (Y s) 2 μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (hsum : Summable fun s ↦ ∫ ω, Y s ω ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun t ↦ ∑ s ∈ range t, Y s ω) atTop (𝓝 c) := by
  refine (martingale_sum_range hY (fun s ↦ (hL2 s).integrable one_le_two) hc).submartingale
    |>.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le fun t ↦ ?_)
      (ENNReal.ofReal_lt_top (r := μ.real Set.univ + ∑' s, ∫ ω, Y s ω ^ 2 ∂μ)))
  -- The `L¹` norm is controlled by the second moment through `|x| ≤ 1 + x ^ 2`.
  have hS : MemLp (fun ω ↦ ∑ s ∈ range t, Y s ω) 2 μ := memLp_finsetSum _ fun s _ ↦ hL2 s
  rw [eLpNorm_one_eq_lintegral_eNorm hS.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hS.integrable one_le_two)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ ω, ‖∑ s ∈ range t, Y s ω‖ ∂μ
      ≤ ∫ ω, (1 + (∑ s ∈ range t, Y s ω) ^ 2) ∂μ :=
        integral_mono (hS.integrable one_le_two).norm
          ((integrable_const 1).add hS.integrable_sq) fun ω ↦ by
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (∑ s ∈ range t, Y s ω), sq_abs (∑ s ∈ range t, Y s ω)]
    _ = μ.real Set.univ + ∑ s ∈ range t, ∫ ω, Y s ω ^ 2 ∂μ := by
        rw [integral_add (integrable_const 1) hS.integrable_sq, integral_const, smul_eq_mul,
          mul_one, integral_sq_sum_range_of_condExp_eq_zero hY hL2 hc t]
    _ ≤ μ.real Set.univ + ∑' s, ∫ ω, Y s ω ^ 2 ∂μ := by
        gcongr
        exact hsum.sum_le_tsum _ fun s _ ↦ integral_nonneg fun ω ↦ sq_nonneg _

end MeasureTheory

end TauCeti

namespace MeasureTheory

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Martingale transform by predictable events.** If `A k` is `ℱ k`-measurable for every `k`,
the sums `∑_{k < n} 1_{A k} (f_{k+1} - f_k)` of the increments of a martingale `f` over these
events form a martingale. The filtration only needs to be σ-finite, so the measure may be
infinite. -/
theorem Martingale.sum_indicator_sub [SigmaFiniteFiltration μ ℱ]
    {f : ℕ → Ω → E} (hf : Martingale f ℱ μ) {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[ℱ k] (A k)) :
    Martingale (fun n ω ↦ ∑ k ∈ range n, (A k).indicator (f (k + 1) - f k) ω) ℱ μ :=
  TauCeti.MeasureTheory.martingale_sum_range
    (fun k ↦ hf.stronglyAdapted.stronglyMeasurable_indicator_sub k.le_succ (hA k))
    (fun k ↦ ((hf.integrable _).sub (hf.integrable _)).indicator (ℱ.le k _ (hA k)))
    fun k ↦ (hf.condExp_indicator_sub k.le_succ (hA k) k).trans (.of_eq (by simp))

/-- **Transforms by deterministic operators are syntheses.** For a martingale `g` and continuous
linear maps `φ k`, the transform `∑_{k < N} φ_{k + 1} (g_{k + 1} - g_k)` is almost everywhere the
synthesis `∑_{k < N} (E_{k + 1} - E_k) v_{k + 1}` of the conditional differences of the functions
`v_{k + 1} = φ_{k + 1} ∘ g_N` read from the terminal value. -/
theorem Martingale.sum_map_sub_ae_eq_sum_condExp_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℕ → Ω → E} (hg : Martingale g ℱ μ)
    (φ : ℕ → E →L[ℝ] F) (N : ℕ) :
    (fun ω ↦ ∑ k ∈ range N, φ (k + 1) (g (k + 1) ω - g k ω)) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ range N, (μ[φ (k + 1) ∘ g N | ℱ (k + 1)] ω - μ[φ (k + 1) ∘ g N | ℱ k] ω) := by
  -- Each `φ i ∘ g` is a martingale, whose conditional differences are its jumps.
  filter_upwards [ae_all_iff.2 fun i ↦ ((φ i).martingale_comp hg).ae_condDiff_eq_jumpDiff (n := N)]
    with ω hω
  refine sum_congr rfl fun k hk ↦ ?_
  have h := hω (k + 1) (k + 1) (mem_range.1 hk)
  rw [TauCeti.condDiff_succ, TauCeti.jumpDiff_succ] at h
  rw [map_sub]
  exact h.symm

end MeasureTheory
