/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import TauCeti.MeasureTheory.OuterMeasure.FastSubsequence
import TauCeti.Topology.Instances.ENNReal

/-!
# Almost everywhere convergent subsequences of functions with values in `[0, ∞]`

The map `x ↦ (1 + x)⁻¹` is a decreasing homeomorphism from `[0, ∞]` to `[0, 1]`, so
`|(1 + x)⁻¹ - (1 + y)⁻¹|` is a bounded distance on `[0, ∞]` which defines its topology. If a
sequence of almost everywhere measurable functions `X n` with values in `[0, ∞]` is Cauchy in mean
of order `p` for this distance, then a subsequence of `X n` converges in `[0, ∞]` almost everywhere.
The limit may be infinite, and no integrability of the functions `X n` is assumed.

For a finite measure `μ` and positive finite functions, this applies if the integrals of all the
ratios `X j / X k` are at most the mass of `μ`, possibly with weights which tend to `1`: since
`x / y + y / x` is at least `2`, with equality only for `x = y`, the functions are then close to
each other.

## Main results

* `TauCeti.MeasureTheory.exists_strictMono_ae_exists_tendsto_of_tendsto_lintegral`: the
  almost everywhere convergent subsequence.
* `TauCeti.MeasureTheory.exists_strictMono_ae_exists_tendsto_of_lintegral_div_mul_le`: the criterion
  with the integrals of weighted ratios.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Let `X n` be almost everywhere measurable functions with values in `[0, ∞]`. If the integral of
`|(1 + X n)⁻¹ - (1 + X m)⁻¹| ^ p` tends to `0` as `n, m → ∞`, for some natural number `p`, then a
subsequence of `X` converges almost everywhere in `[0, ∞]`. The measure need not be finite. -/
theorem exists_strictMono_ae_exists_tendsto_of_tendsto_lintegral {X : ℕ → α → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (X n) μ) {p : ℕ}
    (h : Tendsto (fun q : ℕ × ℕ ↦
      ∫⁻ a, ‖(1 + X q.1 a)⁻¹.toReal - (1 + X q.2 a)⁻¹.toReal‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂μ, ∃ l, Tendsto (fun n ↦ X (φ n) a) atTop (𝓝 l) := by
  let f (n : ℕ) (a : α) : ℝ := (1 + X n a)⁻¹.toReal
  -- the sequence `f` is Cauchy in measure, by Markov's inequality
  have h_meas (ε : ℝ≥0∞) (hε : ε ≠ 0) :
      Tendsto (fun q : ℕ × ℕ ↦ μ {a | ε ≤ ‖f q.1 a - f q.2 a‖ₑ}) atTop (𝓝 0) := by
    obtain rfl | hε_top := eq_or_ne ε ∞
    · simp
    have h_div := ENNReal.Tendsto.div_const h (.inr (pow_ne_zero p hε))
    rw [ENNReal.zero_div] at h_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_div (fun _ ↦ zero_le)
      fun q ↦ ?_
    calc μ {a | ε ≤ ‖f q.1 a - f q.2 a‖ₑ} ≤ μ {a | ε ^ p ≤ ‖f q.1 a - f q.2 a‖ₑ ^ p} :=
          measure_mono (ofPred_subset_ofPred.2 fun a ha ↦ pow_le_pow_left₀ zero_le ha p)
      _ ≤ _ := meas_ge_le_lintegral_div (by fun_prop) (pow_ne_zero p hε) (ENNReal.pow_ne_top hε_top)
  -- so the increments of `f` along a subsequence are summable almost everywhere
  obtain ⟨φ, hφ, h_sum⟩ := exists_strictMono_ae_forall_tsum_ne_top (κ := Unit) (μ := μ)
    (Q := fun _ _ n m a ↦ ‖f n a - f m a‖ₑ) (by simp) fun _ _ ↦ h_meas
  refine ⟨φ, hφ, h_sum.mono fun a ha ↦ ?_⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_edist_le_of_tsum_ne_top (f := fun n ↦ f (φ n) a) _
      (fun n ↦ by rw [edist_comm, eDist_eq_eNorm_sub]) (ha ())
  refine ⟨(ENNReal.ofReal g)⁻¹ - 1, ?_⟩
  have h_eq (n : ℕ) : X (φ n) a = (ENNReal.ofReal (f (φ n) a))⁻¹ - 1 := by
    rw [ENNReal.ofReal_toReal (by simp), inv_inv, ENNReal.add_sub_cancel_left (by simp)]
  simp_rw [h_eq]
  exact ENNReal.Tendsto.sub (ENNReal.tendsto_ofReal hg).inv tendsto_const_nhds (.inr (by simp))

/-- Let `μ` be a finite measure, `X n` almost everywhere measurable functions which are positive and
finite almost everywhere, and `a n` almost everywhere measurable weights with values in `[0, 1]`
which tend to `1` almost everywhere. If `∫⁻ X j / X k * a k ∂μ` is at most the mass of `μ` for all
`j` and `k`, then a subsequence of `X` converges almost everywhere in `[0, ∞]`. -/
theorem exists_strictMono_ae_exists_tendsto_of_lintegral_div_mul_le [IsFiniteMeasure μ]
    {X a : ℕ → α → ℝ≥0∞} (hX : ∀ k, AEMeasurable (X k) μ)
    (hX_ne : ∀ k, ∀ᵐ ω ∂μ, X k ω ≠ 0 ∧ X k ω ≠ ∞) (ha : ∀ k, AEMeasurable (a k) μ)
    (ha_one : ∀ k, ∀ᵐ ω ∂μ, a k ω ≤ 1)
    (ha_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ a k ω) atTop (𝓝 1))
    (h_le : ∀ j k, ∫⁻ ω, X j ω / X k ω * a k ω ∂μ ≤ μ univ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ X (φ n) ω) atTop (𝓝 l) := by
  have hb : Tendsto (fun k ↦ ∫⁻ ω, 3 * (1 - a k ω) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun k ω ↦ 3 * (1 - a k ω)) (f := fun _ ↦ 0) (fun _ ↦ 3)
      (fun k ↦ ((ha k).const_sub 1).const_mul 3)
      (fun k ↦ ae_of_all _ fun ω ↦ mul_le_of_le_one_right' tsub_le_self) (by simp; finiteness)
      (ha_lim.mono fun ω hω ↦ by
        simpa using ENNReal.Tendsto.const_mul (a := 3)
          (ENNReal.Tendsto.sub tendsto_const_nhds hω (Or.inl ENNReal.one_ne_top))
          (Or.inr ENNReal.ofNat_ne_top))
    simpa using this
  refine exists_strictMono_ae_exists_tendsto_of_tendsto_lintegral (p := 2) hX
    (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸
      ENNReal.tendsto_prod_nhds_zero_of_le_add hb hb (.of_forall fun ⟨j, k⟩ ↦ ?_))
  let d (ω : α) : ℝ≥0∞ := ‖(1 + X j ω)⁻¹.toReal - (1 + X k ω)⁻¹.toReal‖ₑ ^ 2
  have h : 2 * μ univ + ∫⁻ ω, d ω ∂μ ≤ 2 * μ univ +
      (∫⁻ ω, 3 * (1 - a j ω) ∂μ + ∫⁻ ω, 3 * (1 - a k ω) ∂μ) := by
    calc 2 * μ univ + ∫⁻ ω, d ω ∂μ
        = ∫⁻ ω, 2 + d ω ∂μ := by rw [lintegral_add_left measurable_const, lintegral_const]
      _ ≤ ∫⁻ ω, X k ω / X j ω * a j ω + X j ω / X k ω * a k ω +
            (3 * (1 - a j ω) + 3 * (1 - a k ω)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hX_ne j, hX_ne k, ha_one j, ha_one k] with ω hj hk haj hak
          exact ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le hj.1 hj.2 hk.1 hk.2 haj hak
      _ = ∫⁻ ω, X k ω / X j ω * a j ω ∂μ + ∫⁻ ω, X j ω / X k ω * a k ω ∂μ +
            (∫⁻ ω, 3 * (1 - a j ω) ∂μ + ∫⁻ ω, 3 * (1 - a k ω) ∂μ) := by
          rw [lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop),
            lintegral_add_left' (by fun_prop)]
      _ ≤ _ := by
          rw [two_mul]
          gcongr <;> exact h_le _ _
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 h

end TauCeti.MeasureTheory
