/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Cauchy
import TauCeti.MeasureTheory.Integral.Lebesgue.Div
import TauCeti.Topology.Instances.ENNReal

/-!
# Almost everywhere convergent subsequences of functions with values in `[0, ∞]`

The map `x ↦ (1 + x)⁻¹` is a decreasing homeomorphism from `[0, ∞]` to `[0, 1]`, so
`|(1 + x)⁻¹ - (1 + y)⁻¹|` is a bounded distance on `[0, ∞]` which defines its topology. If a
sequence of functions `X n` with values in `[0, ∞]` is Cauchy in mean of order `p` for this
distance, then a subsequence of `X n` converges in `[0, ∞]` almost everywhere. The limit may be
infinite, and no integrability of the functions `X n` is assumed. Measurability is only needed for
the `p`-th powers of the distances between `X n` and `X m`, for large `n` and `m`.

For a finite measure `μ` and almost everywhere measurable functions which are positive and finite
almost everywhere, this applies if the integrals of all the weighted ratios `X j / X k * a k` are at
most the mass of `μ`, for almost everywhere measurable weights `a k` which tend to `1` almost
everywhere: since `x / y + y / x` is at least `2`, with equality only for `x = y`, the functions are
then close to each other.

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

/-- Let `X n` be functions with values in `[0, ∞]` such that `|(1 + X n)⁻¹ - (1 + X m)⁻¹| ^ p` is
almost everywhere measurable for large `n` and `m`, for some natural number `p`. If its integral
tends to `0` as `n, m → ∞`, then a subsequence of `X` converges almost everywhere in `[0, ∞]`. The
measure need not be finite. -/
theorem exists_strictMono_ae_exists_tendsto_of_tendsto_lintegral {X : ℕ → α → ℝ≥0∞} {p : ℕ}
    (hX : ∀ᶠ q : ℕ × ℕ in atTop,
      AEMeasurable (fun a ↦ ‖(1 + X q.1 a)⁻¹.toReal - (1 + X q.2 a)⁻¹.toReal‖ₑ ^ p) μ)
    (h : Tendsto (fun q : ℕ × ℕ ↦
      ∫⁻ a, ‖(1 + X q.1 a)⁻¹.toReal - (1 + X q.2 a)⁻¹.toReal‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂μ, ∃ l, Tendsto (fun n ↦ X (φ n) a) atTop (𝓝 l) := by
  let f (n : ℕ) (a : α) : ℝ := (1 + X n a)⁻¹.toReal
  -- the sequence `f` is Cauchy in measure, by Markov's inequality
  have h_meas (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun q : ℕ × ℕ ↦
      μ {a | ε ≤ edist (f q.1 a) (f q.2 a)}) (atTop ×ˢ atTop) (𝓝 0) := by
    rw [prod_atTop_atTop_eq]
    simp_rw [eDist_eq_eNorm_sub]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_ge_of_tendsto_lintegral hX h (ENNReal.pow_pos hε p))
      (fun _ ↦ zero_le) fun q ↦ ?_
    exact measure_mono (ofPred_subset_ofPred.2 fun a ha ↦ pow_le_pow_left₀ zero_le ha p)
  obtain ⟨φ, hφ, h_ae⟩ := exists_strictMono_ae_exists_tendsto_of_cauchy h_meas
  refine ⟨φ, hφ, h_ae.mono fun a ⟨g, hg⟩ ↦ ?_⟩
  -- invert the map `x ↦ (1 + x)⁻¹`
  refine ⟨(ENNReal.ofReal g)⁻¹ - 1, ?_⟩
  have h_eq (n : ℕ) : X (φ n) a = (ENNReal.ofReal (f (φ n) a))⁻¹ - 1 := by
    rw [ENNReal.ofReal_toReal (by simp), inv_inv, ENNReal.add_sub_cancel_left (by simp)]
  simp_rw [h_eq]
  exact ENNReal.Tendsto.sub (ENNReal.tendsto_ofReal hg).inv tendsto_const_nhds (.inr (by simp))

/-- Let `μ` be a finite measure, `X n` almost everywhere measurable functions which are positive and
finite almost everywhere, and `a n` almost everywhere measurable weights with values in `[0, ∞]`
which tend to `1` almost everywhere. If `∫⁻ X j / X k * a k ∂μ` is at most the mass of `μ` for all
`j` and `k`, then a subsequence of `X` converges almost everywhere in `[0, ∞]`. -/
theorem exists_strictMono_ae_exists_tendsto_of_lintegral_div_mul_le [IsFiniteMeasure μ]
    {X a : ℕ → α → ℝ≥0∞} (hX : ∀ k, AEMeasurable (X k) μ)
    (hX_ne : ∀ k, ∀ᵐ ω ∂μ, X k ω ≠ 0 ∧ X k ω ≠ ∞) (ha : ∀ k, AEMeasurable (a k) μ)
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
  refine exists_strictMono_ae_exists_tendsto_of_tendsto_lintegral (p := 2)
    (.of_forall fun q ↦ by have := hX q.1; have := hX q.2; fun_prop)
    (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸
      hb.prod_nhds_zero_of_le_add hb (.of_forall fun ⟨j, k⟩ ↦ ?_))
  exact (hX j).lintegral_sq_eNorm_toReal_inv_one_add_sub_le (hX k) (ha j) (ha k) (hX_ne j)
    (h_le k j) (h_le j k)

end TauCeti.MeasureTheory
