/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Almost everywhere convergence over a finite-dimensional `Lᵖ` space

If the scalar space `Lᵖ(μ)` is finite-dimensional, then almost everywhere convergence of
`Lᵖ` functions with values in any normed group implies convergence in the `Lᵖ` norm, for
`1 ≤ p ≤ ∞` (`TauCeti.tendsto_Lp_of_ae_tendsto_of_finiteDimensional`). No integrable majorant is
needed, and the values need not lie in a finite-dimensional space. The index filter only has to be
countably generated, so the result applies to unconditional sums over a countable index set as well
as to sequences.

The exponent `p = ∞` is the main case. There, convergence in norm is uniform convergence off a null
set, and finite dimension means that `μ` has no infinite sequence of pairwise disjoint measurable
sets of positive measure.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E]

/-- In a finite-dimensional scalar `Lᵖ` space, a sequence in the unit ball that tends to zero
almost everywhere tends to zero in norm. -/
private theorem tendsto_zero_of_ae_tendsto_zero_of_norm_le_one (𝕜 : Type*) [RCLike 𝕜]
    [FiniteDimensional 𝕜 (Lp 𝕜 p μ)] {v : ℕ → Lp 𝕜 p μ} (hv : ∀ n, ‖v n‖ ≤ 1)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ v n x) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  have : ProperSpace (Lp 𝕜 p μ) := FiniteDimensional.proper_rclike 𝕜 _
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  -- A norm limit along a subsequence is also an almost everywhere limit, so it is zero.
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded (x := v ∘ ns)
    (Metric.isBounded_closedBall (x := 0) (r := 1)) fun n ↦ by simpa using hv (ns n)
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have ha0 : a = 0 := Lp.ext <| by
    filter_upwards [hae, h, Lp.coeFn_zero 𝕜 p μ] with x hx h0 hz
    rw [hz]
    exact tendsto_nhds_unique hx (h0.comp (hns.comp (hφ.comp hψ).tendsto_atTop))
  exact ⟨φ, ha0 ▸ ha⟩

/-- A sequence in `Lᵖ(μ; E)` that tends to zero almost everywhere tends to zero in norm if the
scalar space `Lᵖ(μ)` is finite-dimensional. -/
private theorem tendsto_zero_of_ae_tendsto_zero (𝕜 : Type*) [RCLike 𝕜]
    [FiniteDimensional 𝕜 (Lp 𝕜 p μ)] {f : ℕ → Lp E p μ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  -- Pass to the scalar functions `‖f n‖`, scaled into the unit ball.
  let u (n : ℕ) : Lp 𝕜 p μ := (Lp.memLp (f n)).norm.ofReal.toLp _
  have hu (n : ℕ) : ∀ᵐ x ∂μ, ‖u n x‖ = ‖f n x‖ := by
    filter_upwards [((Lp.memLp (f n)).norm.ofReal (K := 𝕜)).coeFn_toLp] with x hx
    rw [hx, RCLike.norm_ofReal, abs_norm]
  have hun (n : ℕ) : ‖u n‖ = ‖f n‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le ((hu n).mono fun _ hx ↦ hx.le))
      (Lp.norm_le_norm_of_ae_le ((hu n).mono fun _ hx ↦ hx.ge))
  let c (n : ℕ) : ℝ := (max 1 ‖f n‖)⁻¹
  have hc0 (n : ℕ) : 0 ≤ c n := by positivity
  have hc1 (n : ℕ) : c n ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hnorm (n : ℕ) : ‖(c n : 𝕜) • u n‖ = c n * ‖f n‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hc0 n), hun]
  have hv : Tendsto (fun n ↦ (c n : 𝕜) • u n) atTop (𝓝 0) := by
    refine tendsto_zero_of_ae_tendsto_zero_of_norm_le_one 𝕜 (fun n ↦ ?_) ?_
    · rw [hnorm, inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _
    · filter_upwards [h, ae_all_iff.2 hu, ae_all_iff.2 fun n ↦ Lp.coeFn_smul (c n : 𝕜) (u n)]
        with x hx hux hsmul
      refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hx)
      rw [hsmul n, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hc0 n), hux n]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc1 n)
  -- Once the scaled norms are below one, no scaling takes place.
  have hv0 := tendsto_zero_iff_norm_tendsto_zero.1 hv
  refine tendsto_zero_iff_norm_tendsto_zero.2 (hv0.congr' ?_)
  filter_upwards [hv0.eventually_lt_const one_pos] with n hn
  rw [hnorm] at hn ⊢
  have hlt : ‖f n‖ < 1 := by
    by_contra! hge
    rw [show c n = ‖f n‖⁻¹ by simp only [c, max_eq_right hge],
      inv_mul_cancel₀ (one_pos.trans_le hge).ne'] at hn
    exact hn.false
  rw [show c n = 1 by simp only [c, max_eq_left hlt.le, inv_one], one_mul]

/-- **Almost everywhere convergence over a finite-dimensional `Lᵖ` space.** Let `1 ≤ p ≤ ∞` and
suppose that the scalar space `Lᵖ(μ)` is finite-dimensional. If functions `f i` in `Lᵖ(μ; E)`
converge almost everywhere to `g` in `Lᵖ(μ; E)` along a countably generated filter, then they
converge to `g` in the `Lᵖ` norm. -/
theorem tendsto_Lp_of_ae_tendsto_of_finiteDimensional (𝕜 : Type*) [RCLike 𝕜]
    [FiniteDimensional 𝕜 (Lp 𝕜 p μ)] {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Lp E p μ}
    {g : Lp E p μ} (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) : Tendsto f l (𝓝 g) := by
  refine tendsto_of_seq_tendsto fun ns hns ↦ ?_
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_ae_tendsto_zero 𝕜 ?_)
  filter_upwards [h, ae_all_iff.2 fun n ↦ Lp.coeFn_sub (f (ns n)) g] with x hx hsub
  simpa only [hsub, Pi.sub_apply, Function.comp_apply] using
    tendsto_sub_nhds_zero_iff.2 (hx.comp hns)

end TauCeti
