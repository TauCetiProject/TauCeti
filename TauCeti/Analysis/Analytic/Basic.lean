/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Analytic.ConvergenceRadius

/-!
# Basic properties of formal power series on balls and at points

If `f` has the power series `∑ₖ pₖ` at `x`, then along the rays `t ↦ x + t • y` the Taylor
remainder of order `k` is of size `tᵏ`, and after division by `tᵏ` it converges to the term of
degree `k`:

`t⁻ᵏ • (f (x + t • y) - ∑_{j < k} pⱼ (t • y, …, t • y)) → pₖ (y, …, y)` as `t → 0`,

uniformly for `y` in a bounded set
(`HasFPowerSeriesAt.tendstoUniformlyOn_inv_pow_smul_sub_partialSum`).
The homogeneous terms of a power series are thereby recovered as limits of rescaled values of the
function, which lets properties of `f` that are stable under dilation, translation and uniform
limits pass to its Taylor terms.

This file also provides radius exhaustion: if `0 < r` and `f` admits a fixed formal multilinear
series `p` at `x` on every strictly smaller ball of positive radius `r' < r`, then `f` admits `p`
on the full ball `eball x r` (`TauCeti.hasFPowerSeriesWithinOnBall_of_forall_lt`,
`TauCeti.hasFPowerSeriesOnBall_of_forall_lt`). In one variable, over a densely normed field, a
series `∑ zⁿ • aₙ` that converges to `f (x + z)` at every point `z` of a ball about `0` is a power
series of `f` on that ball about `x`, with no separate hypothesis on its radius of convergence
(`TauCeti.hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum`).
-/

public section

open Filter Metric Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {p : FormalMultilinearSeries 𝕜 E F}
  {x : E}

namespace HasFPowerSeriesAt

/-- **The rescaled Taylor remainder tends to the next term.** If `f` has power series `p` at `x`,
then `t⁻ᵏ • (f (x + t • y) - p.partialSum k (t • y))` tends to `pₖ (y, …, y)` as `t → 0`,
uniformly for `y` in any bounded set. -/
theorem tendstoUniformlyOn_inv_pow_smul_sub_partialSum (hp : HasFPowerSeriesAt f p x) (k : ℕ)
    {s : Set E} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn
      (fun (t : 𝕜) (y : E) ↦ (t ^ k)⁻¹ • (f (x + t • y) - p.partialSum k (t • y)))
      (fun y ↦ p k fun _ ↦ y) (𝓝[≠] 0) s := by
  obtain ⟨R, -, hsR⟩ := hs.subset_closedBall_lt 0 0
  obtain ⟨C, hC, hO⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).exists_pos
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.1 hO.bound
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Choose `t` small enough that `t • y` stays in `ball 0 δ` and the error is below `ε`.
  have hevent : ∀ᶠ t : 𝕜 in 𝓝[≠] 0, ‖t‖ * R < δ ∧ ‖t‖ * (C * R ^ (k + 1)) < ε := by
    have h₁ : Tendsto (fun t : 𝕜 ↦ (‖t‖ * R, ‖t‖ * (C * R ^ (k + 1)))) (𝓝[≠] 0) (𝓝 (0, 0)) := by
      refine (Tendsto.prodMk_nhds ?_ ?_).mono_left nhdsWithin_le_nhds <;>
        simpa using tendsto_norm_zero.mul_const _
    exact h₁.eventually (prod_mem_nhds (Iio_mem_nhds hδ) (Iio_mem_nhds hε))
  filter_upwards [hevent, self_mem_nhdsWithin] with t ⟨htδ, htε⟩ (ht : t ≠ 0)
  intro y hy
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hsR hy)
  have hty : ‖t • y‖ < δ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hyR (norm_nonneg t)).trans_lt htδ
  have hrem := hbound (t • y) (mem_ball_zero_iff.2 hty)
  have htk : t ^ k ≠ 0 := pow_ne_zero _ ht
  -- The difference is `t⁻ᵏ` times the Taylor remainder of order `k + 1` at `t • y`.
  have hdiff : (t ^ k)⁻¹ • (f (x + t • y) - p.partialSum k (t • y)) - (p k fun _ ↦ y) =
      (t ^ k)⁻¹ • (f (x + t • y) - p.partialSum (k + 1) (t • y)) := by
    rw [p.partialSum_succ, p.apply_smul, sub_add_eq_sub_sub, smul_sub _ _ (t ^ k • _),
      inv_smul_smul₀ htk]
  rw [dist_comm, dist_eq_norm, hdiff, norm_smul, norm_inv, norm_pow]
  calc (‖t‖ ^ k)⁻¹ * ‖f (x + t • y) - p.partialSum (k + 1) (t • y)‖
      ≤ (‖t‖ ^ k)⁻¹ * (C * ‖t • y‖ ^ (k + 1)) := by
        gcongr
        simpa using hrem
    _ = ‖t‖ * (C * ‖y‖ ^ (k + 1)) := by
        rw [norm_smul, mul_pow]
        field_simp [norm_ne_zero_iff.2 ht]
        ring
    _ ≤ ‖t‖ * (C * R ^ (k + 1)) := by gcongr
    _ < ε := htε

end HasFPowerSeriesAt

namespace TauCeti

open scoped ENNReal NNReal

/-- If `0 < r` and `f` has power series `p` within `s` at `x` on every ball of positive radius
`r' < r`, then `f` has power series `p` within `s` at `x` on `eball x r`. -/
theorem hasFPowerSeriesWithinOnBall_of_forall_lt {s : Set E} {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ r' : ℝ≥0, 0 < r' → (r' : ℝ≥0∞) < r → HasFPowerSeriesWithinOnBall f p s x r') :
    HasFPowerSeriesWithinOnBall f p s x r where
  r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r' hr' hlt ↦ (h r' hr' hlt).r_le
  r_pos := hr
  hasSum {y} hys hy := by
    obtain ⟨r', hyr', hr'r⟩ :=
      ENNReal.lt_iff_exists_nnreal_btwn.1 (mem_eball_zero_iff.1 hy)
    have hr' : 0 < r' := ENNReal.coe_pos.1 (lt_of_le_of_lt bot_le hyr')
    exact (h r' hr' hr'r).hasSum hys (mem_eball_zero_iff.2 hyr')

/-- If `0 < r` and `f` has power series `p` at `x` on every ball of positive radius `r' < r`,
then `f` has power series `p` at `x` on `eball x r`. -/
theorem hasFPowerSeriesOnBall_of_forall_lt {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ r' : ℝ≥0, 0 < r' → (r' : ℝ≥0∞) < r → HasFPowerSeriesOnBall f p x r') :
    HasFPowerSeriesOnBall f p x r := by
  rw [← hasFPowerSeriesWithinOnBall_univ]
  exact hasFPowerSeriesWithinOnBall_of_forall_lt hr fun r' hr' hlt ↦
    (h r' hr' hlt).hasFPowerSeriesWithinOnBall

/-- Over a densely normed field, if `∑ zⁿ • aₙ` converges to `f (x + z)` for every `z` in the ball
of radius `R > 0` about `0`, then `f` has the power series with coefficients `aₙ` on the ball of
radius `R` about `x`: pointwise convergence on the ball already bounds the radius of convergence
from below by `R`. -/
theorem hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum {𝕜 E : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E} {x : 𝕜} {R : ℝ≥0∞}
    (hR : 0 < R) (h : ∀ z ∈ eball (0 : 𝕜) R, HasSum (fun n ↦ z ^ n • a n) (f (x + z))) :
    HasFPowerSeriesOnBall f (mkPiRingSeries 𝕜 a) x R where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
    obtain ⟨u, htu, huR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨z, htz, hzu⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 (ENNReal.coe_lt_coe.1 htu)
    have hz : z ∈ eball (0 : 𝕜) R := mem_eball_zero_iff.2 ((eNorm_lt_coe.2 hzu).trans huR)
    refine (ENNReal.coe_le_coe.2 htz.le).trans
      ((mkPiRingSeries 𝕜 a).le_radius_of_tendsto (l := 0) ?_)
    simpa only [norm_mkPiRingSeries, coe_nnNorm, norm_smul, norm_pow, mul_comm, norm_zero] using
      (h z hz).summable.tendsto_atTop_zero.norm
  r_pos := hR
  hasSum {z} hz := by simpa only [mkPiRingSeries_apply] using h z hz

end TauCeti
