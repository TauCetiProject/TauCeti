/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.LogNorm
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The two alternatives of Hartogs' lemma for multiples of `log ‖x‖`

Hartogs' lemma says that subharmonic functions `u k` on a connected open set `Ω`, locally
uniformly bounded above, either tend to `-∞` locally uniformly on `Ω`, or have a subsequence
converging in `L¹_loc(Ω)` to a subharmonic function `u`, with `limsup u k x ≤ u x` at every point.
This file checks both alternatives on the multiples of the logarithm of the norm,
`TauCeti.Examples.LogNormMultiples.mulLogNorm c x = c * log ‖x‖`, equal to `-∞` at the origin
when `c > 0`, in a finite-dimensional real inner product space `E` of dimension at least two
(for instance the unit disc of `ℝ²`, or of `ℂ`). For `c ≥ 0` it is subharmonic on `E`
(`TauCeti.eSubharmonicOn_mul_log_eNorm_sub`), and it is at most `0` on the closed unit ball, so
any sequence of such functions is uniformly bounded above there.

* **The first alternative.** For `u k = k · log ‖x‖` the supremum over the closed ball of radius
  `ρ > 0` is `k log ρ`
  (`TauCeti.Examples.LogNormMultiples.isGreatest_image_mulLogNorm_closedBall`). It tends to `-∞`
  as `k → ∞` when `ρ < 1`, so `u k → -∞` uniformly on every compact subset of the unit ball
  (`TauCeti.Examples.LogNormMultiples.forall_eventually_mulLogNorm_natCast_lt`).
* **The second alternative.** For `u k = k⁻¹ · log ‖x‖` the real parts tend to `0` in
  `L¹(K)` for every compact `K`
  (`TauCeti.Examples.LogNormMultiples.tendsto_setLIntegral_eNorm_toReal_mulLogNorm_inv`), because
  `log ‖x‖` is locally integrable; the sequence does not tend to `-∞` locally uniformly on the
  unit ball (`TauCeti.Examples.LogNormMultiples.not_forall_eventually_mulLogNorm_inv_lt`). The
  limit `0` is subharmonic (`TauCeti.eSubharmonicOn_const`), and `u k x → 0` for every `x ≠ 0`
  (`TauCeti.Examples.LogNormMultiples.tendsto_mulLogNorm_inv_apply`), while `u k 0 = -∞` for
  every `k ≥ 1` (`TauCeti.Examples.LogNormMultiples.mulLogNorm_zero`): the inequality
  `limsup u k x ≤ u x` of Hartogs' lemma is an equality off the origin and strict at it.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti.Examples.LogNormMultiples

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The multiple `c * log ‖x‖` of the logarithm of the norm, as a function with values in
`[-∞, ∞]`; at the origin it is `c * (-∞)`, which is `-∞` for `c > 0`. -/
noncomputable def mulLogNorm (c : ℝ) (x : E) : EReal :=
  (c : EReal) * ENNReal.log ‖x‖ₑ

/-- Away from the origin, `mulLogNorm c x` is the real number `c * log ‖x‖`. -/
theorem mulLogNorm_of_ne_zero (c : ℝ) {x : E} (hx : x ≠ 0) :
    mulLogNorm c x = ((c * Real.log ‖x‖ : ℝ) : EReal) := by
  rw [mulLogNorm, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hx), EReal.coe_mul]

/-- For `c > 0`, `mulLogNorm c` is `-∞` at the origin. -/
@[simp]
theorem mulLogNorm_zero {c : ℝ} (hc : 0 < c) : mulLogNorm c (0 : E) = ⊥ := by
  rw [mulLogNorm, eNorm_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hc]

/-- The real part of `mulLogNorm c x` is `c * log ‖x‖` at every point, the origin included, where
both sides vanish (`Real.log 0 = 0`). -/
@[simp]
theorem toReal_mulLogNorm (c : ℝ) (x : E) :
    (mulLogNorm c x).toReal = c * Real.log ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulLogNorm, EReal.toReal_mul, eNorm_zero, ENNReal.log_zero, norm_zero, Real.log_zero,
      EReal.toReal_bot, mul_zero, mul_zero]
  · rw [mulLogNorm_of_ne_zero c hx, EReal.toReal_coe]

/-- For `c ≥ 0`, `mulLogNorm c` is at most `0` on the closed unit ball: the functions
`mulLogNorm c` are uniformly bounded above there. -/
theorem mulLogNorm_nonpos {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : ‖x‖ ≤ 1) : mulLogNorm c x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases hc.eq_or_lt with rfl | hc
    · simp [mulLogNorm]
    · simp [hc]
  · rw [mulLogNorm_of_ne_zero c hx0, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hc (Real.log_nonpos (norm_nonneg x) hx)

/-- For `c ≥ 0`, `mulLogNorm c` is at most `c * log ρ` on the closed ball of radius `ρ` about the
origin. -/
theorem mulLogNorm_le {c ρ : ℝ} (hc : 0 ≤ c) {x : E} (hx : ‖x‖ ≤ ρ) :
    mulLogNorm c x ≤ ((c * Real.log ρ : ℝ) : EReal) := by
  rcases (norm_nonneg x).trans hx |>.eq_or_lt with rfl | hρ
  · -- For `ρ = 0` the point is the origin, and `log 0 = 0`.
    rw [Real.log_zero, mul_zero, EReal.coe_zero]
    exact mulLogNorm_nonpos hc (hx.trans zero_le_one)
  rw [mulLogNorm, EReal.coe_mul, ← ENNReal.log_ofReal_of_pos hρ]
  refine mul_le_mul_of_nonneg_left (ENNReal.log_le_log ?_) (EReal.coe_nonneg.2 hc)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-! ### Subharmonicity -/

/-- For `c ≥ 0`, `mulLogNorm c` is subharmonic on every set, in dimension at least two. -/
theorem eSubharmonicOn_mulLogNorm [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c)
    {U : Set E} : ESubharmonicOn (mulLogNorm c) U :=
  (eSubharmonicOn_mul_log_eNorm_sub hE hc (0 : E)).congr fun x _ ↦ by simp [mulLogNorm]

/-! ### The first alternative: `k · log ‖x‖` -/

/-- For `c ≥ 0` and `ρ > 0`, the supremum of `mulLogNorm c` over the closed ball of radius `ρ`
about the origin is `c * log ρ`, attained on the sphere of radius `ρ`. -/
theorem isGreatest_image_mulLogNorm_closedBall [NormedSpace ℝ E] [Nontrivial E] {c ρ : ℝ}
    (hc : 0 ≤ c) (hρ : 0 < ρ) :
    IsGreatest (mulLogNorm c '' closedBall (0 : E) ρ) ((c * Real.log ρ : ℝ) : EReal) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq E hρ.le
    refine ⟨x, by simp [hx], ?_⟩
    rw [mulLogNorm_of_ne_zero c (norm_pos_iff.1 (hx ▸ hρ)), hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact mulLogNorm_le hc (mem_closedBall_zero_iff.1 hx)

/-- **The first alternative of Hartogs' lemma.** The functions `k · log ‖x‖` tend to `-∞`
uniformly on every compact subset of the unit ball. -/
theorem forall_eventually_mulLogNorm_natCast_lt [ProperSpace E] {K : Set E}
    (hK : IsCompact K) (hK1 : K ⊆ ball 0 1) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, mulLogNorm k x < M := by
  -- `K` lies in a ball of radius `ρ < 1`, on which `k · log ‖x‖ ≤ k log ρ → -∞`.
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hKρ⟩ := exists_pos_lt_subset_ball one_pos hK.isClosed hK1
  have hlog : Real.log ρ < 0 := Real.log_neg hρ hρ1
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log ρ) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hlog
  filter_upwards [hlim.eventually_lt_atBot M] with k hk x hx
  exact (mulLogNorm_le k.cast_nonneg (mem_ball_zero_iff.1 (hKρ hx)).le).trans_lt
    (EReal.coe_lt_coe_iff.2 hk)

/-! ### The second alternative: `k⁻¹ · log ‖x‖` -/

/-- Away from the origin, `k⁻¹ · log ‖x‖ → 0`. -/
theorem tendsto_mulLogNorm_inv_apply {x : E} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦ mulLogNorm (k : ℝ)⁻¹ x) atTop (𝓝 0) := by
  simp_rw [mulLogNorm_of_ne_zero _ hx]
  rw [← EReal.coe_zero, EReal.tendsto_coe, ← zero_mul (Real.log ‖x‖)]
  exact tendsto_inv_atTop_nhds_zero_nat.mul_const _

/-- The functions `k⁻¹ · log ‖x‖` do not tend to `-∞` locally uniformly on the unit ball: at a
point of norm `1 / 2` they all stay at least `log (1 / 2)`. -/
theorem not_forall_eventually_mulLogNorm_inv_lt [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∀ K ⊆ ball (0 : E) 1, IsCompact K → ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      mulLogNorm (k : ℝ)⁻¹ x < M := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by rw [hx]; norm_num)
  intro h
  obtain ⟨k, hk⟩ := (h {x} (singleton_subset_iff.2 (mem_ball_zero_iff.2 (by rw [hx]; norm_num)))
    isCompact_singleton (Real.log (1 / 2))).exists
  have hlt := hk x rfl
  rw [mulLogNorm_of_ne_zero _ hx0, hx, EReal.coe_lt_coe_iff] at hlt
  -- `k⁻¹ ≤ 1` and `log (1 / 2) < 0` give `log (1 / 2) ≤ k⁻¹ * log (1 / 2)`.
  have hlog : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hk1 : (k : ℝ)⁻¹ ≤ 1 := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  nlinarith [inv_nonneg.2 (k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- **The second alternative of Hartogs' lemma.** The real parts of the functions
`k⁻¹ · log ‖x‖` tend to `0` in `L¹(K)` for every compact set `K`, with respect to any additive
Haar measure. -/
theorem tendsto_setLIntegral_eNorm_toReal_mulLogNorm_inv [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) :
    Tendsto (fun k : ℕ ↦ ∫⁻ x in K, ‖(mulLogNorm (k : ℝ)⁻¹ x).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  -- The integrals are `‖k⁻¹‖ₑ` times the finite `L¹(K)` norm of `log ‖x‖`.
  have hint : ∫⁻ x in K, ‖Real.log ‖x‖‖ₑ ∂μ ≠ ⊤ :=
    (locallyIntegrable_log_norm.integrableOn_isCompact hK).2.ne
  simp_rw [toReal_mulLogNorm, eNorm_mul]
  simp_rw [lintegral_const_mul' _ _ eNorm_ne_top]
  have hinv : Tendsto (fun k : ℕ ↦ ‖(k : ℝ)⁻¹‖ₑ) atTop (𝓝 0) := by
    have h := (continuous_eNorm.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [eNorm_zero] at h
    exact h
  simpa using ENNReal.Tendsto.mul_const hinv (.inr hint)

end TauCeti.Examples.LogNormMultiples
