/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.LogNorm
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic

/-!
# Both alternatives of Hartogs' lemma: multiples of `log ‖x - a‖`

Hartogs' lemma
(`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`)
says that subharmonic functions `u k` on a connected open set, uniformly bounded above on each
compact subset, either tend to `-∞` uniformly on each compact subset, or have a subsequence
converging in `L¹_loc` to a subharmonic function `v` with `limsup_j u (φ j) x ≤ v x` at every
point. This file checks both alternatives on the multiples of the logarithm of the distance to a
point `a`, read with the value `-∞` at `a`:

`x ↦ c * log ‖x - a‖ₑ`, `c ≥ 0`.

In dimension at least two these functions are subharmonic on every set
(`TauCeti.eSubharmonicOn_mul_log_eNorm_sub`), and on the closed unit ball about `a` they are at
most `0` (`TauCeti.Examples.HartogsLogNorm.coe_mul_log_eNorm_sub_nonpos`), so Hartogs' lemma
applies to any sequence of them on the unit ball. More precisely, on the closed ball of radius
`ρ > 0` the supremum is `c * log ρ`, attained on the sphere
(`TauCeti.Examples.HartogsLogNorm.iSup_closedBall_coe_mul_log_eNorm_sub`).

* **The first alternative.** For `u k = k * log ‖x - a‖ₑ`, the supremum over the closed ball of
  radius `ρ < 1` is `k * log ρ`, which tends to `-∞`: the `u k` tend to `-∞` uniformly on each
  compact subset of the unit ball
  (`TauCeti.Examples.HartogsLogNorm.forall_eventually_natCast_mul_log_eNorm_sub_lt`).
* **The second alternative.** For `u k = k⁻¹ * log ‖x - a‖ₑ`, the real parts converge to `0` in
  `L¹_loc` (`TauCeti.Examples.HartogsLogNorm.tendsto_setLIntegral_inv_natCast_mul_log_eNorm_sub`),
  so the whole sequence, with `v = 0`, satisfies the second alternative on every set
  (`TauCeti.Examples.HartogsLogNorm.exists_eSubharmonicOn_inv_natCast_mul_log_eNorm_sub_tendsto`),
  and the first alternative fails on every set containing a point other than `a`
  (`TauCeti.Examples.HartogsLogNorm.not_forall_eventually_inv_natCast_mul_log_eNorm_sub_lt`).
  Off `a` the sequence tends to `0` pointwise, but `u k a = -∞` for every `k ≥ 1`, so
  `limsup_k u k a = -∞ < 0 = v a`
  (`TauCeti.Examples.HartogsLogNorm.limsup_inv_natCast_mul_log_eNorm_sub_self`): the `limsup`
  inequality of Hartogs' lemma can be strict, and convergence in `L¹_loc` does not give pointwise
  convergence.

The index `k = 0` gives the constant `0` in both families, since `0 * (-∞) = 0` in `EReal`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti.Examples.HartogsLogNorm

open MeasureTheory Metric Set Filter Topology

section Bounds

variable {E : Type*} [NormedAddCommGroup E] {a x : E} {c ρ : ℝ}

/-- On the sphere of radius `ρ > 0` about `a`, the function `c * log ‖x - a‖ₑ` is the constant
`c * log ρ`. -/
theorem coe_mul_log_eNorm_sub_of_mem_sphere (hρ : 0 < ρ) (hx : x ∈ sphere a ρ) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ = ((c * Real.log ρ : ℝ) : EReal) := by
  rw [← ofReal_norm, ← dist_eq_norm, mem_sphere.1 hx, ENNReal.log_ofReal_of_pos hρ,
    EReal.coe_mul]

/-- For `c ≥ 0`, on the closed ball of radius `ρ` about `a`, the function `c * log ‖x - a‖ₑ` is
at most `c * log ρ`. For `ρ = 0` the ball is `{a}`, where the function is `-∞` or, for `c = 0`,
`0 = c * log 0`. -/
theorem coe_mul_log_eNorm_sub_le (hc : 0 ≤ c) (hx : x ∈ closedBall a ρ) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ ((c * Real.log ρ : ℝ) : EReal) := by
  rcases (dist_nonneg.trans (mem_closedBall.1 hx)).eq_or_lt with rfl | hρ
  · rw [closedBall_zero, mem_singleton_iff] at hx
    rw [hx, sub_self, eNorm_zero, ENNReal.log_zero, Real.log_zero, mul_zero, EReal.coe_zero]
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · rw [EReal.coe_mul_bot_of_pos hc]
      exact bot_le
  have hle : ‖x - a‖ₑ ≤ ENNReal.ofReal ρ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_iff_norm.1 hx)
  calc (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ (c : EReal) * ENNReal.log (ENNReal.ofReal ρ) :=
        TauCeti.ENNReal.coe_mul_log_monotone ⟨c, hc⟩ hle
    _ = ((c * Real.log ρ : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hρ, EReal.coe_mul]

/-- For `c ≥ 0`, the function `c * log ‖x - a‖ₑ` is at most `0` on the closed unit ball about
`a`: the multiples of `log ‖x - a‖ₑ` are uniformly bounded above there. -/
theorem coe_mul_log_eNorm_sub_nonpos (hc : 0 ≤ c) (hx : x ∈ closedBall a 1) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ 0 := by
  simpa using coe_mul_log_eNorm_sub_le hc hx

/-- The real part of `c * log ‖x - a‖ₑ` is `c * log ‖x - a‖`, also at `x = a`, where both
vanish. -/
theorem toReal_coe_mul_log_eNorm_sub (c : ℝ) :
    ((c : EReal) * ENNReal.log ‖x - a‖ₑ).toReal = c * Real.log ‖x - a‖ := by
  rw [EReal.toReal_mul, EReal.toReal_coe, TauCeti.ENNReal.toReal_log, toReal_eNorm]

/-- **The supremum on a closed ball.** For `c ≥ 0` and `ρ > 0`, the supremum of
`c * log ‖x - a‖ₑ` over the closed ball of radius `ρ` about `a` is `c * log ρ`, attained on the
boundary sphere. -/
theorem iSup_closedBall_coe_mul_log_eNorm_sub [NormedSpace ℝ E] [Nontrivial E] (hc : 0 ≤ c)
    (hρ : 0 < ρ) :
    ⨆ x ∈ closedBall a ρ, (c : EReal) * ENNReal.log ‖x - a‖ₑ = ((c * Real.log ρ : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ coe_mul_log_eNorm_sub_le hc hx) ?_
  obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := a)).2 hρ.le
  rw [← coe_mul_log_eNorm_sub_of_mem_sphere hρ hy]
  exact le_iSup₂_of_le y (sphere_subset_closedBall hy) le_rfl

/-- **The first alternative of Hartogs' lemma.** The functions `k * log ‖x - a‖ₑ` tend to `-∞`
uniformly on each compact subset of the open unit ball about `a`: on such a set they are at most
`k * log ρ` for some `ρ < 1`. -/
theorem forall_eventually_natCast_mul_log_eNorm_sub_lt :
    ∀ K ⊆ ball a 1, IsCompact K → ∀ M : ℝ,
      ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ((k : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ < M := by
  intro K hKU hK M
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ hx ↦ hx.elim
  -- `K` lies in a closed ball of radius `ρ ∈ (0, 1)`, on which `log ρ < 0`.
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  set ρ : ℝ := max (dist y a) (1 / 2)
  have hρ : 0 < ρ := lt_max_of_lt_right one_half_pos
  have hρ1 : ρ < 1 := max_lt (mem_ball.1 (hKU hyK)) one_half_lt_one
  have hKρ : K ⊆ closedBall a ρ := fun x hx ↦ (hy hx).trans (le_max_left _ _)
  have hlog : Real.log ρ < 0 := Real.log_neg hρ hρ1
  obtain ⟨N, hN⟩ := exists_nat_gt (M / Real.log ρ)
  filter_upwards [eventually_ge_atTop N] with k hk x hx
  refine (coe_mul_log_eNorm_sub_le k.cast_nonneg (hKρ hx)).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  calc (k : ℝ) * Real.log ρ ≤ N * Real.log ρ :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast hk) hlog.le
    _ < M := (div_lt_iff_of_neg hlog).1 hN

end Bounds

section InvNatCast

variable {E : Type*} [NormedAddCommGroup E] {a x : E}

/-- At the pole, `k⁻¹ * log ‖x - a‖ₑ` is `-∞` for every `k ≥ 1`. -/
theorem inv_natCast_mul_log_eNorm_sub_self {k : ℕ} (hk : k ≠ 0) :
    (((k : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖a - a‖ₑ = ⊥ := by
  rw [sub_self, eNorm_zero, ENNReal.log_zero,
    EReal.coe_mul_bot_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)))]

/-- Off the pole, `k⁻¹ * log ‖x - a‖ₑ` tends to `0`. -/
theorem tendsto_inv_natCast_mul_log_eNorm_sub (hx : x ≠ a) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ) atTop (𝓝 0) := by
  simp_rw [TauCeti.ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 hx), ← EReal.coe_mul,
    ← EReal.coe_zero]
  refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
    (Real.log ‖x - a‖)

/-- At the pole, the upper limit of `k⁻¹ * log ‖x - a‖ₑ` is `-∞`, although the sequence tends to
`0` at every other point and in `L¹_loc`. -/
theorem limsup_inv_natCast_mul_log_eNorm_sub_self :
    limsup (fun k : ℕ ↦ (((k : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖a - a‖ₑ) atTop = ⊥ := by
  rw [limsup_congr ((eventually_ne_atTop 0).mono fun k hk ↦
    inv_natCast_mul_log_eNorm_sub_self (a := a) hk), limsup_const]

/-- **The first alternative of Hartogs' lemma fails** for the functions `k⁻¹ * log ‖x - a‖ₑ` on
every set `U` containing a point `x ≠ a`: they do not tend to `-∞` uniformly on the compact set
`{x}`. -/
theorem not_forall_eventually_inv_natCast_mul_log_eNorm_sub_lt {U : Set E} (hxU : x ∈ U)
    (hx : x ≠ a) :
    ¬ ∀ K ⊆ U, IsCompact K → ∀ M : ℝ,
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ K, (((k : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖y - a‖ₑ < M := by
  intro h
  obtain ⟨k, hk, hk'⟩ := ((h {x} (singleton_subset_iff.2 hxU) isCompact_singleton (-1)).and
    ((tendsto_inv_natCast_mul_log_eNorm_sub hx).eventually
      (eventually_gt_nhds (by norm_num : ((-1 : ℝ) : EReal) < 0)))).exists
  exact (hk x rfl).not_gt hk'

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Convergence in `L¹_loc`.** The real parts of `k⁻¹ * log ‖x - a‖ₑ` tend to `0` in `L¹(K)`
for every compact set `K`: they are `k⁻¹` times the locally integrable function `log ‖x - a‖`. -/
theorem tendsto_setLIntegral_inv_natCast_mul_log_eNorm_sub (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun k : ℕ ↦
      ∫⁻ x in K, ‖((((k : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  have hint : IntegrableOn (fun x ↦ Real.log ‖x - a‖) K μ := by
    simp_rw [norm_sub_rev _ a]
    exact (TauCeti.locallyIntegrable_log_norm_sub a).integrableOn_isCompact hK
  simp_rw [toReal_coe_mul_log_eNorm_sub, eNorm_mul]
  simp_rw [lintegral_const_mul' _ _ eNorm_ne_top]
  have hinv : Tendsto (fun k : ℕ ↦ ‖(k : ℝ)⁻¹‖ₑ) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eNorm
  simpa using ENNReal.Tendsto.mul_const hinv (.inr hint.hasFiniteIntegral.ne)

end InvNatCast

section SecondAlternative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a : E}

/-- **The second alternative of Hartogs' lemma.** In positive dimension, on every set `U`, the
functions `k⁻¹ * log ‖x - a‖ₑ` satisfy the conclusion of the second alternative of Hartogs' lemma
along the whole sequence (`φ = id`), with limit `v = 0`: each term is finite off the null set
`{a}`, their real parts converge to `0` in `L¹(K)` for every compact `K ⊆ U`, and their upper limit
is at most `0` everywhere. At `a` that upper limit is `-∞`
(`TauCeti.Examples.HartogsLogNorm.limsup_inv_natCast_mul_log_eNorm_sub_self`). -/
theorem exists_eSubharmonicOn_inv_natCast_mul_log_eNorm_sub_tendsto [Nontrivial E] (U : Set E) :
    ∃ v : E → EReal, ESubharmonicOn v U ∧ (∀ᵐ x, x ∈ U → v x ≠ ⊥) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ j, ∀ᵐ x, x ∈ U → (((φ j : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ ≠ ⊥) ∧
        (∀ K ⊆ U, IsCompact K → Tendsto (fun j ↦
          ∫⁻ x in K, ‖((((φ j : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ).toReal - (v x).toReal‖ₑ)
            atTop (𝓝 0)) ∧
        ∀ x ∈ U,
          limsup (fun j ↦ (((φ j : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ) atTop ≤ v x := by
  refine ⟨fun _ ↦ 0, eSubharmonicOn_const EReal.zero_ne_top,
    Eventually.of_forall fun _ _ ↦ EReal.zero_ne_bot, id, strictMono_id, fun j ↦ ?_,
    fun K _ hK ↦ by simpa using tendsto_setLIntegral_inv_natCast_mul_log_eNorm_sub volume hK,
    fun x _ ↦ ?_⟩
  · -- Off the pole the function is real.
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) a)] with x hx _
    rw [TauCeti.ENNReal.log_enorm_of_ne_zero (sub_ne_zero.2 hx), ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  · rcases eq_or_ne x a with rfl | hx
    · exact (limsup_inv_natCast_mul_log_eNorm_sub_self (a := x)).le.trans bot_le
    · exact (tendsto_inv_natCast_mul_log_eNorm_sub hx).limsup_eq.le

end SecondAlternative

end TauCeti.Examples.HartogsLogNorm
