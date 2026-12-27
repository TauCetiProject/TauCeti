/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Restrict
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Identity
import TauCeti.Topology.Instances.ENNReal

/-!
# Monotonicity of the mass ratio and densities of Euclidean varifolds

Let `V` be a `k`-varifold on an open set `W` of a finite-dimensional real inner product space `E`,
`x ∈ E` and `ρ₀ > 0` with `B_ρ₀(x) ⊆ W`. If the first variation of `V` is controlled by its weight
on the balls about `x`, `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then

`ρ ↦ e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))` is non-decreasing on `(0, ρ₀)`

(`Euclidean.monotoneOn_exp_mul_densityRatio`, stated with the density ratio
`‖V‖(B_ρ(x)) / (ω_k ρᵏ)`). This is the monotonicity formula of Allard in its inequality form,
without the term `∫ r^{-k-2} |P^⊥(y - x)|² dV` that the monotonicity identity adds. For a
stationary varifold the mass ratio itself is non-decreasing
(`Euclidean.IsStationary.monotoneOn_densityRatio`).

A non-decreasing function on `(0, ρ₀)` has a limit at `0⁺`, so the `k`-dimensional density
`Θ^k(‖V‖, x)` exists (`Euclidean.hasDensity_upperDensity`) and is finite, bounded by
`e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every `0 < ρ < ρ₀`
(`Euclidean.upperDensity_le_exp_mul_densityRatio`). In particular the density of a stationary
varifold exists and is finite at every point of `W`, and is bounded by every mass ratio
`‖V‖(B_ρ(x)) / (ω_k ρᵏ)` with `B_ρ₀(x) ⊆ W` and `0 < ρ < ρ₀`
(`Euclidean.IsStationary.upperDensity_le_densityRatio`).

The statement for the balls drops the nonnegative normal term from
`Euclidean.exp_mul_add_integral_le_of_firstVariationMass_le`.

The analogous statement for a smooth profile `φ` in place of the indicator of the ball is in
`TauCeti/Geometry/MeasureTheory/Varifold/Monotonicity/Profile.lean`.

Monotonicity also controls how the density varies. If `‖δV‖(B) ≤ Λ ‖V‖(B)` for every open ball
`B` inside an open set `U ⊆ W`, then the density is upper semicontinuous on `U`
(`Euclidean.limsup_upperDensity_le`), also along convergent sequences of varifolds satisfying such
a bound with a common `Λ` (`Euclidean.limsup_upperDensity_le_of_varifoldTendsto`). Hence, if the
density is at least `1` almost everywhere on `U`, as for integral varifolds, it is at least `1` at
every point `x` of the support of `‖V‖` in `U` (`Euclidean.one_le_upperDensity_of_mem_support`),
and `‖V‖(B_ρ(x)) ≥ e^{-Λρ} ω_k ρᵏ` for `0 < ρ < ρ₀` whenever `B_ρ₀(x) ⊆ U`
(`Euclidean.le_weight_ball_of_mem_support`).

## Main results

* `Euclidean.monotoneOn_exp_mul_densityRatio`: the monotonicity of `e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`.
* `Euclidean.hasDensity_upperDensity`, `Euclidean.upperDensity_lt_top`: the density of the weight
  exists and is finite at a point of `W` where `‖δV‖ ≤ Λ ‖V‖` on all small balls.
* `Euclidean.tendsto_ofReal_zpow_mul_firstVariationMass_ball`: at such a point
  `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0` as `ρ ↓ 0`.
* `Euclidean.IsStationary.hasDensity_upperDensity`: the density of a stationary varifold exists
  at every point of `W`.
* `Euclidean.IsStationary.upperDensity_le_densityRatio`: the density of a stationary varifold is
  at most each of its mass ratios on balls in `W`.
* `Euclidean.IsStationary.monotone_densityRatio`: for a varifold stationary in all of `E`, the mass
  ratio is non-decreasing on all of `ℝ`.
* `Euclidean.IsStationary.hasDensity_weight`: for a stationary varifold the density
  `Θᵏ(‖V‖, x)` exists and
  `ω_k Θᵏ(‖V‖, x) = ρ⁻ᵏ ‖V‖(B_ρ(x)) - ∫_{r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV`, by letting the inner
  radius of `Euclidean.IsStationary.monotonicity_identity` decrease to `0`.
* `Euclidean.limsup_upperDensity_le`, `Euclidean.upperSemicontinuousOn_upperDensity`: upper
  semicontinuity of the density where `‖δV‖ ≤ Λ ‖V‖` on balls (Simon, 17.8).
* `Euclidean.limsup_upperDensity_le_of_varifoldTendsto`: upper semicontinuity of the density under
  varifold convergence, with a uniform bound `‖δV_j‖ ≤ Λ ‖V_j‖` on balls.
* `Euclidean.le_weight_ball_of_le_upperDensity`: if `B_ρ₀(x) ⊆ W` and `‖δV‖ ≤ Λ ‖V‖` on the
  balls `B_t(x)`, `0 < t < ρ₀`, then `‖V‖(B_ρ(x)) ≥ e^{-Λρ} θ ω_k ρᵏ` for `0 < ρ < ρ₀` whenever
  `θ ≤ Θ^{*k}(‖V‖, x)`.
* `Euclidean.one_le_upperDensity_of_mem_support`, `Euclidean.le_weight_ball_of_mem_support`: if
  `‖δV‖ ≤ Λ ‖V‖` on the balls in an open set `U ⊆ W` and `Θ^{*k}(‖V‖, ·) ≥ 1` holds `‖V‖`-a.e.
  on `U`, then `Θ^{*k}(‖V‖, x) ≥ 1` on `spt ‖V‖ ∩ U`, and
  `‖V‖(B_ρ(x)) ≥ e^{-Λρ} ω_k ρᵏ` for `0 < ρ < ρ₀` whenever `B_ρ₀(x) ⊆ U` (Simon, 17.9).

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40. The semicontinuity of the
  density and the lower bounds of 17.8 and 17.9 are stated there for rectifiable varifolds with
  generalized mean curvature; the argument only uses monotonicity.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Real
open scoped Topology ENNReal NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {x : E} {ρ₀ : ℝ} {Λ : ℝ≥0}

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-! ### Passing to the density ratio -/

/-- **The monotonicity of the mass ratio, in real form**: the case of
`Euclidean.exp_mul_add_integral_le_of_firstVariationMass_le` in which the nonnegative normal term
is dropped. -/
private theorem monotoneOn_exp_mul_toReal_weight [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun s ↦ exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal))
      (Ioo 0 ρ₀) := fun _ ha _ hb hab ↦
  (le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)).trans
    (exp_mul_add_integral_le_of_firstVariationMass_le hV ha.1 hab
      ((closedBall_subset_ball hb.2).trans hW) fun t ht ↦
        hδ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)

/-- On the balls `B_t(x) ⊆ W`, the bound `‖δV‖ ≤ Λ ‖V‖` makes the restriction of `V` to `B_ρ₀(x)`
a varifold of locally bounded first variation. -/
private theorem hasLocallyBoundedFirstVariation_restrictOpens_ball [IsFiniteMeasureOnCompacts V]
    {W' : Opens E} (hW' : (W' : Set E) = ball x ρ₀) (h : W' ≤ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    HasLocallyBoundedFirstVariation (restrictOpens V h) := by
  have hW : ball x ρ₀ ⊆ W := hW' ▸ SetLike.coe_subset_coe.2 h
  rw [hasLocallyBoundedFirstVariation_iff]
  intro U _ _ hUW
  rw [hW'] at hUW
  obtain ⟨r, hr, hUr⟩ := exists_lt_subset_ball isClosed_closure hUW
  rcases le_or_gt ρ₀ 0 with hρ₀ | hρ₀
  · rw [subset_empty_iff.1 (subset_closure.trans (hUW.trans (ball_eq_empty.2 hρ₀).subset)),
      firstVariationMass_empty]
    exact ENNReal.zero_ne_top
  set t := max r (ρ₀ / 2)
  have ht : t ∈ Ioo 0 ρ₀ := ⟨lt_max_of_lt_right (half_pos hρ₀), max_lt hr (half_lt_self hρ₀)⟩
  rw [firstVariationMass_restrictOpens]
  refine ne_top_of_le_ne_top ?_ ((firstVariationMass_mono (inter_subset_left.trans
    (subset_closure.trans (hUr.trans (ball_subset_ball (le_max_left r _)))))).trans (hδ t ht))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (weight_ball_ne_top ((closedBall_subset_ball ht.2).trans hW))

/-- The density ratio of the weight at a radius `s > 0`, multiplied by `e^{Λs}`, in terms of the
real mass ratio, when the closed ball of radius `s` about `x` lies in `W`. -/
private theorem ofReal_exp_mul_densityRatio_eq [IsFiniteMeasureOnCompacts V] {s : ℝ} (hs : 0 < s)
    (hsW : closedBall x s ⊆ W) :
    ENNReal.ofReal (exp (Λ * s)) * (weight V).densityRatio k x s =
      ENNReal.ofReal (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal)) /
        TauCeti.unitBallVolume k := by
  -- Clear `toReal` and the negative power on the right.
  have hR : ENNReal.ofReal (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal)) =
      ENNReal.ofReal (exp (Λ * s)) * ((ENNReal.ofReal s ^ k)⁻¹ * weight V (ball x s)) := by
    rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (zpow_nonneg hs.le _),
      ENNReal.ofReal_toReal (weight_ball_ne_top hsW), zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hs k), ENNReal.ofReal_pow hs.le]
  -- Write both sides as products of inverses.
  rw [hR, Measure.densityRatio_eq_measure_ball_div]
  simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (TauCeti.unitBallVolume_ne_zero k))
    (Or.inl (TauCeti.unitBallVolume_ne_top k))]
  ring

/-! ### Monotonicity of the mass ratio -/

/-- **The monotonicity formula, inequality form** (Simon, *Lectures on Geometric Measure Theory*,
40.2). Let `V` be a varifold on `W`, finite on compact sets, `x ∈ E` and `B_ρ₀(x) ⊆ W`.
If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then
`ρ ↦ e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem monotoneOn_exp_mul_densityRatio [IsFiniteMeasureOnCompacts V] (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun ρ ↦ ENNReal.ofReal (exp (Λ * ρ)) * (weight V).densityRatio k x ρ)
      (Ioo 0 ρ₀) := by
  -- Work with the restriction of `V` to `B_ρ₀(x)`, which has locally bounded first variation.
  obtain ⟨W', hW'⟩ : ∃ W' : Opens E, (W' : Set E) = ball x ρ₀ := ⟨⟨_, isOpen_ball⟩, rfl⟩
  have h : W' ≤ W := SetLike.coe_subset_coe.1 (by rw [hW']; exact hW)
  have hw {t : ℝ} (ht : t ≤ ρ₀) : weight (restrictOpens V h) (ball x t) = weight V (ball x t) := by
    rw [weight_restrictOpens, Measure.restrict_apply measurableSet_ball, hW',
      inter_eq_left.2 (ball_subset_ball ht)]
  have hδ' (t : ℝ) (ht : t ∈ Ioo 0 ρ₀) :
      firstVariationMass (restrictOpens V h) (ball x t) ≤
        Λ * weight (restrictOpens V h) (ball x t) := by
    rw [firstVariationMass_restrictOpens, hw ht.2.le]
    exact (firstVariationMass_mono inter_subset_left).trans (hδ t ht)
  have hmono := monotoneOn_exp_mul_toReal_weight
    (hasLocallyBoundedFirstVariation_restrictOpens_ball hW' h hδ) hW'.symm.subset hδ'
  intro a ha b hb hab
  dsimp only
  rw [ofReal_exp_mul_densityRatio_eq ha.1 ((closedBall_subset_ball ha.2).trans hW),
    ofReal_exp_mul_densityRatio_eq hb.1 ((closedBall_subset_ball hb.2).trans hW)]
  refine ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _
  simpa only [hw ha.2.le, hw hb.2.le] using hmono ha hb hab

/-- **The density is bounded by the mass ratios.** If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for
`0 < t < ρ₀`, with `B_ρ₀(x) ⊆ W`, then `Θ^{*k}(‖V‖, x) ≤ e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every
`0 < ρ < ρ₀`. -/
theorem upperDensity_le_exp_mul_densityRatio [IsFiniteMeasureOnCompacts V] (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤ ENNReal.ofReal (exp (Λ * ρ)) * (weight V).densityRatio k x ρ := by
  rw [Measure.upperDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ.1] with σ hσ
  calc (weight V).densityRatio k x σ
      ≤ ENNReal.ofReal (exp (Λ * σ)) * (weight V).densityRatio k x σ :=
        le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
          (one_le_exp (mul_nonneg Λ.coe_nonneg hσ.1.le)))
    _ ≤ _ := monotoneOn_exp_mul_densityRatio hW hδ ⟨hσ.1, hσ.2.trans hρ.2⟩ hρ hσ.2.le

/-- Near a point `x ∈ W` at which `‖δV‖ ≤ Λ ‖V‖` on all small balls, the bound holds on the balls
of radius below some `ρ₀ > 0` with `B_ρ₀(x) ⊆ W`. -/
private theorem exists_pos_ball_subset_forall_firstVariationMass_le (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    ∃ ρ₀ > 0, ball x ρ₀ ⊆ W ∧
      ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t) := by
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hδ
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact ⟨min u ε, lt_min hu hε, (ball_subset_ball (min_le_right _ _)).trans hεW,
    fun t ht ↦ hut ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩

/-- **Existence of the density** (Simon, *Lectures on Geometric Measure Theory*, 40.5).
If `x ∈ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then the `k`-dimensional
density `Θ^k(‖V‖, x)` of the weight exists; it is finite by `Euclidean.upperDensity_lt_top`. -/
theorem hasDensity_upperDensity [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    (weight V).HasDensity k x ((weight V).upperDensity k x) := by
  obtain ⟨ρ₀, hρ₀, hW, hδ⟩ := exists_pos_ball_subset_forall_firstVariationMass_le hx hδ
  have hg := (monotoneOn_exp_mul_densityRatio (k := k) hW hδ).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.2 hρ₀) (OrderBot.bddBelow _)
  have hexp : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (exp (-(Λ * ρ)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun ρ : ℝ ↦ ENNReal.ofReal (exp (-(Λ * ρ))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL := ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero) hg (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hL
  have hd : (weight V).HasDensity k x _ := Measure.hasDensity_iff.2 <| hL.congr fun ρ ↦
    ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul _ _
  rwa [hd.upperDensity_eq]

/-- **Finiteness of the density.** If `x ∈ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small
`t > 0`, then `Θ^{*k}(‖V‖, x) < ∞`. -/
theorem upperDensity_lt_top [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    (weight V).upperDensity k x < ∞ := by
  obtain ⟨ρ₀, hρ₀, hW, hδ⟩ := exists_pos_ball_subset_forall_firstVariationMass_le hx hδ
  have hρ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨half_pos hρ₀, half_lt_self hρ₀⟩
  refine (upperDensity_le_exp_mul_densityRatio hW hδ hρ).trans_lt ?_
  rw [ofReal_exp_mul_densityRatio_eq hρ.1 ((closedBall_subset_ball hρ.2).trans hW)]
  exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (TauCeti.unitBallVolume_ne_zero k)

open TauCeti in
/-- The decay `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0` holds at every point of `W` near which the total first
variation is bounded by a multiple of the weight, as it is when the generalized mean curvature is
bounded and there is no boundary part. -/
theorem tendsto_ofReal_zpow_mul_firstVariationMass_ball [IsFiniteMeasureOnCompacts V]
    (hx : x ∈ W) (hδ : ∀ᶠ ρ in 𝓝[>] 0, firstVariationMass V (ball x ρ) ≤ Λ * weight V (ball x ρ)) :
    Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, hc'⟩ := exists_between (upperDensity_lt_top hx hδ)
  rw [Measure.upperDensity_def] at hc
  have hlim : Tendsto (fun ρ : ℝ ↦ Λ * (c * unitBallVolume k) * ENNReal.ofReal ρ) (𝓝[>] 0)
      (𝓝 0) := by
    have : Λ * (c * unitBallVolume k) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hc'.ne (unitBallVolume_ne_top k))
    simpa [Function.comp_def] using
      (((ENNReal.continuous_const_mul this).comp ENNReal.continuous_ofReal).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδ, eventually_lt_of_limsup_lt hc, self_mem_nhdsWithin] with ρ hρδ hρc
    (hρ : 0 < ρ)
  calc ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ)
      ≤ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) *
          (Λ * (c * (unitBallVolume k * ENNReal.ofReal ρ ^ k))) := by
        gcongr
        refine hρδ.trans ?_
        rw [← Measure.densityRatio_mul_unitBallVolume_mul_pow _ k x ρ]
        gcongr
    _ = Λ * (c * unitBallVolume k) *
          (ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * ENNReal.ofReal ρ ^ k) := by ring
    _ = Λ * (c * unitBallVolume k) * ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (zpow_nonneg hρ.le _), ← zpow_natCast,
          ← zpow_add₀ hρ.ne']
        simp

/-! ### Stationary varifolds -/

/-- **Monotonicity for stationary varifolds** (the case `Λ = 0` of Simon, *Lectures on Geometric
Measure Theory*, 40.2). If `V` is stationary in `W` and `B_ρ₀(x) ⊆ W`, then the mass ratio
`ρ ↦ ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem IsStationary.monotoneOn_densityRatio [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hW : ball x ρ₀ ⊆ W) : MonotoneOn ((weight V).densityRatio k x) (Ioo 0 ρ₀) := by
  simpa using monotoneOn_exp_mul_densityRatio (Λ := 0) hW fun t _ ↦ by
    simp [hV.firstVariationMass_eq_zero]

/-- **Monotonicity of the mass ratio in the large.** If `V` is stationary in all of `E`, the mass
ratio `R ↦ ‖V‖(B_R(x)) / (ω_k Rᵏ)` is non-decreasing (it vanishes for `R ≤ 0`). -/
theorem IsStationary.monotone_densityRatio {V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V) (x : E) :
    Monotone ((weight V).densityRatio k x) := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [Measure.densityRatio_of_nonpos _ k x ha]
    exact zero_le
  exact hV.monotoneOn_densityRatio (ρ₀ := b + 1) (fun _ _ ↦ trivial)
    ⟨ha, by linarith⟩ ⟨ha.trans_le hab, by linarith⟩ hab

/-- **The density of a stationary varifold is bounded by its mass ratios.** If `V` is stationary
in `W` and `B_ρ₀(x) ⊆ W`, then `Θ^{*k}(‖V‖, x) ≤ ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every
`0 < ρ < ρ₀`. -/
theorem IsStationary.upperDensity_le_densityRatio [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hW : ball x ρ₀ ⊆ W) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤ (weight V).densityRatio k x ρ := by
  simpa using upperDensity_le_exp_mul_densityRatio (Λ := 0) hW (fun t _ ↦ by
    simp [hV.firstVariationMass_eq_zero]) hρ

/-- **The density of a stationary varifold exists** at every point of `W`. -/
theorem IsStationary.hasDensity_upperDensity [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hx : x ∈ W) : (weight V).HasDensity k x ((weight V).upperDensity k x) :=
  Euclidean.hasDensity_upperDensity (Λ := 0) hx (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

/-- **The density of a stationary varifold is finite** at every point of `W`. -/
theorem IsStationary.upperDensity_lt_top [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hx : x ∈ W) : (weight V).upperDensity k x < ∞ :=
  Euclidean.upperDensity_lt_top (Λ := 0) hx (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

/-! ### The density of a stationary varifold through the monotonicity identity -/

section

open TauCeti

variable {ρ : ℝ}

/-- **The density of a stationary varifold.** Let `V` be stationary in `W` and the closed ball of
radius `ρ > 0` about `x` in `W`. Then the density `Θᵏ(‖V‖, x)` exists, and

`ω_k Θᵏ(‖V‖, x) = ρ⁻ᵏ ‖V‖(B_ρ(x)) - ∫_{r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)`

(Simon, *Lectures on Geometric Measure Theory*, 40.3). -/
theorem IsStationary.hasDensity_weight [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) :
    (weight V).HasDensity k x (ENNReal.ofReal (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) -
      ∫ p in {p | ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
        ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V) / unitBallVolume k) := by
  have hlim := tendsto_setIntegral_zpow_mul_norm_sub_apply_sq
    (hV.integrableOn_zpow_mul_norm_sub_apply_sq hρW)
  have hlim' := ENNReal.tendsto_ofReal (hlim.const_sub
    (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)))
  rw [Measure.hasDensity_iff]
  refine (ENNReal.Tendsto.div_const hlim' (Or.inr (unitBallVolume_ne_zero k))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hρ] with s hs
  have hω : 0 < (unitBallVolume k).toReal :=
    ENNReal.toReal_pos (unitBallVolume_ne_zero k) (unitBallVolume_ne_top k)
  rw [← hV.monotonicity_identity hs.1 hs.2 hρW, sub_sub_cancel,
    ← ENNReal.ofReal_toReal (unitBallVolume_ne_top k), ← ENNReal.ofReal_div_of_pos hω,
    Measure.densityRatio_eq_ofReal k (weight_ball_ne_top
      ((closedBall_subset_closedBall hs.2).trans hρW)), zpow_neg, zpow_natCast]
  congr 1
  ring

end

/-! ### Upper semicontinuity of the density and the lower density bound -/

section Semicontinuity

open TauCeti

variable {U : Set E}

/-- If `‖δV‖ ≤ Λ ‖V‖` on the balls inside an open set `U`, then at each `x ∈ U` the bound holds
on all small balls about `x`. -/
private theorem eventually_firstVariationMass_ball_le (hU : IsOpen U)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t))
    (hx : x ∈ U) :
    ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht using
    hδ x t ((ball_subset_ball ht.2.le).trans hRU)

/-- At a point `x ∈ W` where `‖δV‖ ≤ Λ ‖V‖` on all small balls, `e^{Λs} ‖V‖(B_s(x)) / (ω_k sᵏ)`
tends to the density `Θ^k(‖V‖, x)` as `s ↓ 0`. -/
private theorem tendsto_exp_mul_densityRatio [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    Tendsto (fun s ↦ ENNReal.ofReal (exp (Λ * s)) * (weight V).densityRatio k x s) (𝓝[>] 0)
      (𝓝 ((weight V).upperDensity k x)) := by
  have hexp : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (exp (Λ * s))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (exp (Λ * s)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero)
    (Measure.hasDensity_iff.1 (hasDensity_upperDensity hx hδ)) (Or.inr ENNReal.one_ne_top)

/-- Let `x ∈ W` with `‖δV‖ ≤ Λ ‖V‖` on all small balls about `x`. If, for every `t ∈ (0, 1)`,
`L ≤ t⁻ᵐ e^{Λs} ‖V‖(B_s(x)) / (ω_k sᵏ)` for all small `s > 0`, then `L ≤ Θ^{*k}(‖V‖, x)`. -/
private theorem le_upperDensity_of_forall [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    {L : ℝ≥0∞} {m : ℕ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ s in 𝓝[>] 0, L ≤
      ENNReal.ofReal ((t ^ m)⁻¹) * (ENNReal.ofReal (exp (Λ * s)) * (weight V).densityRatio k x s)) :
    L ≤ (weight V).upperDensity k x := by
  -- First let `s ↓ 0` for a fixed `t`, then let `t ↑ 1`.
  have hL (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      L ≤ ENNReal.ofReal ((t ^ m)⁻¹) * (weight V).upperDensity k x :=
    ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_exp_mul_densityRatio hx hδ)
      (Or.inr ENNReal.ofReal_ne_top)) (h t ht)
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul m fun c hc ↦ ?_
  have hc0 : 0 < c := one_pos.trans hc
  simpa only [inv_pow, inv_inv, ENNReal.ofReal_pow hc0.le] using
    hL c⁻¹ ⟨inv_pos.2 hc0, inv_lt_one_of_one_lt₀ hc⟩

/-- Let `U ⊆ W` with `‖δV‖(B) ≤ Λ ‖V‖(B)` for every open ball `B ⊆ U`, and let `B_R(x) ⊆ U`,
`t ∈ (0, 1)` and `0 < s < R / 2`. At a point `y` with
`|y - x| < t (1 - t) s`, the density is at most `e^{Λs} ‖V‖(K) / (ω_k (t² s)ᵏ)`, where `K` is the
closed ball of radius `ts` about `x`. -/
private theorem upperDensity_le_exp_mul_weight_closedBall_div [IsFiniteMeasureOnCompacts V]
    (hUW : U ⊆ W)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t))
    {R t s : ℝ} {y : E} (hRU : ball x R ⊆ U) (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 (R / 2))
    (hy : dist y x < t * (1 - t) * s) :
    (weight V).upperDensity k y ≤ ENNReal.ofReal (exp (Λ * s)) *
      (weight V (closedBall x (t * s)) / (unitBallVolume k * ENNReal.ofReal (t * t * s) ^ k)) := by
  have h₁ : t * s < s := mul_lt_of_lt_one_left hs.1 ht.2
  have h₂ : t * t * s < t * s := by
    simpa only [mul_assoc] using mul_lt_of_lt_one_left (mul_pos ht.1 hs.1) ht.2
  have hy' : dist y x < t * s - t * t * s := hy.trans_eq (by ring)
  have htts : t * t * s ∈ Ioo 0 (R / 2) :=
    ⟨mul_pos (mul_pos ht.1 ht.1) hs.1, by linarith [hs.2]⟩
  have hyR : ball y (R / 2) ⊆ U :=
    (ball_subset_ball' (by linarith [hs.2, htts.1, hy'])).trans hRU
  have hyK : ball y (t * t * s) ⊆ closedBall x (t * s) :=
    (ball_subset_ball' (by linarith [hy'])).trans ball_subset_closedBall
  calc (weight V).upperDensity k y
      ≤ ENNReal.ofReal (exp (Λ * (t * t * s))) * (weight V).densityRatio k y (t * t * s) :=
        upperDensity_le_exp_mul_densityRatio (hyR.trans hUW)
          (fun r hr ↦ hδ y r ((ball_subset_ball hr.2.le).trans hyR)) htts
    _ ≤ _ := by
        rw [Measure.densityRatio_eq_measure_ball_div]
        gcongr
        linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For `t ∈ (0, 1)` and `s > 0`, the mass of the closed ball of radius `ts` about `x`, divided by
`ω_k (t² s)ᵏ`, is at most `t⁻²ᵏ` times the density ratio of `μ` at `x` and radius `s`. -/
private theorem measure_closedBall_div_le (μ : Measure E) (k : ℕ) (x : E) {t s : ℝ}
    (ht : t ∈ Ioo 0 1) (hs : 0 < s) :
    μ (closedBall x (t * s)) / (unitBallVolume k * ENNReal.ofReal (t * t * s) ^ k) ≤
      ENNReal.ofReal ((t ^ (2 * k))⁻¹) * μ.densityRatio k x s := by
  have h := Measure.measure_div_le_ofReal_div_pow_mul_densityRatio μ k
    ((closedBall_subset_ball (x := x) (mul_lt_of_lt_one_left hs ht.2)).trans_eq eball_ofReal.symm)
    (mul_pos (mul_pos ht.1 ht.1) hs)
  rw [div_mul_cancel_right₀ hs.ne', inv_pow] at h
  rwa [pow_mul, sq]

/-- **Upper semicontinuity of the density** (Simon, *Lectures on Geometric Measure Theory*, 17.8,
for rectifiable varifolds). Let `U ⊆ W` be open, with `‖δV‖(B) ≤ Λ ‖V‖(B)` for every open ball
`B ⊆ U`. Then `lim sup_{y → x} Θ^k(‖V‖, y) ≤ Θ^k(‖V‖, x)` at every `x ∈ U`. The density exists
and is finite at every point of `U`, by `Euclidean.hasDensity_upperDensity` and
`Euclidean.upperDensity_lt_top`. -/
theorem limsup_upperDensity_le [IsFiniteMeasureOnCompacts V] (hU : IsOpen U) (hUW : U ⊆ W)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t))
    (hx : x ∈ U) :
    limsup (fun y ↦ (weight V).upperDensity k y) (𝓝 x) ≤ (weight V).upperDensity k x := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  refine le_upperDensity_of_forall (m := 2 * k) (hUW hx)
    (eventually_firstVariationMass_ball_le hU hδ hx) fun t ht ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with s hs
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [ball_mem_nhds x (mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) hs.1)] with y hy
  refine (upperDensity_le_exp_mul_weight_closedBall_div hUW hδ hRU ht hs hy).trans ?_
  rw [mul_left_comm]
  gcongr
  exact measure_closedBall_div_le _ k x ht hs.1

/-- **Upper semicontinuity of the density**, in the language of semicontinuous functions: if
`‖δV‖(B) ≤ Λ ‖V‖(B)` for every open ball `B` inside an open set `U ⊆ W`, then `Θ^k(‖V‖, ·)` is
upper semicontinuous on `U`. -/
theorem upperSemicontinuousOn_upperDensity [IsFiniteMeasureOnCompacts V] (hU : IsOpen U)
    (hUW : U ⊆ W)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t)) :
    UpperSemicontinuousOn (fun y ↦ (weight V).upperDensity k y) U :=
  upperSemicontinuousOn_iff_limsup_le.2 fun _ hx ↦
    (limsup_le_limsup_of_le nhdsWithin_le_nhds).trans (limsup_upperDensity_le hU hUW hδ hx)

/-- **Upper semicontinuity of the density under varifold convergence.** Let `V_j → V` as
varifolds, `U ⊆ W` open, and `‖δV_j‖(B) ≤ Λ ‖V_j‖(B)` for every `j` and every open ball `B ⊆ U`.
If `x_j → x ∈ U`, then `lim sup_j Θ^k(‖V_j‖, x_j) ≤ Θ^k(‖V‖, x)`. The limit satisfies the same
bound on balls, by `Euclidean.firstVariationMass_ball_le_of_varifoldTendsto`. -/
theorem limsup_upperDensity_le_of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    [IsFiniteMeasureOnCompacts V₀] (h : VarifoldTendsto V V₀) (hU : IsOpen U) (hUW : U ⊆ W)
    (hδ : ∀ j y t, ball y t ⊆ U →
      firstVariationMass (V j) (ball y t) ≤ Λ * weight (V j) (ball y t))
    {xs : ℕ → E} (hxs : Tendsto xs atTop (𝓝 x)) (hx : x ∈ U) :
    limsup (fun j ↦ (weight (V j)).upperDensity k (xs j)) atTop ≤
      (weight V₀).upperDensity k x := by
  have hδ₀ (y : E) (t : ℝ) (hyt : ball y t ⊆ U) :
      firstVariationMass V₀ (ball y t) ≤ Λ * weight V₀ (ball y t) :=
    firstVariationMass_ball_le_of_varifoldTendsto h (hyt.trans hUW) fun j s hs ↦
      hδ j y s ((ball_subset_ball hs.2.le).trans hyt)
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  refine le_upperDensity_of_forall (m := 2 * k) (hUW hx)
    (eventually_firstVariationMass_ball_le hU hδ₀ hx) fun t ht ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with s hs
  -- Compare the densities at `x_j` with the masses of the closed ball `K` of radius `ts` about
  -- `x`, which is compact, so that the weights are upper semicontinuous on it.
  set K := closedBall x (t * s)
  have hKW : K ⊆ W := (closedBall_subset_ball (by nlinarith [ht.2, hs.1, hs.2] : t * s < R)).trans
    (hRU.trans hUW)
  set D := unitBallVolume k * ENNReal.ofReal (t * t * s) ^ k
  set C := ENNReal.ofReal (exp (Λ * s)) * D⁻¹
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2
    (unitBallVolume_mul_ofReal_pow_ne_zero k (mul_pos (mul_pos ht.1 ht.1) hs.1)))
  calc limsup (fun j ↦ (weight (V j)).upperDensity k (xs j)) atTop
      ≤ limsup (fun j ↦ C * weight (V j) K) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [hxs.eventually (ball_mem_nhds x
          (mul_pos (mul_pos ht.1 (sub_pos.2 ht.2)) hs.1))] with j hj
        refine (upperDensity_le_exp_mul_weight_closedBall_div hUW (hδ j) hRU ht hs hj).trans_eq ?_
        rw [ENNReal.div_eq_inv_mul]
        ring
    _ = C * limsup (fun j ↦ weight (V j) K) atTop :=
        ENNReal.limsup_const_mul_of_ne_top hC
    _ ≤ C * weight V₀ K := by
        gcongr
        exact limsup_weight_le_of_varifoldTendsto h (isCompact_closedBall x _) hKW
    _ = ENNReal.ofReal (exp (Λ * s)) * (weight V₀ K / D) := by
        rw [ENNReal.div_eq_inv_mul]
        ring
    _ ≤ ENNReal.ofReal ((t ^ (2 * k))⁻¹) *
          (ENNReal.ofReal (exp (Λ * s)) * (weight V₀).densityRatio k x s) := by
        rw [mul_left_comm]
        gcongr
        exact measure_closedBall_div_le _ k x ht hs.1

/-- **The lower mass bound from a lower density bound.** Let `B_ρ₀(x) ⊆ W` with
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. If `θ ≤ Θ^{*k}(‖V‖, x)`, then
`‖V‖(B_ρ(x)) ≥ e^{-Λρ} θ ω_k ρᵏ` for every `0 < ρ < ρ₀`. -/
theorem le_weight_ball_of_le_upperDensity [IsFiniteMeasureOnCompacts V] (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    {θ : ℝ≥0∞} (hθ : θ ≤ (weight V).upperDensity k x) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    ENNReal.ofReal (exp (-(Λ * ρ))) * θ * (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤
      weight V (ball x ρ) := by
  have h := hθ.trans (upperDensity_le_exp_mul_densityRatio hW hδ hρ)
  rw [Measure.densityRatio_eq_measure_ball_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (unitBallVolume_mul_ofReal_pow_ne_zero k hρ.1))
      (Or.inl (unitBallVolume_mul_ofReal_pow_ne_top k ρ))] at h
  calc ENNReal.ofReal (exp (-(Λ * ρ))) * θ * (unitBallVolume k * ENNReal.ofReal ρ ^ k)
      = ENNReal.ofReal (exp (-(Λ * ρ))) * (θ * (unitBallVolume k * ENNReal.ofReal ρ ^ k)) :=
        mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (exp (-(Λ * ρ))) * (ENNReal.ofReal (exp (Λ * ρ)) * weight V (ball x ρ)) :=
        by gcongr
    _ = weight V (ball x ρ) := ENNReal.ofReal_exp_neg_mul_ofReal_exp_mul _ _

/-- **The density is at least `1` on the support** (Simon, *Lectures on Geometric Measure
Theory*, 17.9, for rectifiable varifolds). Let `U ⊆ W` be open, with `‖δV‖(B) ≤ Λ ‖V‖(B)` for
every open ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every `y ∈ U`. Then
`Θ^{*k}(‖V‖, x) ≥ 1` at every point `x` of `U` in the support of `‖V‖`. -/
theorem one_le_upperDensity_of_mem_support [IsFiniteMeasureOnCompacts V] (hU : IsOpen U)
    (hUW : U ⊆ W)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t))
    (h1 : ∀ᵐ y ∂weight V, y ∈ U → 1 ≤ (weight V).upperDensity k y)
    (hx : x ∈ (weight V).support) (hxU : x ∈ U) : 1 ≤ (weight V).upperDensity k x := by
  refine le_trans (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
    (limsup_upperDensity_le hU hUW hδ hxU)
  -- Every open neighbourhood `s` of `x` meets `U` in a set of positive weight, so it contains a
  -- point of `U` where the density is at least `1`.
  rw [(nhds_basis_opens x).frequently_iff]
  rintro s ⟨hxs, hs⟩
  have hpos : weight V (s ∩ U) ≠ 0 := ((Measure.mem_support_iff_forall x).1 hx _
    (inter_mem (hs.mem_nhds hxs) (hU.mem_nhds hxU))).ne'
  obtain ⟨y, hy, hy1⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae h1)
  exact ⟨y, hy.1, hy1 hy.2⟩

/-- **The lower mass bound on the support** (Simon, *Lectures on Geometric Measure Theory*,
17.9(1), for rectifiable varifolds). Let `U ⊆ W` be open, with `‖δV‖(B) ≤ Λ ‖V‖(B)` for every
open ball `B ⊆ U`, and `Θ^{*k}(‖V‖, y) ≥ 1` for `‖V‖`-almost every `y ∈ U`. If `x` is in the
support of `‖V‖` and `B_ρ₀(x) ⊆ U`, then `‖V‖(B_ρ(x)) ≥ e^{-Λρ} ω_k ρᵏ` for every `0 < ρ < ρ₀`. -/
theorem le_weight_ball_of_mem_support [IsFiniteMeasureOnCompacts V] (hU : IsOpen U)
    (hUW : U ⊆ W)
    (hδ : ∀ y t, ball y t ⊆ U → firstVariationMass V (ball y t) ≤ Λ * weight V (ball y t))
    (h1 : ∀ᵐ y ∂weight V, y ∈ U → 1 ≤ (weight V).upperDensity k y)
    (hx : x ∈ (weight V).support) (hρ₀ : ball x ρ₀ ⊆ U) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    ENNReal.ofReal (exp (-(Λ * ρ))) * (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤
      weight V (ball x ρ) := by
  have hxU : x ∈ U := hρ₀ (mem_ball_self (hρ.1.trans hρ.2))
  simpa using le_weight_ball_of_le_upperDensity (hρ₀.trans hUW)
    (fun t ht ↦ hδ x t ((ball_subset_ball ht.2.le).trans hρ₀))
    (one_le_upperDensity_of_mem_support hU hUW hδ h1 hx hxU) hρ

end Semicontinuity

end Euclidean
