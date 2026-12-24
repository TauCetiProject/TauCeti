/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Restrict
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Identity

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
* `Euclidean.IsStationary.hasDensity_weight`: for a stationary varifold the density
  `Θᵏ(‖V‖, x)` exists and
  `ω_k Θᵏ(‖V‖, x) = ρ⁻ᵏ ‖V‖(B_ρ(x)) - ∫_{r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV`, by letting the inner
  radius of `Euclidean.IsStationary.monotonicity_identity` decrease to `0`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, §40.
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
  have hd : (weight V).HasDensity k x _ := Measure.hasDensity_iff.2 <| hL.congr fun ρ ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
      ENNReal.ofReal_one, one_mul]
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

end Euclidean
