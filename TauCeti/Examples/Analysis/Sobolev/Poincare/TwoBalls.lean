/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Components
public import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Algebra.Group.Indicator
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

/-!
# The Poincaré–Wirtinger inequality on two disjoint balls

Let `Ω = B(c₁, r₁) ∪ B(c₂, r₂)` be the union of two disjoint open balls in a finite-dimensional
real inner product space, with an additive Haar measure. This file works out, on this domain, how
the Poincaré–Wirtinger inequality `‖u - ⨍ u‖_{Lᵖ} ≤ C ‖∇u‖_{Lᵖ}` depends on connectedness.

* **Means on each ball.** Subtracting from `u ∈ W^{1,p}(Ω)` its mean on each ball separately,
  the inequality holds with the constant `2 ^ (n + 1) max r₁ r₂`, `n = dim E`, for every
  `1 ≤ p ≤ ∞` (`TauCeti.Examples.PoincareTwoBalls.exists_eqOn_setAverage_and_eLpNorm_value_sub_le`).
  This is the ball inequality `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball` on each
  ball, glued by `TauCeti.W1p.exists_eqOn_setAverage_and_eLpNorm_value_sub_le_of_pairwise_disjoint`.
* **No single mean.** For two balls of the same radius `r > 0`, the function `u` equal to `1` on
  `B(c₁, r)` and to `-1` on `B(c₂, r)` lies in `W^{1,p}(Ω)`, has vanishing weak gradient and mean
  `⨍_Ω u = 0`, since the balls have equal volumes, so that `‖u - ⨍_Ω u‖_{Lᵖ(Ω)} = μ(Ω) ^ (1 / p)`
  is positive while `‖∇u‖_{Lᵖ(Ω)} = 0`. Its deviation from its means on the two balls is `0`, so
  the componentwise inequality holds for it with the constant `0`
  (`TauCeti.Examples.PoincareTwoBalls.exists_gradient_eq_zero_and_eLpNorm_value_sub_setAverage_eq`).

So the inequality with a single mean over `Ω` fails on two disjoint balls, as it does on every
open set of finite measure that is not preconnected
(`TauCeti.W1p.not_exists_eLpNorm_value_sub_setAverage_le_of_not_isPreconnected`): connectedness
is needed for it, while the componentwise inequality holds with the constant of a single ball.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.1: the Poincaré–Wirtinger
  inequality on a connected domain.
-/

public section

noncomputable section

namespace TauCeti.Examples.PoincareTwoBalls

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E} {c₁ c₂ : E}

/-- **Poincaré–Wirtinger on two disjoint balls, with a mean on each ball.** If
`Ω = B(c₁, r₁) ∪ B(c₂, r₂)` with `r₁ + r₂ ≤ dist c₁ c₂`, then for every `u ∈ W^{1,p}(Ω)` the
function `m` equal to the mean of `u` over `B(c₁, r₁)` on that ball and to its mean over
`B(c₂, r₂)` on the other satisfies `‖u - m‖_{Lᵖ(Ω)} ≤ 2 ^ (n + 1) max r₁ r₂ ‖∇u‖_{Lᵖ(Ω)}`, with
`n = dim E`, for every `1 ≤ p ≤ ∞`. -/
theorem exists_eqOn_setAverage_and_eLpNorm_value_sub_le {r₁ r₂ : ℝ}
    (hΩ : (Ω : Set E) = ball c₁ r₁ ∪ ball c₂ r₂) (hr : r₁ + r₂ ≤ dist c₁ c₂)
    (u : W1p mu Ω p) :
    ∃ m : E → ℝ,
      EqOn m (fun _ => ⨍ y in ball c₁ r₁, W1p.value u y ∂mu) (ball c₁ r₁) ∧
      EqOn m (fun _ => ⨍ y in ball c₂ r₂, W1p.value u y ∂mu) (ball c₂ r₂) ∧
      eLpNorm (fun x => W1p.value u x - m x) p (mu.restrict Ω) ≤
        ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * max r₁ r₂) * ‖W1p.gradient u‖ₑ := by
  -- The two balls, as a cover of `Ω` indexed by `Bool`.
  let U : Bool → Opens E := fun b => cond b ⟨ball c₁ r₁, isOpen_ball⟩ ⟨ball c₂ r₂, isOpen_ball⟩
  have hU : (fun b => (U b : Set E)) = fun b => cond b (ball c₁ r₁) (ball c₂ r₂) := by
    funext b
    cases b <;> rfl
  have hd : Pairwise (Disjoint on fun b => (U b : Set E)) := by
    rw [hU, pairwise_disjoint_on_bool]
    exact ball_disjoint_ball hr
  have hcover : ⋃ b, (U b : Set E) = Ω := by
    rw [hΩ, union_eq_iUnion]
    exact congrArg iUnion hU
  refine (W1p.exists_eqOn_setAverage_and_eLpNorm_value_sub_le_of_pairwise_disjoint hd hcover
    (2 ^ (finrank ℝ E + 1) * max r₁ r₂).toNNReal (fun b v => ?_) u).imp
      fun m ⟨hm, hle⟩ => ⟨hm true, hm false, hle⟩
  -- On each ball, the Poincaré–Wirtinger inequality of the ball, with the larger radius.
  cases b
  · exact (W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball rfl v).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)) le_rfl)
  · exact (W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball rfl v).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)) le_rfl)

/-- **On two disjoint balls of equal radius, a single mean fails.** If `Ω = B(c₁, r) ∪ B(c₂, r)`
with `0 < r` and `2 r ≤ dist c₁ c₂`, the function `u ∈ W^{1,p}(Ω)` equal to `1` on `B(c₁, r)` and
to `-1` on `B(c₂, r)` has vanishing weak gradient and mean `0` over `Ω`, and
`‖u - ⨍_Ω u‖_{Lᵖ(Ω)} = μ(Ω) ^ (1 / p)`, which is positive. Subtracting instead its means on the
two balls leaves `0`, so for this `u` the componentwise inequality holds with the constant `0`. -/
theorem exists_gradient_eq_zero_and_eLpNorm_value_sub_setAverage_eq {r : ℝ}
    (hΩ : (Ω : Set E) = ball c₁ r ∪ ball c₂ r) (hr : 0 < r) (hc : 2 * r ≤ dist c₁ c₂) :
    ∃ u : W1p mu Ω p,
      W1p.value u =ᵐ[mu.restrict Ω]
        (ball c₁ r).indicator (fun _ => (1 : ℝ)) + (ball c₂ r).indicator (fun _ => (-1 : ℝ)) ∧
      W1p.gradient u = 0 ∧ ⨍ y in Ω, W1p.value u y ∂mu = 0 ∧
      eLpNorm (fun x => W1p.value u x - ⨍ y in Ω, W1p.value u y ∂mu) p (mu.restrict Ω) =
        mu Ω ^ (1 / p.toReal) ∧
      ∃ m : E → ℝ,
        EqOn m (fun _ => ⨍ y in ball c₁ r, W1p.value u y ∂mu) (ball c₁ r) ∧
        EqOn m (fun _ => ⨍ y in ball c₂ r, W1p.value u y ∂mu) (ball c₂ r) ∧
        eLpNorm (fun x => W1p.value u x - m x) p (mu.restrict Ω) = 0 := by
  have hr₂ : r + r ≤ dist c₁ c₂ := by linarith
  have hd : Disjoint (ball c₁ r) (ball c₂ r) := ball_disjoint_ball hr₂
  have : IsFiniteMeasure (mu.restrict Ω) := isFiniteMeasure_restrict.2 <| by
    rw [hΩ]
    exact (isBounded_ball.union isBounded_ball).measure_lt_top.ne
  obtain ⟨u, hval, hgrad, hint⟩ :=
    W1p.exists_value_ae_eq_indicator_add_indicator_and_gradient_eq_zero_and_setIntegral_eq
      (mu := mu) (p := p) isOpen_ball isOpen_ball hd hΩ 1 (-1)
  -- The two balls have the same volume, so the mean of `u` over `Ω` vanishes.
  have hvol : mu.real (ball c₁ r) = mu.real (ball c₂ r) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center mu c₁,
      Measure.addHaar_ball_center mu c₂]
  have havg : ⨍ y in Ω, W1p.value u y ∂mu = 0 := by
    rw [setAverage_eq, hint, hvol]
    simp
  refine ⟨u, hval, hgrad, havg, ?_, ?_⟩
  · -- `|u| = 1` almost everywhere on `Ω`, so its norm is that of the constant `1`.
    have hΩ0 : mu.restrict (Ω : Set E) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, hΩ]
      exact (measure_pos_of_superset subset_union_left
        (measure_ball_pos mu c₁ hr).ne').ne'
    have hnorm : ∀ᵐ x ∂mu.restrict Ω, ‖W1p.value u x - 0‖ = ‖(1 : ℝ)‖ := by
      filter_upwards [hval, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [sub_zero, hx]
      rcases hΩ ▸ hxΩ with h | h
      · rw [hd.indicator_add_indicator_apply_of_mem_left _ _ h]
      · rw [hd.indicator_add_indicator_apply_of_mem_right _ _ h, norm_neg]
    rw [havg, eLpNorm_congr_norm_ae (f := fun x => W1p.value u x - 0)
      ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const) aestronglyMeasurable_const hnorm,
      eLpNorm_const _ (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hΩ0,
      Measure.restrict_apply_univ, eNorm_one, one_mul]
  · -- The gradient vanishes, so the componentwise inequality has right side `0`.
    obtain ⟨m, h₁, h₂, hle⟩ := exists_eqOn_setAverage_and_eLpNorm_value_sub_le hΩ hr₂ u
    rw [hgrad, eNorm_zero, mul_zero, nonpos_iff_eq_zero] at hle
    exact ⟨m, h₁, h₂, hle⟩

end TauCeti.Examples.PoincareTwoBalls
