/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The pointwise Poincaré inequality

Let `Ω` be an open subset of a finite-dimensional real inner product space of dimension `n`, with
an additive Haar measure, and write `M` for the Hardy–Littlewood maximal function
(`TauCeti.maximalFunction`).

For `u ∈ W^{1,p}(Ω)` and almost every `x ∈ Ω`, the value of `u` at `x` differs from its average
over any ball `B(x, R) ⊆ Ω` by at most `2 ^ (2n + 2) R` times `M(1_Ω ‖∇u‖)(x)`
(`TauCeti.W1p.ae_enorm_value_sub_setAverage_ball_le`). The averages over the balls `B(x, R / 2ᵏ)`
tend to `u(x)` at the Lebesgue points of `u`, and consecutive averages differ by at most
`2 ^ (2n + 1) (R / 2ᵏ) M(1_Ω ‖∇u‖)(x)`, by the Poincaré–Wirtinger inequality on balls
(`TauCeti.W1p.enorm_setAverage_ball_half_sub_le`); the estimates sum to a geometric series.
If `u` moreover vanishes on a set `S ⊆ B(x, R)` with `θ |B(x, R)| ≤ |S|`, its average over the
ball is controlled by its mean oscillation, and

`|u(x)| ≤ (2 ^ (2n + 2) + 2 ^ (n + 1) / θ) R M(1_Ω ‖∇u‖)(x)`

(`TauCeti.W1p.ae_enorm_value_le_of_ae_eq_zero`). This is the starting point of the pointwise
Hardy inequality in `TauCeti.Analysis.Sobolev.W1p.Hardy`.

## References

* P. Hajłasz, *Pointwise Hardy inequalities*, Proc. Amer. Math. Soc. **127** (1999), 417–423.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Poincaré–Wirtinger inequality on a ball `B(x, r) ⊆ Ω`, in `L¹` and in terms of the maximal
function at the centre: `∫_{B(x, r)} |u - ⨍_{B(x, r)} u|` is at most `2 ^ (n + 1) r |B(x, r)|`
times the maximal function of the zero extension of `‖∇u‖` at `x`, in dimension `n`. -/
private theorem W1p.lintegral_enorm_value_sub_setAverage_ball_le {x : E} {r : ℝ}
    (hball : ball x r ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ∫⁻ y in ball x r, ‖W1p.value u y - ⨍ z in ball x r, W1p.value u z ∂mu‖ₑ ∂mu ≤
      2 ^ (finrank ℝ E + 1) * ENNReal.ofReal r * (mu (ball x r) *
        maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  set m := ⨍ z in ball x r, W1p.value u z ∂mu
  have hle : mu.restrict (ball x r) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have : IsFiniteMeasure (mu.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (W1p.value u) (ball x r) mu :=
    ((Lp.memLp (W1p.value u)).mono_measure hle).integrable Fact.out
  have hgint : IntegrableOn (W1p.gradient u) (ball x r) mu :=
    ((Lp.memLp (W1p.gradient u)).mono_measure hle).integrable Fact.out
  have hP := W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset hball u
  have hPe : ∫⁻ y in ball x r, ‖W1p.value u y - m‖ₑ ∂mu ≤
      2 ^ (finrank ℝ E + 1) * ENNReal.ofReal r * ∫⁻ y in ball x r, ‖W1p.gradient u y‖ₑ ∂mu := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (f := fun y => W1p.value u y - m)
        (hint.sub (integrableOn_const measure_ball_lt_top.ne)),
      ← ofReal_integral_norm_eq_lintegral_eNorm hgint]
    refine (ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hP)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  -- On `B(x, r) ⊆ Ω` the zero extension of the gradient is the gradient.
  refine hPe.trans (mul_le_mul_right (le_of_eq_of_le
    (setLIntegral_congr_fun measurableSet_ball fun y hy => ?_)
    (setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne)) _)
  rw [indicator_of_mem (hball hy)]

/-- **One step of the telescoping estimate.** If `B(x, r) ⊆ Ω`, then the averages of
`u ∈ W^{1,p}(Ω)` over `B(x, r / 2)` and over `B(x, r)` differ by at most `2 ^ (2n + 1) r` times the
maximal function of the zero extension of `‖∇u‖` at `x`, in dimension `n`. -/
theorem W1p.enorm_setAverage_ball_half_sub_le {x : E} {r : ℝ} (hr : 0 < r)
    (hball : ball x r ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ‖(⨍ y in ball x (r / 2), W1p.value u y ∂mu) - ⨍ y in ball x r, W1p.value u y ∂mu‖ₑ ≤
      2 ^ (2 * finrank ℝ E + 1) * ENNReal.ofReal r *
        maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x := by
  set n := finrank ℝ E
  set m := ⨍ y in ball x r, W1p.value u y ∂mu
  have hle : mu.restrict (ball x r) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have : IsFiniteMeasure (mu.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (W1p.value u) (ball x r) mu :=
    ((Lp.memLp (W1p.value u)).mono_measure hle).integrable Fact.out
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  have hB0 : mu (ball x (r / 2)) ≠ 0 := (measure_ball_pos mu x (by positivity)).ne'
  -- Averaging over the smaller ball costs the ratio `2ⁿ` of the measures.
  have hstep := enorm_setAverage_sub_le_of_subset hsub hB0 measure_ball_lt_top.ne
    (hint.mono_set hsub).1 m
  have hratio : mu (ball x r) / mu (ball x (r / 2)) = 2 ^ n := by
    have h2 := mu.addHaar_ball_two_mul x (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2
    rw [h2, ENNReal.mul_div_cancel_right hB0 measure_ball_lt_top.ne]
  calc ‖(⨍ y in ball x (r / 2), W1p.value u y ∂mu) - m‖ₑ
      ≤ mu (ball x r) / mu (ball x (r / 2)) * ⨍⁻ y in ball x r, ‖W1p.value u y - m‖ₑ ∂mu := hstep
    _ ≤ 2 ^ n * ((2 ^ (n + 1) * ENNReal.ofReal r * (mu (ball x r) *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x)) /
            mu (ball x r)) := by
        rw [hratio, setLAverage_eq]
        gcongr
        exact W1p.lintegral_enorm_value_sub_setAverage_ball_le hball u
    _ = 2 ^ (2 * n + 1) * ENNReal.ofReal r *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x := by
        rw [mul_left_comm, mul_comm (mu (ball x r)), ENNReal.mul_div_cancel_right
          (measure_ball_pos mu x hr).ne' measure_ball_lt_top.ne]
        ring

/-- **The pointwise Poincaré inequality.** For `u ∈ W^{1,p}(Ω)` and almost every `x ∈ Ω`, the value
of `u` at `x` differs from its average over every ball `B(x, R) ⊆ Ω` by at most `2 ^ (2n + 2) R`
times the maximal function of the zero extension of `‖∇u‖` at `x`, in dimension `n`. The exceptional
set does not depend on `R`: it is the set of non-Lebesgue points of `u`. -/
theorem W1p.ae_enorm_value_sub_setAverage_ball_le (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, ∀ R : ℝ, 0 < R → ball x R ⊆ (Omega : Set E) →
      ‖W1p.value u x - ⨍ y in ball x R, W1p.value u y ∂mu‖ₑ ≤
        2 ^ (2 * finrank ℝ E + 2) * ENNReal.ofReal R *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x := by
  have hΩ : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have hloc : LocallyIntegrable ((Omega : Set E).indicator (W1p.value u)) mu :=
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2
      (Lp.memLp (W1p.value u))).locallyIntegrable Fact.out
  filter_upwards [ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average mu hloc 1),
    ae_restrict_mem hΩ] with x hx hxΩ R hR hball
  set M := maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x
  set a : ℕ → ℝ := fun k => ⨍ y in ball x (R / 2 ^ k), W1p.value u y ∂mu
  have hrk (k : ℕ) : 0 < R / 2 ^ k := by positivity
  have hsubk (k : ℕ) : ball x (R / 2 ^ k) ⊆ (Omega : Set E) :=
    (ball_subset_ball (div_le_self hR.le (one_le_pow₀ one_le_two))).trans hball
  -- Consecutive averages are within `2 ^ (2n + 1) M R / 2ᵏ` of each other.
  have hstep (k : ℕ) : edist (a k) (a (k + 1)) ≤
      2 ^ (2 * finrank ℝ E + 1) * M * ENNReal.ofReal R / 2 ^ k := by
    have h := W1p.enorm_setAverage_ball_half_sub_le (hrk k) (hsubk k) u
    -- The half ball `B(x, (R / 2ᵏ) / 2)` is the ball `B(x, R / 2ᵏ⁺¹)` of `a (k + 1)`.
    rw [div_div, ← pow_succ] at h
    rw [edist_comm, eDist_eq_eNorm_sub]
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, mul_right_comm, mul_div_assoc]
  -- At a Lebesgue point the averages tend to the value.
  have hδ : Tendsto (fun k : ℕ => R / 2 ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hrk⟩
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul R
    rw [mul_zero] at h
    exact h.congr fun k => by rw [one_div, inv_pow, div_eq_mul_inv]
  have hlim : Tendsto a atTop (𝓝 (W1p.value u x)) := by
    have h := hx (fun _ => x) (fun k : ℕ => R / 2 ^ k) hδ
      (Eventually.of_forall fun k => mem_closedBall_self (by positivity))
    rw [indicator_of_mem hxΩ] at h
    refine h.congr fun k => ?_
    rw [Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero mu x (hrk k).ne']
    exact setAverage_congr_fun measurableSet_ball
      (Eventually.of_forall fun y hy => indicator_of_mem (hsubk k hy) _)
  have ha0 : a 0 = ⨍ y in ball x R, W1p.value u y ∂mu := by simp [a]
  rw [← eDist_eq_eNorm_sub, ← ha0, edist_comm]
  refine (edist_le_of_edist_le_geometric_two_of_tendsto₀ _ hstep hlim).trans_eq ?_
  ring

/-- **A pointwise bound for functions vanishing on a large part of a ball.** Let
`u ∈ W^{1,p}(Ω)` and `θ ≠ 0`. For almost every `x ∈ Ω`, if `u` vanishes almost everywhere on a set
`S ⊆ B(x, R) ⊆ Ω` with `θ |B(x, R)| ≤ |S|`, then

`|u(x)| ≤ (2 ^ (2n + 2) + 2 ^ (n + 1) / θ) R M(1_Ω ‖∇u‖)(x)`,

in dimension `n`, where `M` is the maximal function. The average of `u` over the ball is controlled
by its mean oscillation, since `u` vanishes on a fixed proportion of the ball, and the pointwise
Poincaré inequality (`TauCeti.W1p.ae_enorm_value_sub_setAverage_ball_le`) compares `u(x)` with that
average. -/
theorem W1p.ae_enorm_value_le_of_ae_eq_zero (u : W1p mu Omega p) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∀ᵐ x ∂mu.restrict Omega, ∀ R : ℝ, 0 < R → ball x R ⊆ (Omega : Set E) → ∀ S ⊆ ball x R,
      θ * mu (ball x R) ≤ mu S → (∀ᵐ y ∂mu.restrict S, W1p.value u y = 0) →
      ‖W1p.value u x‖ₑ ≤ (2 ^ (2 * finrank ℝ E + 2) + 2 ^ (finrank ℝ E + 1) / θ) *
        ENNReal.ofReal R * maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x := by
  filter_upwards [W1p.ae_enorm_value_sub_setAverage_ball_le u] with x hx R hR hball S hS hθS hzero
  set m := ⨍ y in ball x R, W1p.value u y ∂mu
  set M := maximalFunction mu ((Omega : Set E).indicator (W1p.gradient u)) x
  rcases eq_or_ne M ∞ with hM | hM
  · rw [hM, ENNReal.mul_top (mul_ne_zero (by positivity) (ENNReal.ofReal_pos.2 hR).ne')]
    exact le_top
  have hB0 : mu (ball x R) ≠ 0 := (measure_ball_pos mu x hR).ne'
  have hBt : mu (ball x R) ≠ ∞ := measure_ball_lt_top.ne
  -- On `S` the deviation of `u` from `m` is `|m|`, so the mean oscillation bounds `|m|`.
  have hm : ‖m‖ₑ * θ * mu (ball x R) ≤
      2 ^ (finrank ℝ E + 1) * ENNReal.ofReal R * M * mu (ball x R) := by
    calc ‖m‖ₑ * θ * mu (ball x R) ≤ ‖m‖ₑ * mu S := by
          rw [mul_assoc]
          gcongr
      _ = ∫⁻ y in S, ‖W1p.value u y - m‖ₑ ∂mu := by
          rw [← setLIntegral_const]
          refine lintegral_congr_ae ?_
          filter_upwards [hzero] with y hy
          rw [hy, zero_sub, eNorm_neg]
      _ ≤ ∫⁻ y in ball x R, ‖W1p.value u y - m‖ₑ ∂mu := lintegral_mono_set hS
      _ ≤ 2 ^ (finrank ℝ E + 1) * ENNReal.ofReal R * (mu (ball x R) * M) :=
          W1p.lintegral_enorm_value_sub_setAverage_ball_le hball u
      _ = 2 ^ (finrank ℝ E + 1) * ENNReal.ofReal R * M * mu (ball x R) := by ring
  have hm' : ‖m‖ₑ ≤ 2 ^ (finrank ℝ E + 1) / θ * ENNReal.ofReal R * M := by
    have h := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hm
    rw [div_eq_mul_inv, mul_right_comm _ θ⁻¹, mul_right_comm _ θ⁻¹]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hθ) (Or.inr (by finiteness))).2 h
  calc ‖W1p.value u x‖ₑ = ‖(W1p.value u x - m) + m‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖W1p.value u x - m‖ₑ + ‖m‖ₑ := eNorm_add_le _ _
    _ ≤ 2 ^ (2 * finrank ℝ E + 2) * ENNReal.ofReal R * M +
          2 ^ (finrank ℝ E + 1) / θ * ENNReal.ofReal R * M :=
        add_le_add (hx R hR hball) hm'
    _ = (2 ^ (2 * finrank ℝ E + 2) + 2 ^ (finrank ℝ E + 1) / θ) * ENNReal.ofReal R * M := by
        ring

end TauCeti
