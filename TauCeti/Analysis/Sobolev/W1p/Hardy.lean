/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Bornology.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Hardy's inequality and zero boundary values under an exterior measure density condition

Let `Ω` be an open subset of a finite-dimensional real inner product space of dimension `n`, with
an additive Haar measure, and write `M` for the Hardy–Littlewood maximal function
(`TauCeti.maximalFunction`).

**The pointwise Poincaré inequality.** For `u ∈ W^{1,p}(Ω)` and almost every `x ∈ Ω`, the value of
`u` at `x` differs from its average over any ball `B(x, R) ⊆ Ω` by at most `2 ^ (2n + 2) R`
times `M(1_Ω ‖∇u‖)(x)` (`TauCeti.W1p.ae_enorm_value_sub_setAverage_ball_le`). The averages over
the balls `B(x, R / 2ᵏ)` tend to `u(x)` at the Lebesgue points of `u`, and consecutive averages
differ by at most `2 ^ (2n + 1) (R / 2ᵏ) M(1_Ω ‖∇u‖)(x)`, by the Poincaré–Wirtinger inequality on
balls (`TauCeti.W1p.enorm_setAverage_ball_half_sub_le`); the estimates sum to a geometric series.
If `u` moreover vanishes on a set `S ⊆ B(x, R)` with `θ |B(x, R)| ≤ |S|`, its average over the
ball is controlled by its mean oscillation, and

`|u(x)| ≤ (2 ^ (2n + 2) + 2 ^ (n + 1) / θ) R M(1_Ω ‖∇u‖)(x)`

(`TauCeti.W1p.ae_enorm_value_le_of_ae_eq_zero`).

**Hardy's inequality.** Suppose that `Ω` is bounded and that its complement has density at least
`θ > 0` at its points up to a scale `r₀ > 0`: `θ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and
`0 < r ≤ r₀`, as for bounded Lipschitz domains
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). The zero
extension of `u ∈ W^{1,p}_0(Ω)` vanishes on the part of the complement of `Ω` in the ball
`B(x, 2 dist(x, ∂Ω))`, a fixed proportion of it, so there is a constant `C` with

`|u(x)| ≤ C dist(x, ∂Ω) M(1_Ω ‖∇u‖)(x)`

for almost every `x ∈ Ω` (`TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`).
Since `M` is bounded on `L^q` for `q > 1`, `u / dist(·, ∂Ω)` then lies in `L^q(Ω)` whenever `∇u`
does.

**Zero boundary values at a larger exponent.** Under the same condition, a function
`v ∈ W^{1,p}_0(Ω)` whose gradient lies in `L^q(Ω)`, `q < ∞`, is an element of `W^{1,q}_0(Ω)`
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). By Hardy's
inequality `v / dist(·, ∂Ω) ∈ L^q(Ω)`, which makes the cutoffs `ψₖ v`, with `ψₖ` the Lipschitz
function vanishing within `1 / (k + 1)` of `∂Ω` and equal to `1` beyond `2 / (k + 1)`, converge to
`v` in `W^{1,q}(Ω)`; they are compactly supported in `Ω`. This is the form in which a weak solution
in `H¹₀(Ω)` whose gradient has been shown to lie in `L^q(Ω)` becomes a solution in `W^{1,q}_0(Ω)`,
for instance in the duality arguments of Meyers' `W^{1,p}` theory below the exponent `2`. Some
condition on the boundary is needed: on the punctured disc `B(0, 1) \ {0}` of `ℝ²` a smooth
function compactly supported in `B(0, 1)` with value `1` at `0` lies in `W^{1,2}_0` but not in
`W^{1,q}_0` for `q > 2`. Zero boundary values therefore do not depend on the exponent: an element
of `W^{1,q}(Ω)` with the value of an element of `W^{1,p}_0(Ω)` lies in `W^{1,q}_0(Ω)`
(`TauCeti.W1p.mem_w1p0Submodule_of_value_ae_eq_of_measureReal_ball_diff`).

## References

* J. L. Lewis, *Uniformly fat sets*, Trans. Amer. Math. Soc. **308** (1988), 177–196.
* P. Hajłasz, *Pointwise Hardy inequalities*, Proc. Amer. Math. Soc. **127** (1999), 417–423.
* J. Kinnunen, O. Martio, *Hardy's inequalities for Sobolev functions*, Math. Res. Lett. **4**
  (1997), 489–500.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Gradient

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The pointwise Poincaré inequality -/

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


/-! ### Hardy's inequality under an exterior measure density condition -/

/-- The exterior part of a ball around a point of `Ω`. Let the complement of `Ω` have density at
least `θ` at its points up to the scale `r₀ ≤ D`, and let `x ∈ Ω` be at distance `d ≤ D` from it.
Then `B(x, 2d)` contains a measurable set `S` outside `Ω` with `θ (r₀ / (2D))ⁿ |B(x, 2d)| ≤ |S|`,
in dimension `n`: the part outside `Ω` of a ball of radius `min d r₀` about a nearest point of the
complement. -/
private theorem exists_subset_ball_measure_le_of_measureReal_ball_diff {θ r₀ D : ℝ}
    (hr₀ : 0 < r₀) (hr₀D : r₀ ≤ D)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    (hne : ((Omega : Set E)ᶜ).Nonempty) {x : E} (hxΩ : x ∈ (Omega : Set E))
    (hxD : infDist x (Omega : Set E)ᶜ ≤ D) :
    ∃ S ⊆ ball x (2 * infDist x (Omega : Set E)ᶜ), MeasurableSet S ∧ S ⊆ (Omega : Set E)ᶜ ∧
      ENNReal.ofReal (θ * (r₀ / (2 * D)) ^ finrank ℝ E) *
        mu (ball x (2 * infDist x (Omega : Set E)ᶜ)) ≤ mu S := by
  have hclosed : IsClosed ((Omega : Set E)ᶜ) := Omega.isOpen.isClosed_compl
  have hD : 0 < D := hr₀.trans_le hr₀D
  set d := infDist x (Omega : Set E)ᶜ
  have hd : 0 < d := Omega.isOpen.infDist_compl_pos hne hxΩ
  obtain ⟨z, hz, hzd⟩ := hclosed.exists_infDist_eq_dist hne x
  set ρ' := min d r₀ with hρ'def
  have hρ' : 0 < ρ' := lt_min hd hr₀
  refine ⟨ball z ρ' \ (Omega : Set E), fun y hy => ?_,
    measurableSet_ball.diff Omega.isOpen.measurableSet, fun y hy => hy.2, ?_⟩
  · rw [mem_ball]
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ < ρ' + d := by rw [dist_comm z x, ← hzd]; exact add_lt_add_of_lt_of_le hy.1 le_rfl
      _ ≤ 2 * d := by linarith [min_le_left d r₀]
  -- The radii compare as `r₀ / (2D) ≤ ρ' / (2d)`.
  have hρd : r₀ / (2 * D) ≤ ρ' / (2 * d) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    rcases min_cases d r₀ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hρ'def, h] <;> nlinarith
  have hratio := mu.addHaar_real_ball_div_addHaar_real_ball x z (by positivity : 0 < 2 * d) hρ'
  have hB : 0 < mu.real (ball x (2 * d)) := measureReal_ball_pos mu x (by positivity)
  have hreal : θ * (r₀ / (2 * D)) ^ finrank ℝ E * mu.real (ball x (2 * d)) ≤
      mu.real (ball z ρ' \ (Omega : Set E)) := by
    rcases le_or_gt θ 0 with hθ | hθ
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ
        (by positivity)) hB.le).trans measureReal_nonneg
    calc θ * (r₀ / (2 * D)) ^ finrank ℝ E * mu.real (ball x (2 * d))
        ≤ θ * ((ρ' / (2 * d)) ^ finrank ℝ E * mu.real (ball x (2 * d))) := by
          rw [mul_assoc]
          gcongr
      _ = θ * mu.real (ball z ρ') := by rw [← hratio, div_mul_cancel₀ _ hB.ne']
      _ ≤ mu.real (ball z ρ' \ (Omega : Set E)) := hdens z hz ρ' hρ' (min_le_right d r₀)
  have hSfin : mu (ball z ρ' \ (Omega : Set E)) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  rw [← ofReal_measureReal measure_ball_lt_top.ne, ← ofReal_measureReal hSfin,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The pointwise Hardy inequality.** Let `Ω` be a bounded open subset of a nontrivial
finite-dimensional real inner product space whose complement has density at least `θ > 0` at its
points up to a scale `r₀ > 0`: `θ |B(z, r)| ≤ |B(z, r) \ Ω|` for `z ∉ Ω` and `0 < r ≤ r₀`. There
is a constant `C`, depending only on the dimension, `θ`, `r₀` and `Ω`, such that every
`u ∈ W^{1,p}_0(Ω)` satisfies, for almost every `x ∈ Ω`,

`|u(x)| ≤ C dist(x, ∂Ω) M(1_Ω ‖∇u‖)(x)`,

where `M` is the maximal function. The zero extension of `u` vanishes on the part of the
complement of `Ω` in the ball `B(x, 2 dist(x, ∂Ω))`, a fixed proportion of that ball, so
`TauCeti.W1p.ae_enorm_value_le_of_ae_eq_zero` applies to it. -/
theorem W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction [Nontrivial E]
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E))) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p),
      ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value (u : W1p mu Omega p) x‖ₑ ≤
        C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) x := by
  have hΩ : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  have hne : ((Omega : Set E)ᶜ).Nonempty := hb.nonempty_compl
  obtain ⟨D₀, hD₀⟩ := hb.exists_forall_infDist_compl_le
  set D := max r₀ D₀
  set θ' := θ * (r₀ / (2 * D)) ^ finrank ℝ E
  have hθ' : 0 < θ' := by have : 0 < D := lt_max_of_lt_left hr₀; positivity
  set K : ℝ≥0∞ := (2 ^ (2 * finrank ℝ E + 2) + 2 ^ (finrank ℝ E + 1) / ENNReal.ofReal θ') * 2
  have hK : K ≠ ∞ := by
    have : ENNReal.ofReal θ' ≠ 0 := (ENNReal.ofReal_pos.2 hθ').ne'
    finiteness
  refine ⟨K.toNNReal, fun {p} _ u => ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  -- The zero extension of `u` to the whole space, named so that `hw` can unfold it on demand.
  set w : W1p mu ⊤ p := (W1p0.extendByZeroL (Omega' := ⊤) le_top u : W1p mu ⊤ p) with hw
  have hH := W1p.ae_enorm_value_le_of_ae_eq_zero w (ENNReal.ofReal_pos.2 hθ').ne'
  have hMw : maximalFunction mu (((⊤ : Opens E) : Set E).indicator (W1p.gradient w)) =
      maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) := by
    funext x
    refine maximalFunction_congr_ae ?_
    filter_upwards [W1p0.gradient_extendByZeroL_top_ae u] with y hy
    rw [indicator_of_mem (by simp : y ∈ ((⊤ : Opens E) : Set E)), ← hy, hw]
  filter_upwards [ae_mono (Measure.restrict_mono (by simp) le_rfl) hH,
    ae_restrict_of_ae (W1p0.value_extendByZeroL_top_ae u),
    ae_restrict_mem hΩ] with x hx hxw hxΩ
  obtain ⟨S, hSsub, hSm, hSc, hSmeas⟩ := exists_subset_ball_measure_le_of_measureReal_ball_diff
    hr₀ (le_max_left r₀ D₀) hdens hne hxΩ ((hD₀ x hxΩ).trans (le_max_right r₀ D₀))
  -- The zero extension vanishes on `S`, outside `Ω`.
  have hzero : ∀ᵐ y ∂mu.restrict S, W1p.value w y = 0 := by
    rw [hw]
    filter_upwards [ae_restrict_of_ae (W1p0.value_extendByZeroL_ae_eq_zero_compl u),
      ae_restrict_mem hSm] with y hy hyS using hy (hSc hyS)
  have hd := Omega.isOpen.infDist_compl_pos hne hxΩ
  have h := hx (2 * infDist x (Omega : Set E)ᶜ) (by positivity) (by simp) S hSsub hSmeas hzero
  rw [hMw, hw, hxw, indicator_of_mem hxΩ] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-- **The integrated Hardy inequality, qualitatively.** Under the exterior measure density
condition of `TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`, if
`u ∈ W^{1,p}_0(Ω)` has its gradient in `L^q(Ω)` with `1 < q < ∞`, then the maximal function of
`1_Ω ‖∇u‖` lies in `L^q(Ω)`, and `|u| ≤ C dist(·, ∂Ω) M(1_Ω ‖∇u‖)` almost everywhere in `Ω`. -/
private theorem W1p0.exists_memLp_maximalFunction_and_ae_enorm_value_le [Nontrivial E]
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {q : ℝ≥0∞} (hq1 : 1 < q) (hq : q ≠ ∞) (u : W1p0 mu Omega p)
    (huq : MemLp (W1p.gradient (u : W1p mu Omega p)) q (mu.restrict Omega)) :
    ∃ C : ℝ≥0, MemLp (maximalFunction mu ((Omega : Set E).indicator
      (W1p.gradient (u : W1p mu Omega p)))) q (mu.restrict Omega) ∧
      ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value (u : W1p mu Omega p) x‖ₑ ≤
        C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) *
          maximalFunction mu ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) x := by
  obtain ⟨C, hC⟩ := W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction (mu := mu) hb hθ
    hr₀ hdens
  have hgq : MemLp ((Omega : Set E).indicator (W1p.gradient (u : W1p mu Omega p))) q mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2 huq
  exact ⟨C, (eLpNorm_restrict_le _ _ _ _).trans_lt ((eLpNorm_maximalFunction_le mu
    hgq.aestronglyMeasurable.eNorm hq1 hq).trans_lt
      (ENNReal.mul_lt_top (by finiteness) hgq.eLpNorm_lt_top)), hC u⟩

/-! ### Zero boundary values at a larger exponent -/

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Beyond `2δ` from `s` the cutoff `ramp δ δ (dist(·, s))` is locally constant. -/
private theorem fderiv_ramp_infDist_eq_zero {s : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (h : 2 * δ < infDist x s) : fderiv ℝ (fun y => ramp δ δ (infDist y s)) x = 0 := by
  have hev : (fun y => ramp δ δ (infDist y s)) =ᶠ[𝓝 x] fun _ => 1 :=
    (continuousAt_const.eventually_lt (continuous_infDist_pt s).continuousAt h).mono
      fun y hy => ramp_eq_one hδ (by linarith)
  rw [hev.fderiv_eq, fderiv_const_apply]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The derivative of the cutoff `ramp δ δ (dist(·, s))` is at most `2 / dist(x, s)`. -/
private theorem norm_fderiv_ramp_infDist_le {s : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : 0 < infDist x s) :
    ‖fderiv ℝ (fun y => ramp δ δ (infDist y s)) x‖ ≤ 2 / infDist x s := by
  rcases le_or_gt (infDist x s) (2 * δ) with h | h
  · refine (norm_fderiv_le_of_lipschitz ℝ
      ((lipschitzWith_ramp δ δ).comp (lipschitz_infDist_pt s))).trans ?_
    calc _ = δ⁻¹ := by simp [abs_of_pos hδ]
      _ ≤ 2 / infDist x s := by
        rw [le_div_iff₀ hx]
        field_simp
        linarith
  · rw [fderiv_ramp_infDist_eq_zero hδ h, norm_zero]
    positivity

/-- If `δₖ → 0`, then eventually `2 δₖ < d` for each `d > 0`. -/
private theorem eventually_two_mul_lt {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {d : ℝ}
    (hd : 0 < d) : ∀ᶠ k in atTop, 2 * δ k < d := by
  have h := hδ.const_mul 2
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds hd)

/-- **The cutoff approximants.** For `w ∈ W^{1,q}(Ω)` on a bounded `Ω`, `q < ∞`, and the cutoff
`ψ = ramp δ δ (dist(·, ∂Ω))`, `δ > 0`, which vanishes within `δ` of `∂Ω`, the product `ψ w` is an
element of `W^{1,q}_0(Ω)` with weak gradient `ψ ∇w + w ∇ψ`
(`TauCeti.W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith`). -/
private theorem W1p.exists_mem_w1p0Submodule_ramp_infDist_mul {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E)) (w : W1p mu Omega q) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ u : W1p mu Omega q, u ∈ w1p0Submodule mu Omega q ∧
      W1p.value u =ᵐ[mu.restrict Omega]
        (fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ) * W1p.value w x) ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] (fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ) •
        W1p.gradient w x +
          W1p.value w x • ∇ (fun y => ramp δ δ (infDist y (Omega : Set E)ᶜ)) x) := by
  obtain ⟨u, hu1, hu2⟩ := W1p.exists_value_gradient_ae_eq_mul_of_lipschitzOnWith
    (ψ := fun x => ramp δ δ (infDist x (Omega : Set E)ᶜ)) (M := 1)
    ((lipschitzWith_ramp δ δ).comp (lipschitz_infDist_pt _)).lipschitzOnWith
    (fun x _ => by rw [abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ _) w
  -- `ψ w` vanishes off the compact set `K = {x | δ ≤ dist(x, ∂Ω)} ⊆ Ω`.
  set K := {x | δ ≤ infDist x (Omega : Set E)ᶜ}
  have hKΩ : K ⊆ (Omega : Set E) := fun x hx =>
    by_contra fun hxΩ => (hδ.trans_le hx).ne' (infDist_zero_of_mem hxΩ)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (continuous_infDist_pt _)) (hb.subset hKΩ)
  refine ⟨u, W1p.mem_w1p0Submodule_of_isCompact hq hK hKΩ ?_, hu1, hu2⟩
  filter_upwards [hu1] with x hx hxK
  rw [hx, ramp_eq_zero hδ.le (not_le.1 hxK).le, zero_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
/-- Multiplying by the cutoffs `ψₖ = ramp δₖ δₖ (dist(·, ∂Ω))`, `0 < δₖ → 0`, converges in
`L^q(Ω)`, `q < ∞`: `ψₖ f → f`. -/
private theorem tendsto_eLpNorm_ramp_infDist_smul_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hne : ((Omega : Set E)ᶜ).Nonempty) {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {q : ℝ≥0∞} (hq : q ≠ ∞) {f : E → F}
    (hf : MemLp f q (mu.restrict Omega)) :
    Tendsto (fun k => eLpNorm ((fun x => ramp (δ k) (δ k) (infDist x (Omega : Set E)ᶜ) • f x) - f)
      q (mu.restrict Omega)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_sub_of_ae_tendsto (l := (atTop : Filter ℕ)) hq
    (Eventually.of_forall fun k =>
      ((continuous_ramp (δ k) (δ k)).comp (continuous_infDist_pt _)).aestronglyMeasurable.smul
        hf.aestronglyMeasurable) hf (C := 1) (Eventually.of_forall fun k =>
        Eventually.of_forall fun x => ?_) ?_
  · rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := ramp_nonneg (δ k) (δ k) (infDist x (Omega : Set E)ᶜ)
    have h1 := ramp_le_one (δ k) (δ k) (infDist x (Omega : Set E)ᶜ)
    generalize ramp (δ k) (δ k) (infDist x (Omega : Set E)ᶜ) = t at h0 h1 ⊢
    rw [show t • f x - f x = (t - 1) • f x by rw [sub_smul, one_smul], norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact tendsto_const_nhds.congr'
      ((eventually_two_mul_lt hδ (Omega.isOpen.infDist_compl_pos hne hx)).mono
        fun k hk => by dsimp only; rw [ramp_eq_one (hδ0 k) (by linarith), one_smul])

omit [mu.IsAddHaarMeasure] in
/-- Under the pointwise Hardy bound `|f| ≤ C dist(·, ∂Ω) M` with `M ∈ L^q(Ω)`, `q < ∞`, the terms
`f ∇ψₖ` of the derivatives of the cutoff products, `ψₖ = ramp δₖ δₖ (dist(·, ∂Ω))` with
`0 < δₖ → 0`, tend to `0` in `L^q(Ω)`: they are bounded by `2 C M`, since
`‖∇ψₖ‖ ≤ 2 / dist(·, ∂Ω)`, and vanish eventually at each point of `Ω`. -/
private theorem tendsto_eLpNorm_smul_gradient_ramp_infDist (hne : ((Omega : Set E)ᶜ).Nonempty)
    {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0)) {q : ℝ≥0∞} (hq : q ≠ ∞)
    {f : E → ℝ} {M : E → ℝ≥0∞} (hM : MemLp M q (mu.restrict Omega))
    (hf : AEStronglyMeasurable f (mu.restrict Omega)) {C : ℝ≥0}
    (hfM : ∀ᵐ x ∂mu.restrict Omega,
      ‖f x‖ₑ ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * M x) :
    Tendsto (fun k => eLpNorm (fun x => f x •
      ∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x) q (mu.restrict Omega)) atTop
      (𝓝 0) := by
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (l := (atTop : Filter ℕ)) hq (g := 0)
    (f := fun k x => f x • ∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x)
    (Eventually.of_forall fun k => hf.smul
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ _).aestronglyMeasurable)) hM (C := 2 * C)
    (Eventually.of_forall fun k => ?_) ?_
  · simpa only [sub_zero] using h
  · filter_upwards [hfM, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    have hd := Omega.isOpen.infDist_compl_pos hne hxΩ
    have hψd : ‖∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x‖ₑ ≤
        ENNReal.ofReal (2 / infDist x (Omega : Set E)ᶜ) := by
      rw [← ofReal_norm, _root_.gradient, LinearIsometryEquiv.norm_map]
      exact ENNReal.ofReal_le_ofReal (norm_fderiv_ramp_infDist_le (hδ0 k) hd)
    rw [Pi.zero_apply, sub_zero, eNorm_smul, eNorm_eq_self]
    calc ‖f x‖ₑ * ‖∇ (fun y => ramp (δ k) (δ k) (infDist y (Omega : Set E)ᶜ)) x‖ₑ
        ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * M x *
            ENNReal.ofReal (2 / infDist x (Omega : Set E)ᶜ) := by gcongr
      _ = C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ * (2 / infDist x (Omega : Set E)ᶜ)) *
            M x := by
          rw [ENNReal.ofReal_mul hd.le]
          ring
      _ = ↑(2 * C) * M x := by
          rw [mul_div_cancel₀ _ hd.ne', ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_ofNat]
          ring
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    exact tendsto_const_nhds.congr'
      ((eventually_two_mul_lt hδ (Omega.isOpen.infDist_compl_pos hne hx)).mono
        fun k hk => by
          dsimp only [Pi.zero_apply]
          rw [_root_.gradient, fderiv_ramp_infDist_eq_zero (hδ0 k) hk, map_zero, smul_zero])

/-- **Gain of integrability up to the boundary for zero boundary values.** Let `Ω` be a bounded
open subset of a nontrivial finite-dimensional real inner product space whose complement has
density at least `θ > 0` at its points up to a scale `r₀ > 0`: `θ |B(z, r)| ≤ |B(z, r) \ Ω|` for
`z ∉ Ω` and `0 < r ≤ r₀`. If `v ∈ W^{1,p}_0(Ω)` has its weak gradient in `L^q(Ω)`, `q < ∞`, then
`v` is an element of `W^{1,q}_0(Ω)`.

Both the value and the boundary condition are recovered from the gradient. By the pointwise Hardy
inequality (`TauCeti.W1p0.exists_ae_enorm_value_le_infDist_mul_maximalFunction`),
`|v| ≤ C dist(·, ∂Ω) M(1_Ω ‖∇v‖)`, and the maximal function is in `L^q` for `q > 1`. So
`v / dist(·, ∂Ω)` lies in `L^q(Ω)`, and the cutoffs `ψₖ v`, with `ψₖ = 0` within `1 / (k + 1)` of
`∂Ω`, `ψₖ = 1` beyond `2 / (k + 1)` and `‖∇ψₖ‖ ≤ 2 / dist(·, ∂Ω)`, are compactly supported in `Ω`
and converge to `v` in `W^{1,q}(Ω)`. For `q = 1 ≤ p` the inclusion holds on every set of finite
measure (`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`).

Some condition on the boundary is necessary: on the punctured disc `B(0, 1) \ {0}` of `ℝ²` a
smooth function compactly supported in `B(0, 1)` with value `1` at `0` lies in `W^{1,2}_0` but not
in `W^{1,q}_0` for `q > 2`. Bounded Lipschitz domains satisfy the density condition
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`). -/
theorem W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff
    [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hb : Bornology.IsBounded (Omega : Set E)) {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {v : W1p mu Omega p} (hv : v ∈ w1p0Submodule mu Omega p)
    (hvq : MemLp (W1p.gradient v) q (mu.restrict Omega)) :
    ∃ u : W1p mu Omega q, u ∈ w1p0Submodule mu Omega q ∧
      W1p.value u =ᵐ[mu.restrict Omega] W1p.value v ∧
      W1p.gradient u =ᵐ[mu.restrict Omega] W1p.gradient v := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  -- For `q = 1 ≤ p` the inclusion `W^{1,p}_0(Ω) ⊆ W^{1,1}_0(Ω)` suffices.
  rcases (Fact.out : 1 ≤ q).eq_or_lt with hq1 | hq1
  · have hqp : q ≤ p := hq1 ▸ Fact.out
    exact ⟨W1p.ofExponentLE hqp v, W1p.ofExponentLE_mem_w1p0Submodule hqp hv,
      (W1p.coeFn_value_ofExponentLE hqp v).eventuallyEq,
      (W1p.coeFn_gradient_ofExponentLE hqp v).eventuallyEq⟩
  have hne : ((Omega : Set E)ᶜ).Nonempty := hb.nonempty_compl
  obtain ⟨D, hD⟩ := hb.exists_forall_infDist_compl_le
  obtain ⟨C, hMq, hH⟩ := W1p0.exists_memLp_maximalFunction_and_ae_enorm_value_le hb hθ hr₀
    hdens hq1 hq ⟨v, hv⟩ hvq
  -- By Hardy's inequality `v ∈ L^q(Ω)`, so `v ∈ W^{1,q}(Ω)`.
  have hval : MemLp (W1p.value v) q (mu.restrict Omega) := by
    refine hMq.of_eNorm_le_mul (c := C * D.toNNReal) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hH, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    calc ‖W1p.value v x‖ₑ
        ≤ C * ENNReal.ofReal (infDist x (Omega : Set E)ᶜ) * maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x := hx
      _ ≤ C * D.toNNReal * maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x := by
          gcongr
          exact ENNReal.ofReal_le_coe.2 ((hD x hxΩ).trans D.le_coe_toNNReal)
      _ = ↑(C * D.toNNReal) * ‖maximalFunction mu
            ((Omega : Set E).indicator (W1p.gradient v)) x‖ₑ := by
          rw [eNorm_eq_self, ENNReal.coe_mul]
  obtain ⟨w, hw1, hw2⟩ := W1p.exists_value_gradient_ae_eq_of_memLp v hval hvq
  -- The cutoff products `ψₖ w ∈ W^{1,q}_0(Ω)`, `δₖ = 1 / (k + 1)`, converge to `w` in `W^{1,q}(Ω)`.
  have hδ0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose u hu0 hu1 hu2 using fun k : ℕ =>
    W1p.exists_mem_w1p0Submodule_ramp_infDist_mul hq hb w (hδ0 k)
  have htend : Tendsto u atTop (𝓝 w) := by
    rw [W1p.tendsto_iff_value_gradient, Lp.tendsto_Lp_iff_tendsto_eLpNorm',
      Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine ⟨(tendsto_eLpNorm_ramp_infDist_smul_sub hne hδ0 hδ hq (Lp.memLp (W1p.value w))).congr'
      (Eventually.of_forall fun k => eLpNorm_congr_ae ?_), ?_⟩
    · filter_upwards [hu1 k] with x hx
      simp only [Pi.sub_apply, hx, smul_eq_mul]
    have hA := tendsto_eLpNorm_ramp_infDist_smul_sub hne hδ0 hδ hq (Lp.memLp (W1p.gradient w))
    have hB := tendsto_eLpNorm_smul_gradient_ramp_infDist hne hδ0 hδ hq hMq
      (Lp.aestronglyMeasurable (W1p.value w)) (C := C) (by
        filter_upwards [hH, hw1] with x hx hx1 using hx1 ▸ hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) (fun _ => zero_le) (fun k => ?_)
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_add_le Fact.out)
    filter_upwards [hu2 k] with x hx
    simp only [Pi.sub_apply, Pi.add_apply, hx]
    abel
  exact ⟨w, (w1p0Submodule mu Omega q).isClosed.mem_of_tendsto htend (Eventually.of_forall hu0),
    hw1, hw2⟩

/-- **Zero boundary values do not depend on the exponent** under the exterior measure density
condition of `TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`,
in particular on a bounded Lipschitz domain. Let `1 ≤ q < ∞`. If `u ∈ W^{1,q}(Ω)` has almost
everywhere the value of some `v ∈ W^{1,p}_0(Ω)`, then `u ∈ W^{1,q}_0(Ω)`. For `q ≤ p` this holds on
every open set of finite measure (`TauCeti.W1p.ofExponentLE_mem_w1p0Submodule`); for `p ≤ q` the
weak gradient of `v` is that of `u`, which lies in `L^q(Ω)`, and the gain of integrability of zero
boundary values applies. -/
theorem W1p.mem_w1p0Submodule_of_value_ae_eq_of_measureReal_ball_diff [Nontrivial E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E))
    {θ r₀ : ℝ} (hθ : 0 < θ) (hr₀ : 0 < r₀)
    (hdens : ∀ z ∉ (Omega : Set E), ∀ r, 0 < r → r ≤ r₀ →
      θ * mu.real (ball z r) ≤ mu.real (ball z r \ (Omega : Set E)))
    {u : W1p mu Omega q} {v : W1p mu Omega p} (hv : v ∈ w1p0Submodule mu Omega p)
    (huv : W1p.value v =ᵐ[mu.restrict Omega] W1p.value u) :
    u ∈ w1p0Submodule mu Omega q := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rcases le_total p q with hpq | hqp
  · -- Lowering the exponent of `u` gives `v`, so `∇v = ∇u ∈ L^q(Ω)`.
    obtain rfl : W1p.ofExponentLE hpq u = v := W1p.ext_value <| Lp.ext <| by
      rw [W1p.coeFn_value_ofExponentLE]
      exact huv.symm
    obtain ⟨w, hw0, hw1, -⟩ :=
      W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq hb hθ hr₀ hdens
        hv (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    obtain rfl : w = u := W1p.ext_value <| Lp.ext <| hw1.trans huv
    exact hw0
  · -- Lowering the exponent of `v` gives `u` itself.
    obtain rfl : W1p.ofExponentLE hqp v = u := W1p.ext_value <| Lp.ext <| by
      rw [W1p.coeFn_value_ofExponentLE]
      exact huv
    exact W1p.ofExponentLE_mem_w1p0Submodule hqp hv

end TauCeti
