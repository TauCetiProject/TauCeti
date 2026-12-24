/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.SpecificLimits.Averaging

/-!
# The scalar gains `c / (t + 1)` against averaging

The scalar stochastic approximation iteration with the gains `c / (t + 1)` is

`x (t + 1) = x t - c / (t + 1) * (a * (x t - θ) + ξ t)`,

started at a deterministic point, with independent noise terms `ξ t` of variance `σ ^ 2`. Its
variances `v t = Var[x t]` satisfy

`v (t + 1) = (1 - c a / (t + 1)) ^ 2 * v t + c ^ 2 σ ^ 2 / (t + 1) ^ 2`.

When `2 c a > 1`, the scaled variance `t * v t` tends to `V = c ^ 2 σ ^ 2 / (2 c a - 1)`, which is
then the solution of the scalar Lyapunov equation `(c a - 1/2) V + V (c a - 1/2) = c σ ^ 2 c`. When
`2 c a ≤ 1` (and `c σ ≠ 0`), the scaled variance tends to infinity instead; for `2 c a < 1` the
Lyapunov equation still has the solution `V`, which is then negative.

For a stable slope `a > 0`, the averaged iterate of Polyak and Juditsky, run with steps
decreasing more slowly than `1 / t` or with a small constant step, has asymptotic variance
`σ ^ 2 / a ^ 2` at the same rate. Whenever `2 c a > 1`, so that `V` is the limit of the scaled
variance, `V` is never smaller: `V - σ ^ 2 / a ^ 2` equals
`σ ^ 2 (c a - 1) ^ 2 / (a ^ 2 (2 c a - 1))`, which for `σ ≠ 0` vanishes exactly at the gain
`c = a⁻¹`. In dimension one this is the statement that no gain of the form `c / (t + 1)` beats
averaging, and that, for nonzero noise, only the gain tuned to the unknown slope `a` matches it.

## Main results

* `TauCeti.StochasticApproximation.tendsto_natCast_mul_nhds_of_succ_eq` and
  `TauCeti.StochasticApproximation.tendsto_natCast_mul_atTop_of_succ_eq`: the two regimes of the
  variance recursion.
* `TauCeti.StochasticApproximation.variance_succ_eq`: the variance recursion of the iteration.
* `TauCeti.StochasticApproximation.tendsto_natCast_mul_variance` and
  `TauCeti.StochasticApproximation.tendsto_natCast_mul_variance_atTop`: the scaled variance of
  the iterate.
* `TauCeti.StochasticApproximation.sq_div_sq_le_sq_mul_sq_div` and
  `TauCeti.StochasticApproximation.sq_mul_sq_div_eq_sq_div_sq_iff`: the comparison with the
  asymptotic variance of averaging.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B.
-/

public section

open Filter Finset Topology MeasureTheory ProbabilityTheory

namespace TauCeti.StochasticApproximation

/-! ### The variance recursion -/

/-- The algebra of one step of the scaled variance: if
`α t (t + 1) = t (2 s - 1) - (1 - s) ^ 2`, the error `t w - k / (2 s - 1)` of the scaled
variance moves by the averaging step of size `α` towards `k / ((t + 1) α) - k / (2 s - 1)`. -/
private theorem scaled_step_eq {s k t w α : ℝ} (ht : 0 < t)
    (hα : α * (t * (t + 1)) = t * (2 * s - 1) - (1 - s) ^ 2) (hα0 : α ≠ 0) :
    (t + 1) * ((1 - s / (t + 1)) ^ 2 * w + k / (t + 1) ^ 2) - k / (2 * s - 1) =
      (1 - α) * (t * w - k / (2 * s - 1)) + α * (k / ((t + 1) * α) - k / (2 * s - 1)) := by
  have ht1 : t + 1 ≠ 0 := (by linarith : (0 : ℝ) < t + 1).ne'
  have h2 : (t + 1) * (1 - s / (t + 1)) ^ 2 = (1 - α) * t := by
    field_simp
    linear_combination hα
  have e1 : α * (k / ((t + 1) * α)) = k / (t + 1) := by field_simp
  calc (t + 1) * ((1 - s / (t + 1)) ^ 2 * w + k / (t + 1) ^ 2) - k / (2 * s - 1)
      = (t + 1) * (1 - s / (t + 1)) ^ 2 * w + k / (t + 1) - k / (2 * s - 1) := by
        field_simp
    _ = (1 - α) * (t * w - k / (2 * s - 1)) + α * (k / ((t + 1) * α) - k / (2 * s - 1)) := by
        rw [h2, mul_sub α, e1]
        ring

/-- Bounds on the averaging step `α = (t (2 s - 1) - (1 - s) ^ 2) / (t (t + 1))` of the scaled
variance, once `t` is large enough that `2 (1 - s) ^ 2 ≤ t (2 s - 1)`: it lies between
`(2 s - 1) / (2 (t + 1))` and `1`, and `(t + 1) α = 2 s - 1 - (1 - s) ^ 2 / t`. -/
private theorem step_bounds {s t : ℝ} (ht : 1 ≤ t)
    (hts : 2 * (1 - s) ^ 2 ≤ t * (2 * s - 1)) :
    (2 * s - 1) / 2 * (1 / (t + 1)) ≤ (t * (2 * s - 1) - (1 - s) ^ 2) / (t * (t + 1)) ∧
      (t * (2 * s - 1) - (1 - s) ^ 2) / (t * (t + 1)) ≤ 1 ∧
      (t + 1) * ((t * (2 * s - 1) - (1 - s) ^ 2) / (t * (t + 1))) =
        2 * s - 1 - (1 - s) ^ 2 / t := by
  have : 0 < t := by linarith
  refine ⟨?_, ?_, by field_simp⟩
  · rw [show (2 * s - 1) / 2 * (1 / (t + 1)) = (2 * s - 1) / 2 * t / (t * (t + 1)) by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (t + 1 - s)]

/-- If `2 s > 1` and `v (t + 1) = (1 - s / (t + 1)) ^ 2 * v t + k / (t + 1) ^ 2` for every `t`,
then `t * v t` tends to `k / (2 s - 1)`, whatever the initial value `v 0`. -/
theorem tendsto_natCast_mul_nhds_of_succ_eq {s k : ℝ} {v : ℕ → ℝ} (hs : 1 < 2 * s)
    (hv : ∀ t : ℕ, v (t + 1) = (1 - s / (t + 1)) ^ 2 * v t + k / (t + 1) ^ 2) :
    Tendsto (fun t : ℕ ↦ t * v t) atTop (𝓝 (k / (2 * s - 1))) := by
  have hs0 : 0 < 2 * s - 1 := by linarith
  -- From time `T` on, the error `t v t - k / (2 s - 1)` follows an averaging iteration whose
  -- steps `α` are at least `(2 s - 1) / (2 (t + 1))`, so they are not summable.
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * (1 - s) ^ 2 / (2 * s - 1) + 1)
  have hnT : ∀ n : ℕ, 1 ≤ ((n + T : ℕ) : ℝ) ∧
      2 * (1 - s) ^ 2 ≤ ((n + T : ℕ) : ℝ) * (2 * s - 1) := fun n ↦ by
    have h0 : 0 ≤ 2 * (1 - s) ^ 2 / (2 * s - 1) := by positivity
    have h2 : (T : ℝ) ≤ ((n + T : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left T n
    exact ⟨by linarith, (div_le_iff₀ hs0).1 (by linarith)⟩
  set α : ℕ → ℝ := fun n ↦ (((n + T : ℕ) : ℝ) * (2 * s - 1) - (1 - s) ^ 2) /
    (((n + T : ℕ) : ℝ) * (((n + T : ℕ) : ℝ) + 1))
  have hb := fun n ↦ step_bounds (hnT n).1 (hnT n).2
  have hpos : ∀ n, 0 < α n := fun n ↦ lt_of_lt_of_le (by positivity) (hb n).1
  have hsum : ¬Summable α := by
    intro h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (T + 1)).1 ?_)
    simpa [add_assoc] using (summable_mul_left_iff (show (2 * s - 1) / 2 ≠ 0 by positivity)).mp
      (h.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ (hb n).1)
  have hr : Tendsto (fun n : ℕ ↦ k / ((((n + T : ℕ) : ℝ) + 1) * α n) - k / (2 * s - 1)) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * s - 1 - (1 - s) ^ 2 / ((n + T : ℕ) : ℝ)) atTop
        (𝓝 (2 * s - 1)) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ((1 - s) ^ 2)).comp
        (tendsto_add_atTop_nat T)
      simpa using (tendsto_const_nhds (x := 2 * s - 1)).sub this
    have hmul : ∀ n : ℕ, (((n + T : ℕ) : ℝ) + 1) * α n =
        2 * s - 1 - (1 - s) ^ 2 / ((n + T : ℕ) : ℝ) := fun n ↦ (hb n).2.2
    simp_rw [hmul]
    simpa using ((tendsto_const_nhds (x := k)).div hlim hs0.ne').sub_const (k / (2 * s - 1))
  have hz := tendsto_zero_of_succ_eq_one_sub_smul_add_smul (E := ℝ)
    (z := fun n ↦ ((n + T : ℕ) : ℝ) * v (n + T) - k / (2 * s - 1))
    (.of_forall fun n ↦ (hpos n).le) (.of_forall fun n ↦ (hb n).2.1) hsum hr fun n ↦ by
      have := (hnT n).1
      rw [smul_eq_mul, smul_eq_mul, Nat.add_right_comm n 1 T, hv, Nat.cast_succ]
      exact scaled_step_eq (by linarith) (by simp only [α]; field_simp) (hpos n).ne'
  rw [← tendsto_add_atTop_iff_nat T]
  simpa using hz.add_const (k / (2 * s - 1))

/-- If `2 s ≤ 1`, `k > 0`, `v 0 ≥ 0` and `v (t + 1) = (1 - s / (t + 1)) ^ 2 * v t + k / (t + 1) ^ 2`
for every `t`, then `t * v t` tends to infinity: it grows at least like `k` times the harmonic
series. -/
theorem tendsto_natCast_mul_atTop_of_succ_eq {s k : ℝ} {v : ℕ → ℝ} (hs : 2 * s ≤ 1) (hk : 0 < k)
    (hv0 : 0 ≤ v 0) (hv : ∀ t : ℕ, v (t + 1) = (1 - s / (t + 1)) ^ 2 * v t + k / (t + 1) ^ 2) :
    Tendsto (fun t : ℕ ↦ t * v t) atTop atTop := by
  have hnonneg : ∀ t, 0 ≤ v t := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih => rw [hv]; positivity
  have key : ∀ t : ℕ, k * ∑ j ∈ range t, (1 / ((j : ℝ) + 1)) ≤ t * v t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have : (0 : ℝ) ≤ t := t.cast_nonneg
      have hgrow : (t : ℝ) ≤ (t + 1) * (1 - s / (t + 1)) ^ 2 := by
        rw [show ((t : ℝ) + 1) * (1 - s / (t + 1)) ^ 2 = (t + 1 - s) ^ 2 / (t + 1) by
          field_simp, le_div_iff₀ (by positivity)]
        nlinarith
      have hstep : (t + 1 : ℝ) * v (t + 1) =
          (t + 1) * (1 - s / (t + 1)) ^ 2 * v t + k * (1 / ((t : ℝ) + 1)) := by
        rw [hv]
        field_simp
      rw [sum_range_succ, mul_add]
      push_cast
      rw [hstep]
      nlinarith [mul_le_mul_of_nonneg_right hgrow (hnonneg t)]
  exact tendsto_atTop_mono key
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop hk)

/-! ### The iteration with independent noise -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a c θ x₀ : ℝ} {ξ x : ℕ → Ω → ℝ}

/-- One step of the iteration preserves measurability with respect to any `σ`-algebra for which
the noise term is measurable. -/
private theorem measurable_step {m : MeasurableSpace Ω}
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) {t : ℕ}
    (hxt : Measurable[m] (x t)) (hξt : Measurable[m] (ξ t)) : Measurable[m] (x (t + 1)) := by
  rw [show x (t + 1) = fun ω ↦ x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω) from
    funext (hx t)]
  fun_prop

/-- After `t + 1` steps the iterate depends only on `ξ 0, …, ξ t`. -/
private theorem measurable_natural (hξ : ∀ t, StronglyMeasurable (ξ t))
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) (t : ℕ) :
    Measurable[Filtration.natural ξ hξ t] (x (t + 1)) := by
  have hadapt := Filtration.stronglyAdapted_natural hξ
  induction t with
  | zero =>
    refine measurable_step hx ?_ (hadapt 0).measurable
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact measurable_const
  | succ t ih =>
    exact measurable_step hx (ih.mono ((Filtration.natural ξ hξ).mono t.le_succ) le_rfl)
      (hadapt (t + 1)).measurable

/-- The iterate `x t` is independent of the noise term `ξ t` that drives the next step, for
everywhere measurable noise. -/
private theorem indepFun_iterate_of_measurable (hξ : ∀ t, Measurable (ξ t))
    (hind : iIndepFun ξ P) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) (t : ℕ) :
    x t ⟂ᵢ[P] ξ t := by
  have := hind.isProbabilityMeasure
  cases t with
  | zero =>
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact indepFun_const_left _ _
  | succ t =>
    have hsm : ∀ t, StronglyMeasurable (ξ t) := fun t ↦ (hξ t).stronglyMeasurable
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (hind.indep_comap_natural_of_lt hsm t.lt_succ_self).symm
      (measurable_natural hsm hx0 hx t).comap_le

/-- The iterate `x t` is independent of the noise term `ξ t` that drives the next step. The noise
is replaced by measurable versions, which drive an iteration almost everywhere equal to `x`. -/
private theorem indepFun_iterate (hξ : ∀ t, AEMeasurable (ξ t) P)
    (hind : iIndepFun ξ P) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) (t : ℕ) :
    x t ⟂ᵢ[P] ξ t := by
  set η : ℕ → Ω → ℝ := fun t ↦ (hξ t).mk (ξ t)
  have hη : ∀ t, ξ t =ᵐ[P] η t := fun t ↦ (hξ t).ae_eq_mk
  let y : ℕ → Ω → ℝ := fun t ↦ Nat.rec (motive := fun _ ↦ Ω → ℝ) (fun _ ↦ x₀)
    (fun t yt ω ↦ yt ω - c / (t + 1) * (a * (yt ω - θ) + η t ω)) t
  have hxy : ∀ t, x t =ᵐ[P] y t := by
    intro t
    induction t with
    | zero => exact .of_forall hx0
    | succ t ih =>
      filter_upwards [ih, hη t] with ω h1 h2
      rw [hx, h1, h2]
  exact (indepFun_iterate_of_measurable (fun t ↦ (hξ t).measurable_mk) (hind.congr hη)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) t).congr (hxy t).symm (hη t).symm

/-- The iterates are square-integrable when the noise is. -/
private theorem memLp_iterate [IsFiniteMeasure P] (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) (t : ℕ) :
    MemLp (x t) 2 P := by
  induction t with
  | zero =>
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact memLp_const x₀
  | succ t ih =>
    rw [show x (t + 1) = x t - fun ω ↦ c / (t + 1) * (a * (x t ω - θ) + ξ t ω) from
      funext (hx t)]
    exact ih.sub ((((ih.sub (memLp_const θ)).const_mul a).add (hL2 t)).const_mul _)

/-- **The variance recursion.** For the iteration `x (t + 1) = x t - c / (t + 1) * (a * (x t - θ)
+ ξ t)` from a deterministic start, with independent square-integrable noise terms,
`Var[x (t + 1)] = (1 - c a / (t + 1)) ^ 2 Var[x t] + (c / (t + 1)) ^ 2 Var[ξ t]`. -/
theorem variance_succ_eq (hind : iIndepFun ξ P) (hL2 : ∀ t, MemLp (ξ t) 2 P) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) (t : ℕ) :
    Var[x (t + 1); P] =
      (1 - c * a / (t + 1)) ^ 2 * Var[x t; P] + (c / (t + 1)) ^ 2 * Var[ξ t; P] := by
  have := hind.isProbabilityMeasure
  set q : ℝ := 1 - c * a / (t + 1)
  set p : ℝ := -(c / (t + 1))
  have hxt := memLp_iterate hL2 hx0 hx t
  have hsplit : x (t + 1) =
      fun ω ↦ ((fun ω ↦ q * x t ω) + (fun ω ↦ p * ξ t ω)) ω + c * a * θ / (t + 1) := by
    funext ω
    rw [hx]
    simp only [Pi.add_apply, q, p]
    ring
  have hindep : (fun ω ↦ q * x t ω) ⟂ᵢ[P] (fun ω ↦ p * ξ t ω) :=
    (indepFun_iterate (fun t ↦ (hL2 t).aestronglyMeasurable.aemeasurable) hind hx0 hx t).comp
      (measurable_const_mul q) (measurable_const_mul p)
  rw [hsplit, variance_add_const ((hxt.const_mul q).add ((hL2 t).const_mul p)).aestronglyMeasurable,
    hindep.variance_add (hxt.const_mul q) ((hL2 t).const_mul p), variance_const_mul,
    variance_const_mul, neg_sq]

/-- **The scaled variance with the gains `c / (t + 1)`.** If `2 c a > 1`, the variance of the
iterate, scaled by `t`, tends to `c ^ 2 σ ^ 2 / (2 c a - 1)`, where `σ ^ 2` is the common variance
of the independent noise terms. -/
theorem tendsto_natCast_mul_variance {σ : ℝ} (hca : 1 < 2 * (c * a))
    (hind : iIndepFun ξ P) (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hvar : ∀ t, Var[ξ t; P] = σ ^ 2) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) :
    Tendsto (fun t : ℕ ↦ t * Var[x t; P]) atTop (𝓝 (c ^ 2 * σ ^ 2 / (2 * (c * a) - 1))) :=
  tendsto_natCast_mul_nhds_of_succ_eq hca fun t ↦ by
    rw [variance_succ_eq hind hL2 hx0 hx, hvar, div_pow, div_mul_eq_mul_div]

/-- **The scaled variance diverges for small gains.** If `2 c a ≤ 1`, `c ≠ 0` and the independent
noise terms have a common variance `σ ^ 2 > 0`, the variance of the iterate, scaled by `t`, tends
to infinity. -/
theorem tendsto_natCast_mul_variance_atTop {σ : ℝ}
    (hca : 2 * (c * a) ≤ 1) (hc : c ≠ 0) (hσ : σ ≠ 0) (hind : iIndepFun ξ P)
    (hL2 : ∀ t, MemLp (ξ t) 2 P)
    (hvar : ∀ t, Var[ξ t; P] = σ ^ 2) (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = x t ω - c / (t + 1) * (a * (x t ω - θ) + ξ t ω)) :
    Tendsto (fun t : ℕ ↦ t * Var[x t; P]) atTop atTop :=
  tendsto_natCast_mul_atTop_of_succ_eq hca (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hσ))
    (variance_nonneg _ _) fun t ↦ by
      rw [variance_succ_eq hind hL2 hx0 hx, hvar, div_pow, div_mul_eq_mul_div]

/-! ### Comparison with averaging -/

/-- For `2 c a ≠ 1`, the value `c ^ 2 σ ^ 2 / (2 c a - 1)` is the algebraic solution of the scalar
Lyapunov equation `(c a - 1/2) V + V (c a - 1/2) = c σ ^ 2 c`. It is the limit of the scaled
variance only when `2 c a > 1` (`tendsto_natCast_mul_variance`); for `2 c a < 1` it is negative
and the scaled variance diverges. -/
theorem lyapunov_sq_mul_sq_div {σ : ℝ} (hca : 2 * (c * a) ≠ 1) :
    (c * a - 1 / 2) * (c ^ 2 * σ ^ 2 / (2 * (c * a) - 1)) +
      c ^ 2 * σ ^ 2 / (2 * (c * a) - 1) * (c * a - 1 / 2) = c * σ ^ 2 * c := by
  have h : 2 * (c * a) - 1 ≠ 0 := sub_ne_zero.2 hca
  rw [show ∀ V : ℝ, (c * a - 1 / 2) * V + V * (c * a - 1 / 2) = (2 * (c * a) - 1) * V from
    fun V ↦ by ring, mul_div_cancel₀ _ h]
  ring

/-- **Averaging beats the gains `c / (t + 1)`.** If `2 c a > 1`, the limit
`c ^ 2 σ ^ 2 / (2 c a - 1)` of the scaled variance is at least `σ ^ 2 / a ^ 2`, which for a stable
slope `a > 0` is the asymptotic variance of the averaged iterate. -/
theorem sq_div_sq_le_sq_mul_sq_div {σ : ℝ} (hca : 1 < 2 * (c * a)) :
    σ ^ 2 / a ^ 2 ≤ c ^ 2 * σ ^ 2 / (2 * (c * a) - 1) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hca; linarith
  have h0 : 0 < 2 * (c * a) - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith [mul_nonneg (sq_nonneg σ) (sq_nonneg (c * a - 1))]

/-- **Only the tuned gain matches averaging.** For `σ ≠ 0`, the value `c ^ 2 σ ^ 2 / (2 c a - 1)`
equals `σ ^ 2 / a ^ 2` exactly when `c = a⁻¹`. For `a > 0` and `2 c a > 1` these are the
asymptotic variances of the gains `c / (t + 1)` and of the averaged iterate. -/
theorem sq_mul_sq_div_eq_sq_div_sq_iff {σ : ℝ} (hσ : σ ≠ 0) :
    c ^ 2 * σ ^ 2 / (2 * (c * a) - 1) = σ ^ 2 / a ^ 2 ↔ c = a⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hσ]
  rw [← mul_eq_one_iff_eq_inv₀ ha]
  rcases eq_or_ne (2 * (c * a) - 1) 0 with h | h
  · have hca : c * a ≠ 1 := by intro h'; rw [h'] at h; norm_num at h
    rw [h, div_zero, eq_comm, div_eq_zero_iff]
    simp [hσ, ha, hca]
  · rw [div_eq_div_iff h (by positivity)]
    constructor
    · intro heq
      have : σ ^ 2 * (c * a - 1) ^ 2 = 0 := by linear_combination heq
      simpa [hσ, sub_eq_zero] using this
    · intro h1
      linear_combination σ ^ 2 * (c * a - 1) * h1

end TauCeti.StochasticApproximation
