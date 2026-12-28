/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: it supplies
-- `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`, `TauCeti.ofReal_setAverage_norm_rpow`
-- and `TauCeti.laverage_enorm_add_le`, used only in proofs.
-- `TauCeti.MeasureTheory.Covering.Vitali` is imported privately: it supplies
-- `TauCeti.mul_measure_biUnion_ball_le_lintegral`, used only in the covering reduction.
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.PowerMean

/-!
# The uncentred maximal function

The **uncentred Hardy–Littlewood maximal function** of `f` is

`M_u f x = sup_{B ∋ x} ⨍_B ‖f‖`,

the supremum of the averages of `‖f‖` over all open balls containing `x`, centred anywhere
(`TauCeti.uncenteredMaximalFunction`). It dominates the centred maximal function
`TauCeti.maximalFunction`, whose balls are centred at `x`, and for an additive Haar measure on a
real normed space of dimension `n` it is at most `2ⁿ` times it: a ball of radius `r` containing
`x` lies in the ball of radius `2r` about `x`, whose measure is `2ⁿ` times larger. So the two
maximal functions are pointwise comparable, and the weak type `(1, 1)` and strong type `(p, p)`
bounds of the centred maximal function transfer to the uncentred one with an extra factor `2ⁿ`.

The constant `2ⁿ` is the right order in dimension one: for `f = 1_{[0, 1]}` on `ℝ` and `x > 1`
the centred maximal function is `1 / (2x)`, while the balls `(0, x + ε)` give the uncentred one
the value `1 / x`.

## Main declarations

* `TauCeti.uncenteredMaximalFunction`: the uncentred maximal function, with
  `TauCeti.setLAverage_le_uncenteredMaximalFunction`, `TauCeti.uncenteredMaximalFunction_le` and
  `TauCeti.lt_uncenteredMaximalFunction_iff` as its interface, and
  `TauCeti.setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction` for integrals over balls.
* `TauCeti.setLIntegral_closedBall_le_measure_mul_uncenteredMaximalFunction`,
  `TauCeti.setLAverage_closedBall_le_uncenteredMaximalFunction`: closed balls containing `x` give
  the same bounds, by approximation from outside with open balls.
* `TauCeti.lowerSemicontinuous_uncenteredMaximalFunction`,
  `TauCeti.measurable_uncenteredMaximalFunction`: the superlevel sets of `M_u f` are open, so it is
  Borel measurable.
* `TauCeti.mul_measure_lt_uncenteredMaximalFunction_le_lintegral`: the Vitali covering reduction
  of a bound `s ν({M_u f > t}) ≤ ∫ g dμ`, for a measure `ν` whose null open balls are `μ`-null,
  to an estimate on each ball on which the average of `‖f‖ₑ` exceeds `t`.
* `TauCeti.maximalFunction_le_uncenteredMaximalFunction`: `M f ≤ M_u f`.
* `TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup`: the pointwise bound `M_u f ≤ ‖f‖_∞`.
* `TauCeti.eLpNorm_top_uncenteredMaximalFunction_le`: `‖M_u f‖_∞ ≤ ‖f‖_∞` for every measure
  on a space with measurable open sets.
* `TauCeti.uncenteredMaximalFunction_const_le`, `TauCeti.uncenteredMaximalFunction_const`:
  `M_u c ≤ ‖c‖ₑ` for a constant `c`, with equality for an open positive, locally finite measure.
* `TauCeti.uncenteredMaximalFunction_mono_ae`: `M_u f ≤ M_u g` when `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere.
* `TauCeti.uncenteredMaximalFunction_congr_ae`, `TauCeti.uncenteredMaximalFunction_enorm`: `M_u f`
  depends only on `‖f‖ₑ` up to null sets.
* `TauCeti.uncenteredMaximalFunction_add_le`: subadditivity, `M_u (g + h) ≤ M_u g + M_u h`.
* `TauCeti.abs_toReal_uncenteredMaximalFunction_sub_le`: its consequence
  `|M_u f - M_u g| ≤ M_u (f - g)` where `M_u f` and `M_u (f - g)` are finite.
* `TauCeti.uncenteredMaximalFunction_const_smul`: homogeneity, `M_u (c • f) = ‖c‖ₑ M_u f` for
  a scalar `c` of finite enorm.
* `TauCeti.uncenteredMaximalFunction_tsum_rpow_rpow_inv_le`: countable subadditivity of
  `f ↦ (M_u (f ^ p)) ^ (1 / p)` for `1 ≤ p` and a.e. measurable functions with values in `ℝ≥0∞`.
* `TauCeti.uncenteredMaximalFunction_tsum_le`: the case `p = 1`,
  `M_u (∑ᵢ fᵢ) ≤ ∑ᵢ M_u fᵢ` for a.e. measurable functions `fᵢ` with values in `ℝ≥0∞`.
* `TauCeti.lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero`: if `M_u f` vanishes at
  one point, then `‖f‖ₑ` has integral zero, provided the balls about that point have finite
  measure.
* `TauCeti.ae_enorm_lt_top_of_uncenteredMaximalFunction_ne_top`: if `‖f‖ₑ` is a.e.
  measurable and `M_u f` is finite at one point, then `‖f‖ₑ` is finite almost everywhere, under the
  same condition on the balls.
* `TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction`: `M_u f ≤ 2ⁿ M f` for an
  additive Haar measure.
* `TauCeti.ae_uncenteredMaximalFunction_lt_top_of_eLpNorm_ne_top`: `M_u f` is finite almost
  everywhere for `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`.
* `TauCeti.uncenteredMaximalFunction_lt_top_of_tendsto_setAverage_norm_sub`: `M_u g` is finite at
  every Lebesgue point of a function `g ∈ Lᵖ`, `1 ≤ p ≤ ∞`.
* `TauCeti.ofReal_setAverage_norm_rpow_le_two_pow_mul_maximalFunction`: the consequence
  `⨍_B ‖h‖ ^ k ≤ 2ⁿ M(‖h‖ ^ k)(x)` for every ball `B ∋ x`.

## References

* E. Stein, *Harmonic Analysis*, Chapter I.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Section 2.1,
  and Section 7.5 for the subadditivity of `f ↦ (M_u (f ^ p)) ^ (1 / p)`.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {μ : Measure X}
  {f : X → F} {x y : X} {r : ℝ} {a t : ℝ≥0∞}

/-- The **uncentred Hardy–Littlewood maximal function** of `f` with respect to `μ`: the supremum
of the averages of `‖f‖ₑ` over the open balls containing `x`. -/
noncomputable def uncenteredMaximalFunction (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (r : ℝ) (_ : x ∈ ball y r), ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ

theorem uncenteredMaximalFunction_def (μ : Measure X) (f : X → F) (x : X) :
    uncenteredMaximalFunction μ f x = ⨆ (y : X) (r : ℝ) (_ : x ∈ ball y r),
      ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ :=
  (rfl)

/-- The average over a ball containing `x` is at most the uncentred maximal function at `x`. -/
theorem setLAverage_le_uncenteredMaximalFunction (μ : Measure X) (f : X → F) (hx : x ∈ ball y r) :
    ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ ≤ uncenteredMaximalFunction μ f x :=
  le_iSup₂_of_le y r (le_iSup (fun _ : x ∈ ball y r => ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ) hx)

/-- The integral of `‖f‖ₑ` over a ball of finite measure containing `x` is at most the measure of
the ball times the uncentred maximal function at `x`. -/
theorem setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction (hμ : μ (ball y r) ≠ ∞)
    (hx : x ∈ ball y r) :
    ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ ≤ μ (ball y r) * uncenteredMaximalFunction μ f x := by
  rw [← measure_mul_setLAverage _ hμ]
  gcongr
  exact setLAverage_le_uncenteredMaximalFunction μ f hx

/-- The integral of `‖f‖ₑ` over a closed ball containing `x` is at most the measure of the closed
ball times the uncentred maximal function at `x`, provided some open ball of larger radius about
the same centre has finite measure. The closed ball is the intersection of the open balls of
larger radius, all of which contain `x`. -/
theorem setLIntegral_closedBall_le_measure_mul_uncenteredMaximalFunction [OpensMeasurableSpace X]
    (hμ : ∃ ρ > r, μ (ball y ρ) ≠ ∞) (hx : x ∈ closedBall y r) :
    ∫⁻ z in closedBall y r, ‖f z‖ₑ ∂μ ≤
      μ (closedBall y r) * uncenteredMaximalFunction μ f x := by
  obtain ⟨ρ₀, hρ₀, hfin⟩ := hμ
  rcases eq_or_ne (μ (closedBall y r)) 0 with h0 | h0
  · simp [setLIntegral_measure_zero _ _ h0]
  have hlim : Tendsto (fun ρ => μ (ball y ρ) * uncenteredMaximalFunction μ f x) (𝓝[>] r)
      (𝓝 (μ (closedBall y r) * uncenteredMaximalFunction μ f x)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl h0)
    rw [← biInter_gt_ball]
    exact tendsto_measure_biInter_gt (s := fun ρ => ball y ρ)
      (fun _ _ => measurableSet_ball.nullMeasurableSet) (fun _ _ _ hij => ball_subset_ball hij)
      ⟨ρ₀, hρ₀, hfin⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  calc ∫⁻ z in closedBall y r, ‖f z‖ₑ ∂μ ≤ ∫⁻ z in ball y ρ, ‖f z‖ₑ ∂μ :=
        lintegral_mono_set (closedBall_subset_ball hρ.1)
    _ ≤ μ (ball y ρ) * uncenteredMaximalFunction μ f x :=
        setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction
          (ne_top_of_le_ne_top hfin (measure_mono (ball_subset_ball hρ.2.le)))
          (mem_ball.2 ((mem_closedBall.1 hx).trans_lt hρ.1))

/-- The average over a closed ball containing `x` is at most the uncentred maximal function at
`x`, provided some open ball of larger radius about the same centre has finite measure. So, for a
measure that is finite on balls, replacing the open balls by closed balls in the definition of
`M_u f` does not increase it. -/
theorem setLAverage_closedBall_le_uncenteredMaximalFunction [OpensMeasurableSpace X]
    (hμ : ∃ ρ > r, μ (ball y ρ) ≠ ∞) (hx : x ∈ closedBall y r) :
    ⨍⁻ z in closedBall y r, ‖f z‖ₑ ∂μ ≤ uncenteredMaximalFunction μ f x := by
  rw [setLAverage_eq]
  exact ENNReal.div_le_of_le_mul' (setLIntegral_closedBall_le_measure_mul_uncenteredMaximalFunction
    hμ hx)

/-- A bound for the averages over all balls containing `x` bounds the uncentred maximal function
at `x`. -/
theorem uncenteredMaximalFunction_le
    (h : ∀ y r, x ∈ ball y r → ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ ≤ a) :
    uncenteredMaximalFunction μ f x ≤ a :=
  iSup₂_le fun y r => iSup_le (h y r)

/-- The uncentred maximal function exceeds `t` at `x` exactly when the average over some ball
containing `x` does. -/
theorem lt_uncenteredMaximalFunction_iff :
    t < uncenteredMaximalFunction μ f x ↔
      ∃ y r, x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ := by
  simp only [uncenteredMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- The superlevel sets of the uncentred maximal function are open, each being a union of open
balls. No hypothesis on `μ` or `f` is needed. -/
theorem lowerSemicontinuous_uncenteredMaximalFunction (μ : Measure X) (f : X → F) :
    LowerSemicontinuous (uncenteredMaximalFunction μ f) := by
  intro x t ht
  obtain ⟨y, r, hx, hlt⟩ := lt_uncenteredMaximalFunction_iff.1 ht
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact hlt.trans_le (setLAverage_le_uncenteredMaximalFunction μ f hz)

/-- The uncentred maximal function is Borel measurable, being lower semicontinuous. -/
@[fun_prop]
theorem measurable_uncenteredMaximalFunction [OpensMeasurableSpace X] (μ : Measure X)
    (f : X → F) : Measurable (uncenteredMaximalFunction μ f) :=
  (lowerSemicontinuous_uncenteredMaximalFunction μ f).measurable

/-- **Covering reduction for the superlevel sets of the uncentred maximal function.** Let `ν` be a
measure such that every `ν`-null open ball is `μ`-null, and let `τ > 3`. If every ball `B(y, r)`
with `0 < r` on which the
`μ`-average of `‖f‖ₑ` exceeds `t` satisfies `s * ν (B(y, τ * r)) ≤ ∫⁻ z in B(y, r), g z ∂μ`,
then `s * ν {M_u f > t} ≤ ∫⁻ z, g z ∂μ`. The superlevel set is the union of these balls, so this
is the Vitali covering estimate `TauCeti.mul_measure_biUnion_ball_le_lintegral`; it reduces
unweighted (`ν = μ`) and weighted (`ν = μ.withDensity w`) weak-type bounds for `M_u` to
estimates on single balls. -/
theorem mul_measure_lt_uncenteredMaximalFunction_le_lintegral [OpensMeasurableSpace X]
    {ν : Measure X} {τ : ℝ} (hτ : 3 < τ) (hμν : ∀ y r, ν (ball y r) = 0 → μ (ball y r) = 0)
    (f : X → F) {s : ℝ≥0∞} {g : X → ℝ≥0∞}
    (hball : ∀ y r, 0 < r → t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (τ * r)) ≤ ∫⁻ z in ball y r, g z ∂μ) :
    s * ν {x | t < uncenteredMaximalFunction μ f x} ≤ ∫⁻ z, g z ∂μ := by
  let I : Set (X × ℝ) := {p | t < ⨍⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ}
  have hU : {x | t < uncenteredMaximalFunction μ f x} = ⋃ p ∈ I, ball p.1 p.2 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Prod.exists,
      lt_uncenteredMaximalFunction_iff, I]
    exact ⟨fun ⟨y, r, hx, ht⟩ ↦ ⟨y, r, ht, hx⟩, fun ⟨y, r, ht, hx⟩ ↦ ⟨y, r, hx, ht⟩⟩
  have hr (p : X × ℝ) (hp : p ∈ I) : 0 < p.2 :=
    nonempty_ball.1 (nonempty_of_measure_ne_zero (measure_pos_of_lt_setLAverage hp).ne')
  rw [hU]
  refine mul_measure_biUnion_ball_le_lintegral (I := I) (c := Prod.fst) (r := Prod.snd) hτ
    (fun p hp ↦ hball p.1 p.2 (hr p hp) hp) fun p hp ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_
  exact (measure_pos_of_lt_setLAverage hp).ne' <| measure_mono_null
    (ball_subset_ball (by nlinarith [hr p hp])) (hμν p.1 (τ * p.2) h0)

/-- The centred maximal function is at most the uncentred one. -/
theorem maximalFunction_le_uncenteredMaximalFunction (μ : Measure X) (f : X → F) (x : X) :
    maximalFunction μ f x ≤ uncenteredMaximalFunction μ f x :=
  maximalFunction_le fun _ hr => setLAverage_le_uncenteredMaximalFunction μ f (mem_ball_self hr)

/-- The `L^∞` endpoint of the uncentred maximal function: it is bounded by the essential supremum
of `‖f‖`, with constant `1`. -/
theorem uncenteredMaximalFunction_le_eLpNormEssSup (μ : Measure X) (f : X → F) (x : X) :
    uncenteredMaximalFunction μ f x ≤ eLpNormEssSup f μ := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact uncenteredMaximalFunction_le fun _ _ _ => setLAverage_le_essSup _ _

/-- The norm bound `‖M_u f‖_∞ ≤ ‖f‖_∞` holds for every measure on a space with measurable
open sets. -/
theorem eLpNorm_top_uncenteredMaximalFunction_le [OpensMeasurableSpace X] [TopologicalSpace F]
    (f : X → F) :
    eLpNorm (uncenteredMaximalFunction μ f) ∞ μ ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  rw [eLpNorm_exponent_top (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable,
    eLpNorm_exponent_top hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rw [eNorm_eq_self]
  exact uncenteredMaximalFunction_le_eLpNormEssSup μ f x

/-- The uncentred maximal function of a constant is at most its extended norm. No hypothesis on `μ`
is needed. -/
theorem uncenteredMaximalFunction_const_le (μ : Measure X) (c : F) (x : X) :
    uncenteredMaximalFunction μ (fun _ => c) x ≤ ‖c‖ₑ :=
  (uncenteredMaximalFunction_le_eLpNormEssSup μ _ x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ => le_rfl))

/-- The uncentred maximal function of a constant is its extended norm for any open positive,
locally finite measure, as for the centred maximal function (`TauCeti.maximalFunction_const`). -/
@[simp]
theorem uncenteredMaximalFunction_const (μ : Measure X) [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] (c : F) (x : X) :
    uncenteredMaximalFunction μ (fun _ => c) x = ‖c‖ₑ :=
  le_antisymm (uncenteredMaximalFunction_const_le μ c x)
    ((maximalFunction_const μ c x).symm.le.trans
      (maximalFunction_le_uncenteredMaximalFunction μ _ x))

/-- If `‖f‖ₑ ≤ ‖g‖ₑ` almost everywhere, then `M_u f ≤ M_u g`. -/
theorem uncenteredMaximalFunction_mono_ae {G : Type*} [ENorm G] {g : X → G}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    uncenteredMaximalFunction μ f x ≤ uncenteredMaximalFunction μ g x :=
  uncenteredMaximalFunction_le fun _ _ hx =>
    (setLAverage_mono_ae _ h).trans (setLAverage_le_uncenteredMaximalFunction μ g hx)

/-- The uncentred maximal function depends only on the extended norm of `f` up to `μ`-null sets. -/
theorem uncenteredMaximalFunction_congr_ae {G : Type*} [ENorm G] {g : X → G}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    uncenteredMaximalFunction μ f x = uncenteredMaximalFunction μ g x := by
  simp only [uncenteredMaximalFunction_def]
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
    laverage_congr (ae_restrict_of_ae h)

/-- Replacing a function by its extended norm leaves its uncentred maximal function unchanged. -/
@[simp]
theorem uncenteredMaximalFunction_enorm (μ : Measure X) (f : X → F) :
    uncenteredMaximalFunction μ (fun x => ‖f x‖ₑ) = uncenteredMaximalFunction μ f :=
  funext fun _ => uncenteredMaximalFunction_congr_ae (.of_forall fun _ => by simp)

/-- If the uncentred maximal function of `f` vanishes at a single point, then `‖f‖ₑ` has integral
zero, provided the balls about that point have finite measure: these balls exhaust the space, and
the average of `‖f‖ₑ` over each of them vanishes. No measurability of `f` is needed. -/
theorem lintegral_enorm_eq_zero_of_uncenteredMaximalFunction_eq_zero {f : X → F} {x₀ : X}
    (hball : ∀ r, μ (ball x₀ r) ≠ ∞) (hx₀ : uncenteredMaximalFunction μ f x₀ = 0) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← setLIntegral_univ, ← iUnion_ball_nat_succ x₀]
  refine (lintegral_iUnion_le _ _).trans (tsum_eq_zero_iff.2 fun n => ?_).le
  have hav : ⨍⁻ y in ball x₀ (n + 1), ‖f y‖ₑ ∂μ = 0 :=
    le_antisymm (hx₀ ▸ setLAverage_le_uncenteredMaximalFunction μ f
      (mem_ball_self (by positivity))) zero_le
  rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at hav
  exact hav.resolve_right (hball _)

/-- If `‖f‖ₑ` is a.e. measurable and the uncentred maximal function of `f` is finite at a single
point, then `‖f‖ₑ` is finite almost everywhere, provided the balls about that point have finite
measure. -/
theorem ae_enorm_lt_top_of_uncenteredMaximalFunction_ne_top {f : X → F} {x₀ : X}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) (hball : ∀ r, μ (ball x₀ r) ≠ ∞)
    (hx₀ : uncenteredMaximalFunction μ f x₀ ≠ ∞) : ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ := by
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_ball_nat_succ x₀, ae_restrict_iUnion_iff]
  exact fun n ↦ ae_lt_top' hf.restrict <| ne_top_of_le_ne_top (ENNReal.mul_ne_top (hball _) hx₀)
    (setLIntegral_ball_le_measure_mul_uncenteredMaximalFunction (hball _)
      (mem_ball_self (by positivity)))

/-- The uncentred maximal function is subadditive. Only the norm of the first summand need be
measurable. -/
theorem uncenteredMaximalFunction_add_le {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]
    {g h : X → G} (hg : AEMeasurable (fun z => ‖g z‖ₑ) μ) (x : X) :
    uncenteredMaximalFunction μ (g + h) x ≤
      uncenteredMaximalFunction μ g x + uncenteredMaximalFunction μ h x :=
  uncenteredMaximalFunction_le fun _ _ hx => (laverage_enorm_add_le hg.restrict).trans <|
    add_le_add (setLAverage_le_uncenteredMaximalFunction μ g hx)
      (setLAverage_le_uncenteredMaximalFunction μ h hx)

/-- The uncentred maximal function is homogeneous: a scalar factor `c` of finite enorm comes out as
`‖c‖ₑ`. -/
@[simp]
theorem uncenteredMaximalFunction_const_smul {𝕜 : Type*} [ENorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] {c : 𝕜} (hc : ‖c‖ₑ ≠ ∞) (f : X → F) (x : X) :
    uncenteredMaximalFunction μ (c • f) x = ‖c‖ₑ * uncenteredMaximalFunction μ f x := by
  rw [uncenteredMaximalFunction_def, uncenteredMaximalFunction_def]
  simp only [Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  exact iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦
    laverage_const_mul hc _

/-- **Minkowski's inequality for the uncentred maximal function**: for `1 ≤ p` the operator
`f ↦ (M_u (f ^ p)) ^ (1 / p)` is countably subadditive on a.e. measurable functions with values in
`ℝ≥0∞`. -/
theorem uncenteredMaximalFunction_tsum_rpow_rpow_inv_le {ι : Type*} [Countable ι]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ} (hp : 1 ≤ p) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ (∑' i, f i y) ^ p) x ^ p⁻¹ ≤
      ∑' i, uncenteredMaximalFunction μ (fun y ↦ f i y ^ p) x ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [ENNReal.rpow_inv_le_iff hp0]
  refine uncenteredMaximalFunction_le fun y r hx ↦ ?_
  simp only [eNorm_eq_self]
  rw [← ENNReal.rpow_inv_le_iff hp0]
  refine (laverage_tsum_rpow_rpow_inv_le (fun i ↦ (hf i).restrict) hp).trans
    (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hp0.le))
  simpa only [eNorm_eq_self] using
    setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ f i z ^ p) hx

/-- **Countable subadditivity of the uncentred maximal function**: `M_u (∑ᵢ fᵢ) ≤ ∑ᵢ M_u fᵢ` for a
countable family of a.e. measurable functions with values in `ℝ≥0∞`. -/
theorem uncenteredMaximalFunction_tsum_le {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) (x : X) :
    uncenteredMaximalFunction μ (fun y ↦ ∑' i, f i y) x ≤
      ∑' i, uncenteredMaximalFunction μ (f i) x := by
  simpa using uncenteredMaximalFunction_tsum_rpow_rpow_inv_le hf le_rfl x

/-- At a point where `M_u f` and `M_u (f - g)` are finite, the real values of `M_u f` and `M_u g`
differ by at most the real value of `M_u (f - g)`. -/
theorem abs_toReal_uncenteredMaximalFunction_sub_le {G : Type*} [SeminormedAddCommGroup G]
    {f g : X → G} (hf : AEMeasurable (fun z => ‖f z‖ₑ) μ) (hg : AEMeasurable (fun z => ‖g z‖ₑ) μ)
    (hfx : uncenteredMaximalFunction μ f x ≠ ∞)
    (hfgx : uncenteredMaximalFunction μ (f - g) x ≠ ∞) :
    |(uncenteredMaximalFunction μ f x).toReal - (uncenteredMaximalFunction μ g x).toReal| ≤
      (uncenteredMaximalFunction μ (f - g) x).toReal := by
  have hgf : uncenteredMaximalFunction μ (g - f) x = uncenteredMaximalFunction μ (f - g) x :=
    uncenteredMaximalFunction_congr_ae (.of_forall fun z => by
      simp only [Pi.sub_apply, eNorm_sub_rev])
  have h₁ : uncenteredMaximalFunction μ f x ≤
      uncenteredMaximalFunction μ g x + uncenteredMaximalFunction μ (f - g) x := by
    simpa only [add_sub_cancel] using uncenteredMaximalFunction_add_le (h := f - g) hg x
  have h₂ : uncenteredMaximalFunction μ g x ≤
      uncenteredMaximalFunction μ f x + uncenteredMaximalFunction μ (f - g) x := by
    simpa only [add_sub_cancel, hgf] using uncenteredMaximalFunction_add_le (h := g - f) hf x
  have hgx := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfx, hfgx⟩) h₂
  rw [abs_sub_le_iff]
  exact ⟨by linarith [ENNReal.toReal_le_add h₁ hgx hfgx],
    by linarith [ENNReal.toReal_le_add h₂ hfx hfgx]⟩

end PseudoMetricSpace

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F]

/-- **The uncentred maximal function is at most `2ⁿ` times the centred one**, for an additive Haar
measure on a real normed space of dimension `n`: a ball of radius `r` containing `x` lies in the
ball of radius `2r` about `x`, whose measure is `2ⁿ` times larger. -/
theorem uncenteredMaximalFunction_le_two_pow_mul_maximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E → F) (x : E) :
    uncenteredMaximalFunction μ f x ≤ 2 ^ finrank ℝ E * maximalFunction μ f x := by
  refine uncenteredMaximalFunction_le fun y r hx => ?_
  have hr : 0 < r := pos_of_mem_ball hx
  have hsub : ball y r ⊆ ball x (2 * r) := fun z hz => mem_ball.2 <| by
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < r + r := add_lt_add (mem_ball.1 hz) (mem_ball'.1 hx)
      _ = 2 * r := by ring
  have hvol : μ (ball x (2 * r)) = 2 ^ finrank ℝ E * μ (ball y r) := by
    rw [Measure.addHaar_ball_of_pos μ x (by positivity), Measure.addHaar_ball_of_pos μ y hr,
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, mul_assoc]
  calc ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ
      ≤ μ (ball x (2 * r)) / μ (ball y r) * ⨍⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne
    _ ≤ 2 ^ finrank ℝ E * maximalFunction μ f x := by
        rw [hvol, ENNReal.mul_div_cancel_right (Metric.measure_ball_pos μ y hr).ne'
          measure_ball_lt_top.ne]
        gcongr
        exact setLAverage_le_maximalFunction μ f x (by positivity)

/-- For `x` in a ball `B` and `k ≥ 0`, the average of `‖h‖ ^ k` over `B` is at most `2ⁿ` times the
maximal function of `‖h‖ₑ ^ k` at `x`, for an additive Haar measure on a real normed space of
dimension `n`. No integrability is assumed: otherwise the average vanishes. -/
theorem ofReal_setAverage_norm_rpow_le_two_pow_mul_maximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] {h : E → G} {k : ℝ} (hk : 0 ≤ k)
    {x y : E} {r : ℝ} (hx : x ∈ ball y r) :
    ENNReal.ofReal (⨍ z in ball y r, ‖h z‖ ^ k ∂μ) ≤
      2 ^ finrank ℝ E * maximalFunction μ (fun z => ‖h z‖ₑ ^ k) x := by
  by_cases hi : IntegrableOn (fun z => ‖h z‖ ^ k) (ball y r) μ
  · rw [ofReal_setAverage_norm_rpow hk hi]
    simpa only [eNorm_eq_self] using
      (setLAverage_le_uncenteredMaximalFunction μ (fun z => ‖h z‖ₑ ^ k) hx).trans
        (uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ (fun z => ‖h z‖ₑ ^ k) x)
  · rw [setAverage_eq, integral_undef hi, smul_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- The uncentred maximal function of a function with finite `Lᵖ` seminorm, `1 ≤ p ≤ ∞`, is finite
almost everywhere, for an additive Haar measure. This is the uncentred form of
`TauCeti.ae_maximalFunction_lt_top_of_eLpNorm_ne_top`. -/
theorem ae_uncenteredMaximalFunction_lt_top_of_eLpNorm_ne_top [TopologicalSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E → F) {p : ℝ≥0∞} (hf_top : eLpNorm f p μ ≠ ∞) (hp : 1 ≤ p) :
    ∀ᵐ x ∂μ, uncenteredMaximalFunction μ f x < ∞ := by
  filter_upwards [ae_maximalFunction_lt_top_of_eLpNorm_ne_top μ f hf_top hp] with x hx
  exact (uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ f x).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hx)

/-- **The uncentred maximal function is finite at Lebesgue points of `Lᵖ` functions**, for
`1 ≤ p ≤ ∞`: if `g ∈ Lᵖ` and the averages of `‖g - v‖` over the balls `B(x, r)` tend to `0` as
`r → 0⁺`, then `M_u g x < ∞`. This is the uncentred form of
`TauCeti.maximalFunction_lt_top_of_tendsto_setAverage_norm_sub`. -/
theorem uncenteredMaximalFunction_lt_top_of_tendsto_setAverage_norm_sub (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : Type*} [NormedAddCommGroup G] {g : E → G} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hg : MemLp g p μ) {x : E} {v : G}
    (hx : Tendsto (fun r => ⨍ y in ball x r, ‖g y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    uncenteredMaximalFunction μ g x < ∞ :=
  (uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ g x).trans_lt
    (ENNReal.mul_lt_top (by finiteness) (maximalFunction_lt_top_of_tendsto_setAverage_norm_sub
      μ hp hg hx))

end Haar

end TauCeti
