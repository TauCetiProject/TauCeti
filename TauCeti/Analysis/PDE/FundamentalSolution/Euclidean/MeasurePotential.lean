/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Newtonian potentials of measures

Let `Φ = TauCeti.fundamentalSolution n` be the fundamental solution of `-Δ` on `ℝⁿ`, with the
value `⊤` at the origin. The **Newtonian potential** of a measure `μ` on `ℝⁿ` is

`U^μ(x) = ∫ Φ(x - y) dμ(y)`

(`TauCeti.newtonianPotential`), defined in every dimension as the difference of the integrals of
the positive and negative parts of `Φ(x - ·)`, with values in `[-∞, ∞]`. Newtonian potentials are
the superharmonic functions built from a prescribed measure; they supply the potential term of the
local Riesz decomposition of a superharmonic function.

For `n ≥ 3` the kernel is nonnegative, so `U^μ(x)` is the lower Lebesgue integral of `Φ(x - ·)`
(`TauCeti.newtonianPotential_eq_lintegral`). This file proves, for `n ≥ 3`:

* `U^μ` is lower semicontinuous for every measure `μ`
  (`TauCeti.lowerSemicontinuous_newtonianPotential`);
* `U^μ` dominates its ball means for every s-finite measure `μ`
  (`TauCeti.ballMean_newtonianPotential_le`);
* if `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞`, then `U^μ` is superharmonic on every open set
  (`TauCeti.isSuperharmonicOn_newtonianPotential`), so its real part is locally integrable and it
  is finite almost everywhere (`TauCeti.IsSuperharmonicOn.locallyIntegrableOn`,
  `TauCeti.IsSuperharmonicOn.ae_ne_top`);
* at a point `x` off the support of `μ`, the Newtonian kernel `Gₙ = TauCeti.newtonianKernel n`
  gives an integrable `Gₙ(x - ·)` exactly when `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞`
  (`TauCeti.integrable_newtonianKernel_sub_iff`), and then `U^μ(x)` is the finite value
  `∫ Gₙ(x - y) dμ(y)` (`TauCeti.newtonianPotential_eq_coe_integral`);
* the integral `x ↦ ∫ Gₙ(x - y) dμ(y)` is harmonic off the support of `μ`, for every measure `μ`
  (`TauCeti.harmonicOnNhd_integral_newtonianKernel_sub`).

The condition `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞` holds for every finite measure, and it makes `μ`
finite on bounded sets.

## The argument

* **Lower semicontinuity.** `Φ` is continuous as a map into `EReal`
  (`TauCeti.continuous_fundamentalSolution`), so each `Φ(· - y)` is continuous into `[0, ∞]`, and
  Fatou's lemma (`TauCeti.lowerSemicontinuousAt_lintegral`) passes lower semicontinuity to the
  integral.
* **The super-mean-value inequality.** For a pole `y ≠ x`, the average of `Gₙ(· - y)` over
  `B(x, r)` is at most `Gₙ(x - y)`, by Newton's computation of the potential of a uniform ball
  (`TauCeti.setAverage_ball_newtonianKernel_sub_le`); for `y = x` the value `Φ(0) = ⊤` dominates.
  Tonelli's theorem integrates this over `μ`, and the ball mean of a nonnegative function is at
  most its lower average (`TauCeti.ballMean_coe_ennreal_le_setLAverage`).
* **Finiteness somewhere.** The potential of the unit ball, `∫_{B(0, 1)} Gₙ(z - y) dz`, is at
  most a constant times `(1 + ‖y‖)^(2 - n)`: it is bounded inside the ball, and outside it is
  the potential `|B(0, 1)| Gₙ(y)` of the mass at the centre
  (`TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`). By Tonelli's theorem `U^μ` has
  finite integral over the unit ball, so it is finite somewhere on the connected space `ℝⁿ`.
  Restriction to open sets (`TauCeti.IsSuperharmonicOn.mono`) handles every open `Ω`.
* **Convergence off the support.** Near a point `x₀` outside the support, `μ` does not charge a
  ball `B(x₀, 2δ)`, and on `B(x₀, δ)` the kernel `Gₙ(x - y)` is at most a constant times
  `(1 + ‖y‖)^(2 - n)` for `μ`-almost every `y`. Conversely `(1 + ‖y‖)^(2 - n)` is at most a
  constant times `Gₙ(x - y)`, as `‖x - y‖ ≤ (1 + ‖x‖)(1 + ‖y‖)`.
* **Harmonicity off the support.** When the integrability condition fails, the integral is `0`
  off the support. Otherwise dominated convergence makes it continuous on `B(x₀, δ)`, and
  Tonelli's theorem with the mean-value property of `Gₙ(· - y)` on the balls avoiding `y` gives
  its mean-value property there. A continuous function with the mean-value property is harmonic
  (`TauCeti.harmonicOnNhd_of_setAverage_ball_eq`).

## Main statements

* `TauCeti.newtonianPotential`: the Newtonian potential of a measure.
* `TauCeti.isSuperharmonicOn_newtonianPotential`: for `n ≥ 3`, `U^μ` is superharmonic.
* `TauCeti.integrable_newtonianKernel_sub_iff`: for `n ≥ 3`, the potential converges absolutely
  off the support exactly under the integrability condition.
* `TauCeti.newtonianPotential_eq_coe_integral`: off the support, `U^μ` is a real integral.
* `TauCeti.harmonicOnNhd_integral_newtonianKernel_sub`: for `n ≥ 3`, that integral is harmonic off
  the support of `μ`.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Section 4.3 (Theorem 4.3.3 for the potentials of measures).
* L. L. Helms, *Foundations of Modern Potential Theory*, Springer, 1975, Chapter 6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The **Newtonian potential** `U^μ(x) = ∫ Φ(x - y) dμ(y)` of a measure `μ` on `ℝⁿ`, with
`Φ = TauCeti.fundamentalSolution n`, defined as the difference of the integrals of the positive and
negative parts of `Φ(x - ·)`. For `n ≥ 3` the negative part vanishes
(`TauCeti.newtonianPotential_eq_lintegral`). -/
def newtonianPotential (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (-fundamentalSolution n (x - y)).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Unfolding `TauCeti.newtonianPotential`. -/
theorem newtonianPotential_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonianPotential n μ x =
      ((∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ y, (-fundamentalSolution n (x - y)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  rw [newtonianPotential]

/-- For `n ≥ 3` the Newtonian potential is the lower Lebesgue integral of the nonnegative kernel
`Φ(x - ·)`. -/
theorem newtonianPotential_eq_lintegral (hn : 3 ≤ n) (μ : Measure E) (x : E) :
    newtonianPotential n μ x = ((∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ : ℝ≥0∞) :
      EReal) := by
  have h : ∀ y, (-fundamentalSolution n (x - y)).toENNReal = 0 := fun y ↦
    EReal.toENNReal_of_nonpos (EReal.neg_le.2 (by simpa using fundamentalSolution_nonneg hn _))
  simp [newtonianPotential_def, h]

/-- For `n ≥ 3` the Newtonian potential is nonnegative. -/
theorem newtonianPotential_nonneg (hn : 3 ≤ n) (μ : Measure E) (x : E) :
    0 ≤ newtonianPotential n μ x := by
  rw [newtonianPotential_eq_lintegral hn]
  exact EReal.coe_ennreal_nonneg _

section Superharmonic

/-- The kernel `(z, y) ↦ Φ(z - y)`, read in `[0, ∞]`, is jointly continuous for `n ≥ 2`. -/
private theorem continuous_toENNReal_fundamentalSolution_sub (hn : 2 ≤ n) :
    Continuous fun p : E × E ↦ (fundamentalSolution n (p.1 - p.2)).toENNReal :=
  EReal.continuous_toENNReal.comp
    ((continuous_fundamentalSolution hn).comp (continuous_fst.sub continuous_snd))

/-- **Newtonian potentials are lower semicontinuous**, for `n ≥ 3` and every measure `μ`. -/
theorem lowerSemicontinuous_newtonianPotential (hn : 3 ≤ n) (μ : Measure E) :
    LowerSemicontinuous (newtonianPotential n μ) := by
  have hK := continuous_toENNReal_fundamentalSolution_sub (n := n) (by omega)
  have h : LowerSemicontinuous fun x ↦ ∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ :=
    fun x ↦ lowerSemicontinuousAt_lintegral
      (fun x' ↦ (hK.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
      (ae_of_all _ fun y ↦
        (hK.comp (continuous_id.prodMk continuous_const)).continuousAt.lowerSemicontinuousAt)
  rw [show newtonianPotential n μ = _ from funext (newtonianPotential_eq_lintegral hn μ)]
  exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous h
    fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h

/-- For `n ≥ 3`, the integral of `Φ(· - y)` over a ball, read in `[0, ∞]`, is the integral of the
Newtonian kernel: the two differ only at the pole, a null set. -/
private theorem setLIntegral_ball_toENNReal_fundamentalSolution_sub (hn : 3 ≤ n) (x y : E)
    (r : ℝ) :
    ∫⁻ z in ball x r, (fundamentalSolution n (z - y)).toENNReal =
      ENNReal.ofReal (∫ z in ball x r, newtonianKernel n (z - y)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hint : IntegrableOn (fun z ↦ newtonianKernel n (z - y)) (ball x r) := by
    simpa only [newtonianKernel_sub_comm n _ y] using integrableOn_ball_newtonianKernel_sub y x r
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ newtonianKernel_nonneg n hn _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))] with z hz
  rw [fundamentalSolution_of_ne_zero (by omega) (sub_ne_zero.2 hz), EReal.real_coe_toENNReal]

/-- For `n ≥ 3`, the integral of `Φ(· - y)` over `B(x, r)` is at most `|B(x, r)| Φ(x - y)`: the
super-mean-value inequality of the fundamental solution in integral form. -/
private theorem setLIntegral_ball_toENNReal_fundamentalSolution_sub_le (hn : 3 ≤ n) (x y : E)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball x r, (fundamentalSolution n (z - y)).toENNReal ≤
      volume (ball x r) * (fundamentalSolution n (x - y)).toENNReal := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, fundamentalSolution_zero, EReal.toENNReal_top,
      ENNReal.mul_top (measure_ball_pos volume x hr).ne']
    exact le_top
  have h := setAverage_ball_newtonianKernel_sub_le (n := n) hxy.symm hr
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (Metric.measureReal_ball_pos volume x hr)] at h
  rw [setLIntegral_ball_toENNReal_fundamentalSolution_sub hn,
    fundamentalSolution_of_ne_zero (by omega) (sub_ne_zero.2 hxy), EReal.real_coe_toENNReal,
    ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul measureReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rwa [setIntegral_congr_fun measurableSet_ball fun z _ ↦ newtonianKernel_sub_comm n z y,
    newtonianKernel_sub_comm n x y]

/-- **The super-mean-value inequality of Newtonian potentials.** For `n ≥ 3` and an s-finite
measure `μ`, the ball mean of `U^μ` over `B(x, r)` is at most `U^μ(x)`. -/
theorem ballMean_newtonianPotential_le (hn : 3 ≤ n) (μ : Measure E) [SFinite μ] (x : E)
    {r : ℝ} (hr : 0 < r) :
    ballMean (newtonianPotential n μ) x r ≤ newtonianPotential n μ x := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hK := continuous_toENNReal_fundamentalSolution_sub (n := n) (by omega)
  rw [show newtonianPotential n μ = _ from funext (newtonianPotential_eq_lintegral hn μ)]
  refine (ballMean_coe_ennreal_le_setLAverage _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)
  rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x hr).ne'
    measure_ball_lt_top.ne]
  calc ∫⁻ z in ball x r, ∫⁻ y, (fundamentalSolution n (z - y)).toENNReal ∂μ
      = ∫⁻ y, (∫⁻ z in ball x r, (fundamentalSolution n (z - y)).toENNReal) ∂μ :=
        lintegral_lintegral_swap hK.measurable.aemeasurable
    _ ≤ ∫⁻ y, volume (ball x r) * (fundamentalSolution n (x - y)).toENNReal ∂μ :=
        lintegral_mono fun y ↦ setLIntegral_ball_toENNReal_fundamentalSolution_sub_le hn x y hr
    _ = (∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ) * volume (ball x r) := by
        rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne, mul_comm]

/-- A measure `μ` with `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞` is finite on bounded sets, the weight being
continuous and positive. -/
private theorem isLocallyFiniteMeasure_of_integrable {μ : Measure E}
    (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) : IsLocallyFiniteMeasure μ :=
  Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    ((continuous_const.add continuous_norm).rpow_const fun y ↦ Or.inl
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne')
    (fun y ↦ Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)) _) hμ

/-- For `n ≥ 3` the Newtonian potential `∫_{B(0, 1)} Gₙ(z - y) dz` of the unit ball is at most a
constant times `(1 + ‖y‖)^(2 - n)`: it is bounded on the ball, and outside it is the potential
`|B(0, 1)| Gₙ(y)` of its mass placed at the centre. -/
private theorem exists_setIntegral_ball_newtonianKernel_sub_le (hn : 3 ≤ n) :
    ∃ C : ℝ, ∀ y : E,
      ∫ z in ball (0 : E) 1, newtonianKernel n (z - y) ≤ C * (1 + ‖y‖) ^ (2 - n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2 - n : ℝ) ≤ 0 := by linarith
  have hn2 : (0 : ℝ) < n * (n - 2) := by nlinarith
  set A : ℝ := 1 / (n * (n - 2)) + 1 / (2 * n)
  have hA : 1 / (n * (n - 2)) ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A / 2 ^ (2 - n : ℝ), fun y ↦ ?_⟩
  rw [setIntegral_congr_fun measurableSet_ball fun z _ ↦ newtonianKernel_sub_comm n z y]
  -- The potential is at most `A * max 1 ‖y‖ ^ (2 - n)`.
  have hmax : ∫ z in ball (0 : E) 1, newtonianKernel n (y - z) ≤
      A * (max 1 ‖y‖) ^ (2 - n : ℝ) := by
    rcases le_total ‖y‖ 1 with hy | hy
    · rw [max_eq_left hy, Real.one_rpow, mul_one,
        setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega) (by simpa using hy)]
      have : 0 ≤ ‖y - 0‖ ^ 2 / (2 * n) := by positivity
      simp only [A, one_pow, sub_div]
      linarith
    · rw [max_eq_right hy, setIntegral_ball_newtonianKernel_sub_of_le_norm_sub (by simpa using hy),
        sub_zero, newtonianKernel_def]
      have hv : volume.real (ball (0 : E) 1) ≠ 0 :=
        (Metric.measureReal_ball_pos volume (0 : E) one_pos).ne'
      have heq : volume.real (ball (0 : E) 1) * (((n : ℝ) * (n - 2) *
          volume.real (ball (0 : E) 1))⁻¹ * ‖y‖ ^ (2 - n : ℝ)) =
          1 / (n * (n - 2)) * ‖y‖ ^ (2 - n : ℝ) := by
        field_simp
      rw [heq]
      gcongr
  refine hmax.trans ?_
  have hy2 : (1 + ‖y‖) / 2 ≤ max 1 ‖y‖ := by
    linarith [le_max_left 1 ‖y‖, le_max_right 1 ‖y‖]
  calc A * (max 1 ‖y‖) ^ (2 - n : ℝ) ≤ A * ((1 + ‖y‖) / 2) ^ (2 - n : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hy2 hp)
          ((one_div_pos.2 hn2).le.trans hA)
    _ = A / 2 ^ (2 - n : ℝ) * (1 + ‖y‖) ^ (2 - n : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        ring

/-- Under the integrability condition, the Newtonian potential has finite integral over the unit
ball, by Tonelli's theorem. -/
private theorem setLIntegral_ball_newtonianPotential_ne_top (hn : 3 ≤ n) {μ : Measure E}
    [SFinite μ] (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) :
    ∫⁻ x in ball (0 : E) 1, ∫⁻ y, (fundamentalSolution n (x - y)).toENNReal ∂μ ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_setIntegral_ball_newtonianKernel_sub_le hn
  rw [lintegral_lintegral_swap
    (continuous_toENNReal_fundamentalSolution_sub (by omega)).measurable.aemeasurable]
  refine ne_top_of_le_ne_top (b := ∫⁻ y, ENNReal.ofReal C *
      ENNReal.ofReal ((1 + ‖y‖) ^ (2 - n : ℝ)) ∂μ) ?_ (lintegral_mono fun y ↦ ?_)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.lintegral_lt_top.ne
  · rw [setLIntegral_ball_toENNReal_fundamentalSolution_sub hn,
      ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hC y)

/-- **Newtonian potentials are superharmonic.** For `n ≥ 3` and a measure `μ` on `ℝⁿ` with
`∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞`, the Newtonian potential `U^μ` is superharmonic on every open
set. -/
theorem isSuperharmonicOn_newtonianPotential (hn : 3 ≤ n) {μ : Measure E}
    (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) {Ω : Set E} (hΩ : IsOpen Ω) :
    IsSuperharmonicOn (newtonianPotential n μ) Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have := isLocallyFiniteMeasure_of_integrable hμ
  have huniv : IsSuperharmonicOn (newtonianPotential n μ) univ :=
    { lowerSemicontinuousOn :=
        (lowerSemicontinuous_newtonianPotential hn μ).lowerSemicontinuousOn _
      ne_bot := fun x _ ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot (newtonianPotential_nonneg hn μ x)
      ballMean_le := fun x r hr _ ↦ ballMean_newtonianPotential_le hn μ x hr
      exists_ne_top := fun x _ ↦ by
        -- A potential equal to `⊤` everywhere would have infinite integral over the unit ball.
        rw [convex_univ.isPreconnected.connectedComponentIn (mem_univ x)]
        by_contra! htop
        refine setLIntegral_ball_newtonianPotential_ne_top hn hμ ?_
        rw [setLIntegral_congr_fun (g := fun _ ↦ ∞) measurableSet_ball fun z _ ↦ ?_,
          setLIntegral_const, ENNReal.top_mul (measure_ball_pos volume 0 one_pos).ne']
        have h := htop z (mem_univ z)
        rwa [newtonianPotential_eq_lintegral hn, EReal.coe_ennreal_eq_top_iff] at h }
  exact huniv.mono isOpen_univ hΩ (subset_univ _)

end Superharmonic

section Harmonic

/-- Near a point outside the support of `μ`, almost every point for `μ` is far away. -/
private theorem exists_pos_ae_le_norm_sub {μ : Measure E} {x₀ : E} (hx₀ : x₀ ∉ μ.support) :
    ∃ δ > 0, ∀ᵐ y ∂μ, 2 * δ ≤ ‖y - x₀‖ := by
  obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.1 hx₀
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hεU hμU)] with y hy
  rw [mem_ball, dist_eq_norm, not_lt] at hy
  linarith

/-- For `n ≥ 3`, a pole `x ∈ B(x₀, δ)` and a point `y` with `‖y - x₀‖ ≥ 2δ`, the kernel
`Gₙ(x - y)` is at most a constant times `(1 + ‖y‖)^(2 - n)`. -/
private theorem exists_newtonianKernel_sub_le_mul_rpow (hn : 3 ≤ n) (x₀ : E) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, ∀ x ∈ ball x₀ δ, ∀ y : E, 2 * δ ≤ ‖y - x₀‖ →
      newtonianKernel n (x - y) ≤ C * (1 + ‖y‖) ^ (2 - n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2 - n : ℝ) ≤ 0 := by linarith
  set b : ℝ := (1 + ‖x₀‖) / δ
  have ha : 0 < b + 2 := add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hδ.le) two_pos
  set κ : ℝ := ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : E) 1))⁻¹
  refine ⟨κ / (b + 2) ^ (2 - n : ℝ), fun x hx y hy ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hx
  have h1 : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    rw [norm_sub_rev x y]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  have hd : δ ≤ ‖x - y‖ := by linarith
  have h2 : 1 + ‖x₀‖ ≤ b * ‖x - y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hxy : (1 + ‖y‖) / (b + 2) ≤ ‖x - y‖ := by
    rw [div_le_iff₀ ha]
    linarith [norm_le_norm_add_norm_sub' y x₀]
  rw [newtonianKernel_def]
  calc κ * ‖x - y‖ ^ (2 - n : ℝ) ≤ κ * ((1 + ‖y‖) / (b + 2)) ^ (2 - n : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hxy hp)
          (inv_mul_measureReal_ball_pos n hn).le
    _ = κ / (b + 2) ^ (2 - n : ℝ) * (1 + ‖y‖) ^ (2 - n : ℝ) := by
        rw [Real.div_rpow (by positivity) ha.le]
        ring

/-- The kernel `Gₙ(x - ·)` is `μ`-integrable when it is dominated by a multiple of the
integrable weight `(1 + ‖y‖)^(2 - n)` almost everywhere. -/
private theorem integrable_newtonianKernel_sub_of_ae_le (hn : 3 ≤ n) {μ : Measure E}
    (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) {x : E} {C : ℝ}
    (hC : ∀ᵐ y ∂μ, newtonianKernel n (x - y) ≤ C * (1 + ‖y‖) ^ (2 - n : ℝ)) :
    Integrable (fun y ↦ newtonianKernel n (x - y)) μ :=
  (hμ.const_mul C).mono'
    ((measurable_newtonianKernel n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (hC.mono fun y hy ↦ by rwa [Real.norm_of_nonneg (newtonianKernel_nonneg n hn _)])

/-- For `n ≥ 3` and `y ≠ x`, the weight `(1 + ‖y‖)^(2 - n)` is at most a constant times
`Gₙ(x - y)`, since `‖x - y‖ ≤ (1 + ‖x‖) (1 + ‖y‖)`. -/
private theorem rpow_le_mul_newtonianKernel_sub (hn : 3 ≤ n) {x y : E} (hxy : x ≠ y) :
    (1 + ‖y‖) ^ (2 - n : ℝ) ≤ (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : E) 1))⁻¹ *
      (1 + ‖x‖) ^ (2 - n : ℝ))⁻¹ * newtonianKernel n (x - y) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ := inv_mul_measureReal_ball_pos n hn
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  rw [le_inv_mul_iff₀ (by positivity), newtonianKernel_def, mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hxy') ?_
    (by linarith)) hκ.le
  nlinarith [norm_sub_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- **Convergence of Newtonian potentials off the support.** For `n ≥ 3` and a point `x` outside
the support of `μ`, the kernel `Gₙ(x - ·)` is `μ`-integrable exactly when
`∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞`. -/
theorem integrable_newtonianKernel_sub_iff (hn : 3 ≤ n) {μ : Measure E} {x : E}
    (hx : x ∉ μ.support) :
    Integrable (fun y ↦ newtonianKernel n (x - y)) μ ↔
      Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ := by
  obtain ⟨δ, hδ, hae⟩ := exists_pos_ae_le_norm_sub hx
  refine ⟨fun h ↦ (h.const_mul (((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : E) 1))⁻¹ *
      (1 + ‖x‖) ^ (2 - n : ℝ))⁻¹).mono'
    ((measurable_const.add measurable_norm).pow_const _).aestronglyMeasurable ?_, fun hμ ↦ ?_⟩
  · filter_upwards [hae] with y hy
    have hxy : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hy; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_le_mul_newtonianKernel_sub hn hxy
  · obtain ⟨C, hC⟩ := exists_newtonianKernel_sub_le_mul_rpow hn x hδ
    exact integrable_newtonianKernel_sub_of_ae_le hn hμ
      (hae.mono fun y hy ↦ hC x (mem_ball_self hδ) y hy)

/-- **Off the support, the Newtonian potential is the integral of the Newtonian kernel.** For
`n ≥ 3`, a measure `μ` with `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞` and `x` outside the support of `μ`,
`U^μ(x)` is the finite value `∫ Gₙ(x - y) dμ(y)`. -/
theorem newtonianPotential_eq_coe_integral (hn : 3 ≤ n) {μ : Measure E}
    (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) {x : E} (hx : x ∉ μ.support) :
    newtonianPotential n μ x = ((∫ y, newtonianKernel n (x - y) ∂μ : ℝ) : EReal) := by
  have hxμ : μ {x} = 0 := by
    obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.1 hx
    exact measure_mono_null (singleton_subset_iff.2 (mem_of_mem_nhds hU)) hμU
  rw [newtonianPotential_eq_lintegral hn, ← max_eq_left (integral_nonneg fun y ↦
      newtonianKernel_nonneg n hn (x - y)), ← EReal.coe_ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal ((integrable_newtonianKernel_sub_iff hn hx).2 hμ)
      (ae_of_all _ fun y ↦ newtonianKernel_nonneg n hn _)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hxμ] with y hy
  rw [fundamentalSolution_of_ne_zero (by omega) (sub_ne_zero.2 (Ne.symm hy)),
    EReal.real_coe_toENNReal]

/-- The mean-value property of `x ↦ ∫ Gₙ(x - y) dμ(y)` on a ball `B(x, r)` all of whose points
are at distance more than `r` from `μ`-almost every `y`, computed by Tonelli's theorem from the
mean-value property of each `Gₙ(· - y)`. -/
private theorem setAverage_ball_integral_newtonianKernel_sub (hn : 3 ≤ n) {μ : Measure E}
    [SFinite μ] (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) {x₀ : E} {δ C : ℝ}
    (hC : ∀ x ∈ ball x₀ δ, ∀ y : E, 2 * δ ≤ ‖y - x₀‖ →
      newtonianKernel n (x - y) ≤ C * (1 + ‖y‖) ^ (2 - n : ℝ))
    (hae : ∀ᵐ y ∂μ, 2 * δ ≤ ‖y - x₀‖)
    (hcont : ContinuousOn (fun x ↦ ∫ y, newtonianKernel n (x - y) ∂μ) (ball x₀ δ)) {x : E}
    {r : ℝ} (hr : 0 < r) (hxr : ‖x - x₀‖ + r < δ) :
    ⨍ z in ball x r, ∫ y, newtonianKernel n (z - y) ∂μ = ∫ y, newtonianKernel n (x - y) ∂μ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set u : E → ℝ := fun z ↦ ∫ y, newtonianKernel n (z - y) ∂μ
  have hsub : ball x r ⊆ ball x₀ δ := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub z x x₀]
  have hx : x ∈ ball x₀ δ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hofReal : ∀ z ∈ ball x₀ δ,
      ENNReal.ofReal (u z) = ∫⁻ y, ENNReal.ofReal (newtonianKernel n (z - y)) ∂μ :=
    fun z hz ↦ ofReal_integral_eq_lintegral_ofReal
      (integrable_newtonianKernel_sub_of_ae_le hn hμ (hae.mono fun y hy ↦ hC z hz y hy))
      (ae_of_all _ fun y ↦ newtonianKernel_nonneg n hn _)
  -- For `μ`-almost every `y`, the ball `B(x, r)` avoids the pole `y`.
  have hinner : ∀ᵐ y ∂μ, ∫⁻ z in ball x r, ENNReal.ofReal (newtonianKernel n (z - y)) =
      volume (ball x r) * ENNReal.ofReal (newtonianKernel n (x - y)) := by
    filter_upwards [hae] with y hy
    have hry : r ≤ ‖y - x‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub y x x₀, norm_nonneg (x - x₀)]
    have hint : IntegrableOn (fun z ↦ newtonianKernel n (z - y)) (ball x r) := by
      simpa only [newtonianKernel_sub_comm n _ y] using integrableOn_ball_newtonianKernel_sub y x r
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z ↦ newtonianKernel_nonneg n hn _),
      setIntegral_congr_fun measurableSet_ball fun z _ ↦ newtonianKernel_sub_comm n z y,
      setIntegral_ball_newtonianKernel_sub_of_le_norm_sub hry, newtonianKernel_sub_comm n y x,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal measure_ball_lt_top.ne]
  have hlint : ∫⁻ z in ball x r, ENNReal.ofReal (u z) =
      volume (ball x r) * ENNReal.ofReal (u x) := by
    rw [setLIntegral_congr_fun measurableSet_ball fun z hz ↦ hofReal z (hsub hz),
      lintegral_lintegral_swap ((measurable_newtonianKernel n).comp
        (measurable_fst.sub measurable_snd)).ennreal_ofReal.aemeasurable,
      lintegral_congr_ae hinner, lintegral_const_mul' _ _ measure_ball_lt_top.ne, hofReal x hx]
  have hu0 : ∀ z, 0 ≤ u z := fun z ↦ integral_nonneg fun y ↦ newtonianKernel_nonneg n hn _
  rw [setAverage_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0)
      ((hcont.mono hsub).aestronglyMeasurable measurableSet_ball), hlint, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hu0 x), ← measureReal_def, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Metric.measureReal_ball_pos volume x hr).ne', one_mul]

/-- Under the integrability condition, `x ↦ ∫ Gₙ(x - y) dμ(y)` is harmonic off the support of
`μ`: near a point outside the support it is continuous by dominated convergence and has the
mean-value property. -/
private theorem harmonicOnNhd_integral_newtonianKernel_sub_of_integrable (hn : 3 ≤ n)
    {μ : Measure E} (hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ) :
    HarmonicOnNhd (fun x ↦ ∫ y, newtonianKernel n (x - y) ∂μ) μ.supportᶜ := by
  have := isLocallyFiniteMeasure_of_integrable hμ
  intro x₀ hx₀
  obtain ⟨δ, hδ, hae⟩ := exists_pos_ae_le_norm_sub hx₀
  obtain ⟨C, hC⟩ := exists_newtonianKernel_sub_le_mul_rpow hn x₀ hδ
  have hne : ∀ x ∈ ball x₀ δ, ∀ y : E, 2 * δ ≤ ‖y - x₀‖ → x ≠ y := fun x hx y hy hxy ↦ by
    rw [mem_ball, dist_eq_norm, hxy] at hx
    linarith
  -- Dominated convergence makes the integral continuous on `B(x₀, δ)`.
  have hcont : ContinuousOn (fun x ↦ ∫ y, newtonianKernel n (x - y) ∂μ) (ball x₀ δ) :=
    continuousOn_of_dominated
      (fun x hx ↦ (integrable_newtonianKernel_sub_of_ae_le hn hμ
        (hae.mono fun y hy ↦ hC x hx y hy)).aestronglyMeasurable)
      (fun x hx ↦ hae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (newtonianKernel_nonneg n hn _)]
        exact hC x hx y hy)
      (hμ.const_mul C)
      (hae.mono fun y hy x hx ↦
        (harmonicAt_newtonianKernel_sub n (hne x hx y hy)).1.continuousAt.continuousWithinAt)
  refine harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball hcont (fun x hx ↦ ?_) x₀
    (mem_ball_self hδ)
  have hx' : 0 < δ - ‖x - x₀‖ := by
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  exact (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx') fun r hr ↦
    setAverage_ball_integral_newtonianKernel_sub hn hμ hC hae hcont hr.1
      (by linarith [hr.2])).frequently

/-- **Newtonian potentials are harmonic off the support.** For `n ≥ 3` and every measure `μ`, the
integral `x ↦ ∫ Gₙ(x - y) dμ(y)` of the Newtonian kernel is harmonic on the complement of the
support of `μ`. When `∫ (1 + ‖y‖)^(2 - n) dμ(y) < ∞` it is the Newtonian potential there
(`TauCeti.newtonianPotential_eq_coe_integral`); otherwise the kernel is not integrable at any point
off the support (`TauCeti.integrable_newtonianKernel_sub_iff`) and the integral vanishes there. -/
theorem harmonicOnNhd_integral_newtonianKernel_sub (hn : 3 ≤ n) (μ : Measure E) :
    HarmonicOnNhd (fun x ↦ ∫ y, newtonianKernel n (x - y) ∂μ) μ.supportᶜ := by
  by_cases hμ : Integrable (fun y ↦ (1 + ‖y‖) ^ (2 - n : ℝ)) μ
  · exact harmonicOnNhd_integral_newtonianKernel_sub_of_integrable hn hμ
  intro x₀ hx₀
  refine (harmonicAt_congr_nhds ?_).2 (harmonicAt_const (0 : ℝ))
  filter_upwards [Measure.isOpen_compl_support.mem_nhds hx₀] with x hx
  exact integral_undef fun h ↦ hμ ((integrable_newtonianKernel_sub_iff hn hx).1 h)

end Harmonic

end TauCeti
