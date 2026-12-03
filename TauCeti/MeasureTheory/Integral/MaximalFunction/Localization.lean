/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Localizing the maximal function to a ball

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `M` be the centred Hardy–Littlewood maximal function (`TauCeti.maximalFunction`). If
`M f` is at most `t` at one point `y` of a ball `B(x, r)`, then at every other point `z` of the ball
the large balls about `z` are already controlled: a ball `B(z, ρ)` with `ρ ≥ r` lies in
`B(z, 2ρ)`, which contains `y`, so its average of `‖f‖ₑ` is at most `4ⁿ t`. Only the balls about
`z` of radius below `r` need a local bound
(`TauCeti.maximalFunction_le_of_forall_setLIntegral_ball_le`).

This is how the value of the maximal function at a single point of a ball is used in the
Caffarelli–Peral and Byun–Wang approach to `W^{1,p}` estimates: on balls about points of `B(x, r)`
of radius below `r` the function is compared with a better one, and the large balls are handled
by the point `y`. In that form, with `f` split as `(f - g) + g` for a function `g` with bounded
averages on the small balls, every point of `B(x, r)` where `M(‖f‖ᵏ)` is large is a point where
the maximal function of `1_s ‖f - g‖ᵏ` exceeds `t`
(`TauCeti.setOf_lt_maximalFunction_inter_ball_subset`).

Three further facts of the same argument are recorded here. A bound `M(‖1_s f‖ᵏ)(y) ≤ t` at a point
`y` of a ball inside `s` bounds the average of `‖f‖ᵏ` over the ball by `2ⁿ t`
(`TauCeti.setAverage_norm_rpow_le_of_maximalFunction_le`). If moreover `⨍ ‖f - g‖² ≤ η t` over the
ball with `η ≤ 1`, then the average of `‖g‖²` is at most `2 (2ⁿ + 1) t`
(`TauCeti.setAverage_norm_sq_le_of_maximalFunction_le`). A bound `η t` on the average of
`‖g‖ᵏ` over `B(x, 2r)` bounds the measure of `{M(1_{B(x, 2r)} ‖g‖ᵏ) > t}` by `8ⁿ η |B(x, r)|`, by
the maximal inequality (`TauCeti.measure_lt_maximalFunction_indicator_ball_le`).

## References

* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [ENorm F]

/-- **Localizing the maximal function to a ball.** Let `y` and `z` lie in the ball `B(x, r)` of a
real normed space of dimension `n`, and let `M f (y) ≤ t`. If the integral of `‖f‖ₑ` over every
ball `B(z, ρ)` with `ρ < r` is at most `c` times its measure, then `M f (z) ≤ 4ⁿ t + c`. -/
theorem maximalFunction_le_of_forall_setLIntegral_ball_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} {x y z : E} {r : ℝ} {t c : ℝ≥0∞} (hy : y ∈ ball x r) (hz : z ∈ ball x r)
    (hf : maximalFunction μ f y ≤ t)
    (hsmall : ∀ ρ, 0 < ρ → ρ < r → ∫⁻ w in ball z ρ, ‖f w‖ₑ ∂μ ≤ μ (ball z ρ) * c) :
    maximalFunction μ f z ≤ 4 ^ finrank ℝ E * t + c := by
  refine maximalFunction_le fun ρ hρ => ?_
  rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl (measure_ball_pos μ z hρ).ne')
    (.inl measure_ball_lt_top.ne), mul_comm]
  rcases lt_or_ge ρ r with hρr | hρr
  · exact (hsmall ρ hρ hρr).trans (by gcongr; exact le_add_self)
  -- A ball of radius `ρ ≥ r` about `z` lies in the ball of radius `2ρ` about `z`, which
  -- contains `y`.
  have hyz : y ∈ ball z (2 * ρ) := by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle y x z, dist_comm x z]
  calc ∫⁻ w in ball z ρ, ‖f w‖ₑ ∂μ ≤ ∫⁻ w in ball z (2 * ρ), ‖f w‖ₑ ∂μ :=
        lintegral_mono_set (ball_subset_ball (by linarith))
    _ ≤ 2 ^ finrank ℝ E * μ (ball z (2 * ρ)) * maximalFunction μ f y :=
        setLIntegral_ball_le_two_pow_mul_measure_mul_maximalFunction μ f hyz
    _ ≤ 2 ^ finrank ℝ E * μ (ball z (2 * ρ)) * t := by gcongr
    _ = μ (ball z ρ) * (4 ^ finrank ℝ E * t) := by
        rw [μ.addHaar_ball_two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]
        ring
    _ ≤ μ (ball z ρ) * (4 ^ finrank ℝ E * t + c) := by gcongr; exact le_self_add

/-- **Averages from a bound on the maximal function.** Let `B(c, ρ) ⊆ s` contain `y`, and let the
maximal function of `‖1_s f‖ᵏ`, `k ≥ 0`, be at most a finite `t` at `y`. Then the average of
`‖f‖ᵏ` over `B(c, ρ)` is at most `2ⁿ t`, in dimension `n`. -/
theorem setAverage_norm_rpow_le_of_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] {s : Set E} {f : E → G} {c y : E} {ρ k : ℝ} {t : ℝ≥0∞}
    (hk : 0 ≤ k) (hs : ball c ρ ⊆ s) (hy : y ∈ ball c ρ) (ht : t ≠ ∞)
    (hM : maximalFunction μ (fun z => ‖s.indicator f z‖ₑ ^ k) y ≤ t) :
    ⨍ z in ball c ρ, ‖f z‖ ^ k ∂μ ≤ 2 ^ finrank ℝ E * t.toReal := by
  have h := ofReal_setAverage_norm_rpow_le_two_pow_mul_maximalFunction μ (h := s.indicator f) hk hy
  rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ fun z hz => by
    rw [Set.indicator_of_mem (hs hz)])] at h
  have h' : ENNReal.ofReal (⨍ z in ball c ρ, ‖f z‖ ^ k ∂μ) ≤ 2 ^ finrank ℝ E * t :=
    h.trans (by gcongr)
  rwa [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by simp) ht), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h'

/-- **Averages of a nearby function from a bound on the maximal function.** Let `B(c, ρ) ⊆ s`
contain `y`, let `M(‖1_s f‖²)(y) ≤ t` with `t` finite, and let `f` and `g` be in `L²` on
`B(c, ρ)` with `⨍_{B(c, ρ)} ‖f - g‖² ≤ η t` and `η ≤ 1`. Then the average of `‖g‖²` over
`B(c, ρ)` is at most `2 (2ⁿ + 1) t`, in dimension `n`. -/
theorem setAverage_norm_sq_le_of_maximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] {s : Set E} {f g : E → G} {c y : E} {ρ η : ℝ} {t : ℝ≥0∞}
    (hs : ball c ρ ⊆ s) (hy : y ∈ ball c ρ) (ht : t ≠ ∞) (hf : MemLp f 2 (μ.restrict (ball c ρ)))
    (hg : MemLp g 2 (μ.restrict (ball c ρ)))
    (hM : maximalFunction μ (fun z => ‖s.indicator f z‖ₑ ^ (2 : ℝ)) y ≤ t) (hη : η ≤ 1)
    (hfg : ⨍ z in ball c ρ, ‖f z - g z‖ ^ 2 ∂μ ≤ η * t.toReal) :
    ⨍ z in ball c ρ, ‖g z‖ ^ 2 ∂μ ≤ 2 * (2 ^ finrank ℝ E + 1) * t.toReal := by
  have hf' : ⨍ z in ball c ρ, ‖f z‖ ^ 2 ∂μ ≤ 2 ^ finrank ℝ E * t.toReal := by
    simpa only [Real.rpow_two] using
      setAverage_norm_rpow_le_of_maximalFunction_le μ zero_le_two hs hy ht hM
  have hηt := mul_le_mul_of_nonneg_right hη (ENNReal.toReal_nonneg (a := t))
  linarith [setAverage_norm_sq_le_two_mul_add hf hg]

/-- **The measure of a level set of a localized maximal function.** If the average of `‖g‖ᵏ`,
`k ≥ 0`, over `B(x, 2r)` is at most `η t`, with `t` finite, then the set where the maximal function
of `1_{B(x, 2r)} ‖g‖ᵏ` exceeds `t` has measure at most `8ⁿ η |B(x, r)|`, in dimension `n`, by the
maximal inequality. -/
theorem measure_lt_maximalFunction_indicator_ball_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] {g : E → G} {x : E} {r η k : ℝ} {t : ℝ≥0∞} (hk : 0 ≤ k)
    (ht : t ≠ ∞) (hg : IntegrableOn (fun z => ‖g z‖ ^ k) (ball x (2 * r)) μ)
    (hη : ⨍ z in ball x (2 * r), ‖g z‖ ^ k ∂μ ≤ η * t.toReal) :
    μ {z | t < maximalFunction μ ((ball x (2 * r)).indicator fun z => ‖g z‖ₑ ^ k) z} ≤
      ENNReal.ofReal (8 ^ finrank ℝ E * η) * μ (ball x r) := by
  have hI : ∫⁻ z, ‖(ball x (2 * r)).indicator (fun z => ‖g z‖ₑ ^ k) z‖ₑ ∂μ ≤
      μ (ball x (2 * r)) * (ENNReal.ofReal η * t) := by
    simp only [eNorm_eq_self]
    rw [lintegral_indicator measurableSet_ball]
    exact setLIntegral_enorm_rpow_le_of_setAverage_le hk measure_ball_lt_top.ne hg ht hη
  calc μ {z | t < maximalFunction μ ((ball x (2 * r)).indicator fun z => ‖g z‖ₑ ^ k) z}
      ≤ 4 ^ finrank ℝ E * (μ (ball x (2 * r)) * ENNReal.ofReal η * t) / t := by
        refine (measure_lt_maximalFunction_le μ _).trans (ENNReal.div_le_div_right ?_ _)
        rw [mul_assoc (μ _)]
        gcongr
    _ ≤ 4 ^ finrank ℝ E * (μ (ball x (2 * r)) * ENNReal.ofReal η) := by
        rw [← mul_assoc]
        exact ENNReal.div_le_of_le_mul le_rfl
    _ = ENNReal.ofReal (8 ^ finrank ℝ E * η) * μ (ball x r) := by
        rw [μ.addHaar_ball_two_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
          show (8 : ℝ≥0∞) ^ finrank ℝ E = 4 ^ finrank ℝ E * 2 ^ finrank ℝ E by
            rw [← mul_pow]; norm_num]
        ring

/-- **Comparison with a better function on small balls.** Let `y` and `z` lie in the ball
`B(x, r)` of a real normed space of dimension `n`, let `B(x, 2r) ⊆ s`, let `k ≥ 1`, and let
`M(‖f‖ᵏ)(y) ≤ t`. If `‖g‖ᵏ`, with `g` almost everywhere strongly measurable on `s`, has integral
at most `c` times the measure over every ball `B(z, ρ)` with `ρ < r`, and
`M(‖f‖ᵏ)(z) > 4ⁿ t + 2^(k - 1) (t + c)`, then the maximal function of `1_s ‖f - g‖ᵏ` exceeds `t`
at `z`. Splitting `f = (f - g) + g` handles the small balls about `z`, and the point `y` the large
ones (`TauCeti.maximalFunction_le_of_forall_setLIntegral_ball_le`). -/
theorem setOf_lt_maximalFunction_inter_ball_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] {f g : E → G} {s : Set E} {x y : E} {r k : ℝ}
    {t c : ℝ≥0∞} (hk : 1 ≤ k) (hs : ball x (2 * r) ⊆ s) (hg : AEStronglyMeasurable g (μ.restrict s))
    (hy : y ∈ ball x r) (hf : maximalFunction μ (fun w => ‖f w‖ₑ ^ k) y ≤ t)
    (hsmall : ∀ z ∈ ball x r, ∀ ρ, 0 < ρ → ρ < r →
      ∫⁻ w in ball z ρ, ‖g w‖ₑ ^ k ∂μ ≤ μ (ball z ρ) * c) :
    {z | 4 ^ finrank ℝ E * t + 2 ^ (k - 1) * (t + c) <
        maximalFunction μ (fun w => ‖f w‖ₑ ^ k) z} ∩ ball x r ⊆
      {z | t < maximalFunction μ (s.indicator fun w => ‖f w - g w‖ₑ ^ k) z} := by
  rintro z ⟨hzN, hz⟩
  by_contra hle
  simp only [Set.mem_ofPred_eq, not_lt] at hle hzN
  refine hzN.not_ge (maximalFunction_le_of_forall_setLIntegral_ball_le μ hy hz hf
    fun ρ hρ hρr => ?_)
  have hsub : ball z ρ ⊆ s := (ball_subset_ball' (by linarith [mem_ball.1 hz])).trans hs
  -- Pointwise, `‖f‖ᵏ ≤ 2^(k - 1) (1_s ‖f - g‖ᵏ + ‖g‖ᵏ)` on `B(z, ρ)`.
  have hpt : ∀ w ∈ ball z ρ, ‖‖f w‖ₑ ^ k‖ₑ ≤
      2 ^ (k - 1) * (s.indicator (fun w => ‖f w - g w‖ₑ ^ k) w + ‖g w‖ₑ ^ k) := by
    intro w hw
    rw [eNorm_eq_self, Set.indicator_of_mem (hsub hw)]
    refine (ENNReal.rpow_le_rpow ?_ (zero_le_one.trans hk)).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hk)
    simpa using eNorm_add_le (f w - g w) (g w)
  have hgm : AEMeasurable (fun w => ‖g w‖ₑ ^ k) (μ.restrict (ball z ρ)) :=
    (hg.eNorm.pow_const k).mono_measure (Measure.restrict_mono hsub le_rfl)
  calc ∫⁻ w in ball z ρ, ‖‖f w‖ₑ ^ k‖ₑ ∂μ
      ≤ ∫⁻ w in ball z ρ,
          2 ^ (k - 1) * (s.indicator (fun w => ‖f w - g w‖ₑ ^ k) w + ‖g w‖ₑ ^ k) ∂μ :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = 2 ^ (k - 1) * (∫⁻ w in ball z ρ, s.indicator (fun w => ‖f w - g w‖ₑ ^ k) w ∂μ +
          ∫⁻ w in ball z ρ, ‖g w‖ₑ ^ k ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hgm]
    _ ≤ 2 ^ (k - 1) * (μ (ball z ρ) * t + μ (ball z ρ) * c) := by
        gcongr
        · simpa only [eNorm_eq_self] using
            (setLIntegral_ball_le_measure_mul_maximalFunction (μ := μ)
              (f := s.indicator fun w => ‖f w - g w‖ₑ ^ k) measure_ball_lt_top.ne).trans
              (by gcongr)
        · exact hsmall z hz ρ hρ hρr
    _ = μ (ball z ρ) * (2 ^ (k - 1) * (t + c)) := by ring

end TauCeti
