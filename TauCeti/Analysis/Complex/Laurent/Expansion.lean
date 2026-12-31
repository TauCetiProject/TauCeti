/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Series
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Contour.Cauchy.Circle
import TauCeti.Topology.MetricSpace.EBall

/-!
# Laurent series expansion, uniqueness, removable singularities, and differentiation

Let `E` be a complex normed space. Building on the two-circle Cauchy integral formula from
`TauCeti.Analysis.Contour.Cauchy.Circle` and radius invariance of `TauCeti.circleLaurentCoeff`
from `TauCeti.Analysis.Complex.Laurent.Basic` together with `TauCeti.HasLaurentSeriesOnAnnulus`
from `TauCeti.Analysis.Complex.Laurent.Series`, this file proves:

1. **Cauchy-Laurent geometric expansions on circles** (without completeness): the nonnegative circle
   Laurent series on `C(c, R)` sums inside `Metric.ball c R` to the outer Cauchy integral, and the
   negative circle Laurent series on `C(c, r)` (`0 < r`) sums outside `Metric.closedBall c r` to
   minus the inner Cauchy integral, adapting Mathlib's
   `hasSum_two_pi_I_cauchyPowerSeries_integral` (by Yury Kudryashov) to the exterior of `C(c, r)`.
2. **Coefficient extraction and uniqueness** (for complete `E`): on every interior circle of radius
   `ρ ∈ (r, R)`, `circleLaurentCoeff f c ρ` recovers the coefficients of any convergent Laurent
   series of `f`, so Laurent series coefficients on an open annulus are unique.
3. **Laurent's theorem** (for complete `E`): every function continuous on an open concentric annulus
   `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`, `ENNReal.ofReal r < R`, allowing `r = 0` and
   `R = ⊤`) and complex-differentiable outside a countable subset admits a convergent Laurent series
   with coefficients `circleLaurentCoeff f c ρ` for any `ρ ∈ (r, R)`.
4. **Removable-singularity characterization and global singular representatives** (for complete
   `E`): a convergent Laurent series on a punctured disk `Metric.eball c R \ {c}` agrees near `c`
   with a function analytic at `c` if and only if all negative-degree coefficients vanish (so two
   such series differ by an analytic germ exactly when their negative coefficients agree), and
   every punctured-neighborhood holomorphic germ splits into a global representative analytic on
   `{c}ᶜ` (vanishing along `Filter.cocompact ℂ`) plus a germ analytic at `c`.
5. **Term-by-term differentiation** (for complete `E`): differentiating a convergent Laurent series
   shifts coefficients by `n ↦ (n + 1) • a (n + 1)`.

## Main results

* `TauCeti.hasSum_circleLaurentCoeff_natCast` and
  `TauCeti.hasSum_circleLaurentCoeff_neg_add_one`: expansion of outer and inner Cauchy integrals.
* `TauCeti.HasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq` and
  `TauCeti.HasLaurentSeriesOnAnnulus.coeff_unique`: circle-integral coefficient formula and
  uniqueness of Laurent expansions.
* `TauCeti.circleLaurentCoeff_eq_of_hasSum`: the coefficients of a power series on a disc are its
  Laurent coefficients on every circle inside, those of negative degree being zero.
* `TauCeti.circleLaurentCoeff_inv_sub_of_lt_norm`: the Laurent coefficients of a simple pole
  `(a - z)⁻¹` on a circle about `c` of radius `ρ` with `0 < ρ < ‖a - c‖`;
  `TauCeti.circleLaurentCoeff_inv_sub_pow_of_lt_norm`: those of the pole `(a - z)^(-(k + 1))`.
* `TauCeti.hasLaurentSeriesOnAnnulus_of_differentiable_off_countable`,
  `DifferentiableOn.hasLaurentSeriesOnAnnulus`,
  `DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton`, and
  `TauCeti.differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus`: Laurent's theorem on concentric
  open annuli.
* `TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_eventuallyEq_iff` and
  `TauCeti.exists_analyticOnNhd_compl_singleton_tendsto_cocompact_sub_analyticAt`: removable
  singularities on punctured disks and global `{c}ᶜ`-analytic singular representatives.
* `TauCeti.HasLaurentSeriesOnAnnulus.exists_analyticAt_sub_eventuallyEq_iff` and
  `TauCeti.HasLaurentSeriesOnAnnulus.laurentNegPart_eq_iff`: equality of singular germs modulo
  analytic germs on punctured disks via negative Laurent coefficients and `laurentNegPart`.
* `TauCeti.HasLaurentSeriesOnAnnulus.deriv` and
  `TauCeti.HasLaurentSeriesOnAnnulus.hasSum_deriv`: term-by-term differentiation of Laurent series.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer, 2nd edition, 1978, Chapter V, §1.
* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.2.
-/

public section

open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Geometric series expansions of outer and inner Cauchy integrals -/

/-- For any circle-integrable function `f` on `C(c, R)` and any `w ∈ Metric.ball c R`, the
nonnegative circle Laurent series converges to the outer Cauchy integral
`(2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z`. -/
theorem hasSum_circleLaurentCoeff_natCast {f : ℂ → E} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∈ ball c R) :
    HasSum (fun n : ℕ => (w - c) ^ n • circleLaurentCoeff f c R n)
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
  have hw' : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
  have hsum := hasSum_cauchyPowerSeries_integral hf hw'
  rw [add_sub_cancel] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [(cauchyPowerSeries f c R).apply_eq_pow_smul_coeff, circleLaurentCoeff_natCast]

/-- For any circle-integrable function `f` on `C(c, r)` (`0 < r`) and any `w` outside the closed
disk `Metric.closedBall c r`, the geometric series expansion of `(w - z)⁻¹` converges under the
circle integral to `∮ z in C(c, r), (w - z)⁻¹ • f z`. -/
theorem hasSum_circleIntegral_geometric_inv_sub {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => ∮ z in C(c, r), ((z - c) / (w - c)) ^ n • (w - c)⁻¹ • f z)
      (∮ z in C(c, r), (w - z)⁻¹ • f z) := by
  have hw_norm : r < ‖w - c‖ := by simpa only [dist_eq_norm] using hw
  have hwc_pos : 0 < ‖w - c‖ := hr.trans hw_norm
  have hwc_ne : w - c ≠ 0 := norm_pos_iff.mp hwc_pos
  have hrw : r / ‖w - c‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hwc_pos.le, (div_lt_one hwc_pos).2 hw_norm⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => (r * ‖w - c‖⁻¹) * ‖f (circleMap c r θ)‖ * (r / ‖w - c‖) ^ n)
      (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap]
    apply_rules [MeasureTheory.AEStronglyMeasurable.smul, hf.def'.1] <;>
      apply Measurable.aestronglyMeasurable
    · fun_prop
    · fun_prop
    · fun_prop
  · refine Eventually.of_forall fun θ _ => ?_
    simp only [deriv_circleMap, circleMap_sub_center, norm_smul, norm_mul, norm_circleMap_zero,
      abs_of_pos hr, norm_I, mul_one, norm_pow, norm_div, norm_inv]
    exact le_of_eq (by ring)
  · exact Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one hrw.1 hrw.2).mul_left _
  · have hint :
        IntervalIntegrable (fun θ => ‖f (circleMap c r θ)‖) MeasureTheory.volume 0 (2 * π) :=
      hf.norm
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hrw.1 hrw.2, mul_assoc] using
      (hint.const_mul (r * ‖w - c‖⁻¹)).mul_const (1 - r / ‖w - c‖)⁻¹
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    simp only [smul_smul]
    refine HasSum.smul_const ?_ _
    have hlt : ‖(circleMap c r θ - c) / (w - c)‖ < 1 := by
      simpa only [circleMap_sub_center, norm_div, norm_circleMap_zero, abs_of_pos hr] using hrw.2
    have hlim : (1 - (circleMap c r θ - c) / (w - c))⁻¹ * (w - c)⁻¹ =
        (w - circleMap c r θ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hwc_ne]
      ring
    rw [← hlim]
    exact (hasSum_geometric_of_norm_lt_one hlt).mul_right (w - c)⁻¹

/-- For any circle-integrable function `f` on `C(c, r)` (`0 < r`) and any `w` with `r < dist w c`,
the negative-degree circle Laurent series converges to minus the inner Cauchy integral
`-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)`. -/
theorem hasSum_circleLaurentCoeff_neg_add_one {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c r (-((n : ℤ) + 1)))
      (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
  have hsum := (hasSum_circleIntegral_geometric_inv_sub hr hf hw).const_smul
    (2 * π * I : ℂ)⁻¹
  have hrhs : (2 * π * I : ℂ)⁻¹ • (∮ z in C(c, r), (w - z)⁻¹ • f z) =
      -((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z) := by
    have hcongr : (∮ z in C(c, r), (w - z)⁻¹ • f z) =
        ∮ z in C(c, r), (-1 : ℂ) • ((z - w)⁻¹ • f z) := by
      refine circleIntegral.integral_congr hr.le fun z _ => ?_
      have hneg : w - z = -(z - w) := by ring
      rw [hneg, inv_neg, neg_one_smul, neg_smul]
    rw [hcongr, circleIntegral.integral_smul, neg_one_smul, smul_neg]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n => ?_
  have hexp : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
  rw [circleLaurentCoeff_def, hexp, smul_comm ((w - c) ^ (-((n : ℤ) + 1))),
    ← circleIntegral.integral_smul]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  simp only [smul_smul, ← Int.negSucc_eq, zpow_negSucc, zpow_natCast, pow_succ, mul_inv,
    div_eq_mul_inv, mul_pow, inv_pow]
  congr 1
  ring

/-! ### Coefficient extraction, uniqueness, and Laurent's theorem -/

section CompleteSpace

variable [CompleteSpace E]

/-- If `∑_{k ∈ ℤ} (z - c) ^ k • a k` converges to `f z` on `Metric.sphere c ρ` (`0 < ρ`) with
summable norm bounds `∑_{k ∈ ℤ} ‖a k‖ * ρ ^ k < ∞`, then `circleLaurentCoeff f c ρ n = a n` for
every `n : ℤ`. -/
theorem circleLaurentCoeff_eq_of_hasSum_sphere {f : ℂ → E} {a : ℤ → E} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hs : ∀ z ∈ sphere c ρ, HasSum (fun k : ℤ => (z - c) ^ k • a k) (f z))
    (hnorm : Summable (fun k : ℤ => ‖a k‖ * ρ ^ k)) (n : ℤ) :
    circleLaurentCoeff f c ρ n = a n := by
  -- Interchange the circle integral with the integer-indexed series via a constant norm majorant.
  have hsum_int : HasSum
      (fun k : ℤ => ∮ z in C(c, ρ), (z - c) ^ (-n - 1) • (z - c) ^ k • a k)
      (∮ z in C(c, ρ), (z - c) ^ (-n - 1) • f z) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ρ ^ (-n) * (‖a k‖ * ρ ^ k)) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · have hcont : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ •
          (circleMap c ρ θ - c) ^ (-n - 1) • ((circleMap c ρ θ - c) ^ k • a k)) := by
        have hne : ∀ θ : ℝ, circleMap c ρ θ - c ≠ 0 :=
          fun θ => sub_ne_zero.mpr (circleMap_ne_center hρ.ne')
        refine Continuous.smul ?_ (Continuous.smul ?_ (Continuous.smul ?_ continuous_const))
        · rw [funext (deriv_circleMap c ρ)]
          fun_prop
        · exact ((continuous_circleMap c ρ).sub continuous_const).zpow₀ (-n - 1)
            fun θ => Or.inl (hne θ)
        · exact ((continuous_circleMap c ρ).sub continuous_const).zpow₀ k
            fun θ => Or.inl (hne θ)
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ => ?_
      have hp : ρ * ρ ^ (-n - 1) = ρ ^ (-n) := by
        calc
          ρ * ρ ^ (-n - 1) = ρ ^ (1 : ℤ) * ρ ^ (-n - 1) := by rw [zpow_one]
          _ = ρ ^ (1 + (-n - 1)) := (zpow_add₀ hρ.ne' _ _).symm
          _ = ρ ^ (-n) := by congr 1; ring
      simp only [deriv_circleMap, circleMap_sub_center, norm_smul, norm_mul, norm_circleMap_zero,
        abs_of_pos hρ, norm_I, mul_one, norm_zpow]
      rw [← mul_assoc, hp]
      exact le_of_eq (by ring)
    · exact Eventually.of_forall fun _ _ => hnorm.mul_left (ρ ^ (-n))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ =>
        ((hs _ (circleMap_mem_sphere c hρ.le θ)).const_smul _).const_smul _
  -- Evaluate each monomial integral via `circleLaurentCoeff_sub_zpow_smul`.
  have hsum_coeff : HasSum
      (fun k : ℤ => circleLaurentCoeff (fun z => (z - c) ^ k • a k) c ρ n)
      (circleLaurentCoeff f c ρ n) := by
    simp_rw [circleLaurentCoeff_def]
    exact hsum_int.const_smul (2 * π * I : ℂ)⁻¹
  have hsingle : HasSum
      (fun k : ℤ => circleLaurentCoeff (fun z => (z - c) ^ k • a k) c ρ n) (a n) := by
    refine (hasSum_ite_eq n (a n)).congr_fun fun k => ?_
    rw [circleLaurentCoeff_sub_zpow_smul (a k) c hρ k n]
    by_cases hkn : k = n
    · subst k; simp
    · rw [ite_eq_right (Ne.symm hkn), ite_eq_right hkn]
  exact hsum_coeff.unique hsingle

namespace HasLaurentSeriesOnAnnulus

/-- **Cauchy-Laurent coefficient formula.** For any convergent Laurent series on
`Metric.eball c R \ Metric.closedBall c r` and any interior circle radius `ρ ∈ (r, R)`, the
`n`-th Laurent coefficient is `circleLaurentCoeff f c ρ n`. -/
theorem circleLaurentCoeff_eq {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R)
    (n : ℤ) : circleLaurentCoeff f c ρ n = a n :=
  circleLaurentCoeff_eq_of_hasSum_sphere (h.r_nonneg.trans_lt hrρ)
    (fun _ hz => h.hasSum (sphere_subset_eball_sdiff_closedBall hrρ hρR hz))
    (h.summable_norm_mul_zpow hrρ hρR) n

/-- **Uniqueness of Laurent series coefficients.** Two Laurent series converging to the same
function on the same open annulus have identical coefficients. -/
theorem coeff_unique {f : ℂ → E} {a b : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (ha : HasLaurentSeriesOnAnnulus f a c r R) (hb : HasLaurentSeriesOnAnnulus f b c r R) :
    a = b := by
  obtain ⟨ρ, hrρ, hρR⟩ := ha.exists_radius
  funext n
  exact (ha.circleLaurentCoeff_eq hrρ hρR n).symm.trans (hb.circleLaurentCoeff_eq hrρ hρR n)

end HasLaurentSeriesOnAnnulus

/-- If the power series `∑_{n ≥ 0} (z - c) ^ n • a n` converges to `f z` on `Metric.eball c R`, its
coefficients are the Laurent coefficients of `f` on every circle `C(c, ρ)` with `0 < ρ < R`, and the
Laurent coefficients of negative degree are zero. -/
theorem circleLaurentCoeff_eq_of_hasSum {f : ℂ → E} {a : ℕ → E} {c : ℂ} {ρ : ℝ} {R : ℝ≥0∞}
    (ha : ∀ z ∈ eball c R, HasSum (fun n ↦ (z - c) ^ n • a n) (f z)) (hρ : 0 < ρ)
    (hρR : ENNReal.ofReal ρ < R) (n : ℤ) :
    circleLaurentCoeff f c ρ n = if 0 ≤ n then a n.toNat else 0 := by
  have h : HasLaurentSeriesOnAnnulus f (fun n : ℤ ↦ if 0 ≤ n then a n.toNat else 0) c 0 R := by
    refine hasLaurentSeriesOnAnnulus_iff.2 ⟨le_rfl, by simpa using zero_le.trans_lt hρR,
      fun w hw ↦ (Nat.cast_injective.hasSum_iff fun k hk ↦ ?_).1
        (by simpa [Function.comp_def] using ha w hw.1)⟩
    have hk' : ¬ 0 ≤ k := fun h ↦ hk ⟨k.toNat, Int.toNat_of_nonneg h⟩
    simp [hk']
  exact h.circleLaurentCoeff_eq hρ hρR n

/-- The Laurent coefficients of the pole `z ↦ (a - z)^(-(k + 1))` on a circle about `c` of radius
`ρ` with `0 < ρ < ‖a - c‖` (so `a` lies outside the disc) are those of its binomial expansion
`∑_{n ≥ 0} C(n + k, k) (z - c) ^ n / (a - c) ^ (n + k + 1)`. -/
theorem circleLaurentCoeff_inv_sub_pow_of_lt_norm {a c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hρa : ρ < ‖a - c‖) (k : ℕ) (n : ℤ) :
    circleLaurentCoeff (fun z ↦ ((a - z) ^ (k + 1))⁻¹) c ρ n =
      if 0 ≤ n then ((n.toNat + k).choose k : ℂ) * (a - c) ^ (-n - k - 1) else 0 := by
  have hd : a - c ≠ 0 := norm_pos_iff.1 (hρ.trans hρa)
  have hsum : ∀ z ∈ eball c ‖a - c‖ₑ, HasSum
      (fun n : ℕ ↦ (z - c) ^ n • (((n + k).choose k : ℂ) * (a - c) ^ (-(n : ℤ) - k - 1)))
      ((a - z) ^ (k + 1))⁻¹ := by
    intro z hz
    have hz' : ‖(z - c) / (a - c)‖ < 1 := by
      rw [← ofReal_norm, eball_ofReal, mem_ball_iff_norm] at hz
      rwa [norm_div, div_lt_one (norm_pos_iff.2 hd)]
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hz').mul_left ((a - c) ^ (k + 1))⁻¹
    have hval : ((a - c) ^ (k + 1))⁻¹ * (1 / (1 - (z - c) / (a - c)) ^ (k + 1)) =
        ((a - z) ^ (k + 1))⁻¹ := by
      rw [one_div, ← mul_inv, ← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hd,
        sub_sub_sub_cancel_right]
    rw [hval] at h
    refine h.congr_fun fun n ↦ ?_
    have hexp : -(n : ℤ) - k - 1 = -((n + (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, pow_add, mul_inv, div_pow, smul_eq_mul]
    ring
  have hρa' : ENNReal.ofReal ρ < ‖a - c‖ₑ := by
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.2 hd)]
  rw [circleLaurentCoeff_eq_of_hasSum hsum hρ hρa' n]
  split_ifs with hn
  · rw [Int.toNat_of_nonneg hn]
  · rfl

/-- The Laurent coefficients of the simple pole `z ↦ (a - z)⁻¹` on a circle about `c` of radius
`ρ` with `0 < ρ < ‖a - c‖` (so `a` lies outside the disc) are those of its geometric expansion
`∑_{n ≥ 0} (z - c) ^ n / (a - c) ^ (n + 1)`. -/
theorem circleLaurentCoeff_inv_sub_of_lt_norm {a c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρa : ρ < ‖a - c‖)
    (n : ℤ) :
    circleLaurentCoeff (fun z => (a - z)⁻¹) c ρ n = if 0 ≤ n then (a - c) ^ (-n - 1) else 0 := by
  simpa using circleLaurentCoeff_inv_sub_pow_of_lt_norm hρ hρa 0 n

/-- **Pointwise Laurent expansion on a closed annulus.** If `f` is continuous on the closed annulus
`Metric.closedBall c R \ Metric.ball c r` and complex-differentiable outside a countable set in the
open annulus, then at every `w ∈ Metric.ball c R` with `r < dist w c` and for every positive
integrating radius `ρ ∈ [r, R]`, the Laurent series with coefficients `circleLaurentCoeff f c ρ`
converges to `f w`. The condition `r < dist w c` is only required when `0 < r`: for `r ≤ 0`, `f` is
continuous on `Metric.closedBall c R`, `w` ranges over the whole disc `Metric.ball c R` (centre
included), and the series is the Taylor series of `f`. That case is Mathlib's Cauchy integral
formula on a disc,
`Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`. -/
theorem hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c w : ℂ} {r ρ R : ℝ} {s : Set ℂ}
    (hρ : 0 < ρ) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (hs : s.Countable)
    (hw : w ∈ ball c R) (hrw : 0 < r → r < dist w c)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    HasSum (fun n : ℤ => (w - c) ^ n • circleLaurentCoeff f c ρ n) (f w) := by
  have hrR : r ≤ R := hrρ.trans hρR
  -- Coefficients at `R` agree with those at `ρ`.
  have hcoeff_R : ∀ n : ℤ, circleLaurentCoeff f c R n = circleLaurentCoeff f c ρ n := fun n =>
    circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hρ hρR hs
      (hc.mono fun z hz => ⟨hz.1, fun h => hz.2 (ball_subset_ball hrρ h)⟩)
      (fun z hz => hd z ⟨⟨hz.1.1, fun h => hz.1.2 (closedBall_subset_closedBall hrρ h)⟩, hz.2⟩) n
  have hint_R : CircleIntegrable f c R :=
    (hc.mono (sphere_subset_closedBall_sdiff_ball hrR le_rfl)).circleIntegrable
      (hρ.trans_le hρR).le
  have hpos : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • circleLaurentCoeff f c ρ (n : ℤ))
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
    refine (hasSum_circleLaurentCoeff_natCast hint_R hw).congr_fun fun n => ?_
    rw [zpow_natCast, hcoeff_R]
  rcases lt_or_ge 0 r with hr | hr
  · -- The negative coefficients at `ρ` agree with those at `r`; apply the two-circle formula.
    have hcoeff_r : ∀ n : ℤ, circleLaurentCoeff f c ρ n = circleLaurentCoeff f c r n := fun n =>
      circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hr hrρ hs
        (hc.mono fun z hz => ⟨closedBall_subset_closedBall hρR hz.1, hz.2⟩)
        (fun z hz => hd z ⟨⟨ball_subset_ball hρR hz.1.1, hz.1.2⟩, hz.2⟩) n
    have hint_r : CircleIntegrable f c r :=
      (hc.mono (sphere_subset_closedBall_sdiff_ball le_rfl hrR)).circleIntegrable hr.le
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
      refine (hasSum_circleLaurentCoeff_neg_add_one hr hint_r (hrw hr)).congr_fun fun n => ?_
      rw [hcoeff_r]
    have hcauchy :=
      two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
        hr.le hs ⟨hw, fun h => (hrw hr).not_ge (mem_closedBall.1 h)⟩ hc hd
    rw [smul_sub, sub_eq_add_neg] at hcauchy
    exact hcauchy ▸ hpos.of_nat_of_neg_add_one hneg
  · -- For `r ≤ 0`, `f` is continuous on the closed disc and the subsingleton `closedBall c r`
    -- joins the exceptional set: the negative coefficients vanish and the nonnegative part is
    -- Cauchy's integral formula on `C(c, R)`.
    rw [ball_eq_empty.2 hr, sdiff_empty] at hc
    have hs' : (closedBall c r ∪ s).Countable := (subsingleton_closedBall c hr).countable.union hs
    have hd' : ∀ z ∈ ball c R \ (closedBall c r ∪ s), DifferentiableAt ℂ f z := by
      simpa only [sdiff_sdiff] using hd
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        0 := by
      refine hasSum_zero.congr_fun fun n => ?_
      rw [circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg hρ.le hs'
        (hc.mono (closedBall_subset_closedBall hρR))
        (fun z hz => hd' z ⟨ball_subset_ball hρR hz.1, hz.2⟩) (by omega), smul_zero]
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        hs' hw hc hd'
    rw [← add_zero (f w), ← hcauchy]
    exact hpos.of_nat_of_neg_add_one hneg

/-- **Laurent's theorem on an open concentric annulus (with countable exceptional set).**
Let `0 ≤ r` and `r < ρ` with `ENNReal.ofReal ρ < R` (allowing `r = 0` for punctured disks and
`R = ⊤` for exteriors of closed disks or `ℂ \ {c}`). If `f : ℂ → E` is continuous on the open
annulus `Metric.eball c R \ Metric.closedBall c r` and complex-differentiable outside a countable
set `s`, then `f` has the convergent Laurent series with coefficients `circleLaurentCoeff f c ρ`
throughout `Metric.eball c R \ Metric.closedBall c r`. -/
theorem hasLaurentSeriesOnAnnulus_of_differentiable_off_countable
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞} {s : Set ℂ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) (hs : s.Countable)
    (hc : ContinuousOn f (eball c R \ closedBall c r))
    (hd : ∀ z ∈ (eball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c ρ) c r R where
  r_nonneg := hr
  r_lt := (ENNReal.ofReal_le_ofReal hrρ.le).trans_lt hρR
  hasSum {w} hw := by
    have hrw : r < dist w c := not_le.mp (mt mem_closedBall.mpr hw.2)
    let r' : ℝ := (r + min ρ (dist w c)) / 2
    have hrr' : r < r' := by
      have hmin : r < min ρ (dist w c) := lt_min hrρ hrw
      dsimp [r']; linarith
    have hr'ρ : r' ≤ ρ := by
      have hle : min ρ (dist w c) ≤ ρ := min_le_left _ _
      dsimp [r']; linarith
    have hr'w : r' < dist w c := by
      have hle : min ρ (dist w c) ≤ dist w c := min_le_right _ _
      dsimp [r']; linarith
    have hwR : ENNReal.ofReal (dist w c) < R := by simpa only [mem_eball, edist_dist] using hw.1
    obtain ⟨R', -, hR'_gt, hR'R⟩ := ENNReal.lt_iff_exists_real_btwn.1 (max_lt hρR hwR)
    have hρR' : ρ ≤ R' :=
      (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_left _ _).trans_lt hR'_gt)).1.le
    have hwR' : dist w c < R' :=
      (ENNReal.ofReal_lt_ofReal_iff'.1 ((le_max_right _ _).trans_lt hR'_gt)).1
    have hsub : closedBall c R' \ ball c r' ⊆ eball c R \ closedBall c r :=
      closedBall_sdiff_ball_subset_eball_sdiff_closedBall hrr' hR'R
    exact hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
      (hr.trans_lt hrρ) hr'ρ hρR' hs hwR' (fun _ => hr'w) (hc.mono hsub)
      (fun z hz => hd z ⟨hsub ⟨ball_subset_closedBall hz.1.1,
        fun h => hz.1.2 (ball_subset_closedBall h)⟩, hz.2⟩)

/-- **Laurent's theorem on an open concentric annulus.** Every function `f : ℂ → E` into a complex
Banach space that is complex-differentiable on `Metric.eball c R \ Metric.closedBall c r` (`0 ≤ r`,
`r < ρ`, `ENNReal.ofReal ρ < R`) expands in a convergent Laurent series with coefficients
`circleLaurentCoeff f c ρ`. -/
theorem _root_.DifferentiableOn.hasLaurentSeriesOnAnnulus
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (eball c R \ closedBall c r))
    (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c ρ) c r R := by
  have hopen : IsOpen (eball c R \ closedBall c r) := isOpen_eball.sdiff isClosed_closedBall
  exact hasLaurentSeriesOnAnnulus_of_differentiable_off_countable hr hrρ hρR countable_empty
    hf.continuousOn fun z hz => (hf z hz.1).differentiableAt (hopen.mem_nhds hz.1)

/-- **Laurent's theorem on the punctured plane `{c}ᶜ`.** Every function `f : ℂ → E` into a complex
Banach space that is complex-differentiable on `{c}ᶜ` expands in a globally convergent Laurent
series on `{c}ᶜ` with coefficients `circleLaurentCoeff f c ρ` for any positive radius `ρ`. -/
theorem _root_.DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton
    {f : ℂ → E} {c : ℂ} {ρ : ℝ} (hf : DifferentiableOn ℂ f {c}ᶜ) (hρ : 0 < ρ) :
    HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c ρ) c 0 ⊤ := by
  have hdiff : DifferentiableOn ℂ f (eball c ⊤ \ closedBall c 0) := by
    rwa [eball_top, closedBall_zero, ← compl_eq_univ_sdiff]
  exact hdiff.hasLaurentSeriesOnAnnulus le_rfl hρ ENNReal.ofReal_lt_top

/-- For a complete target space `E`, complex differentiability on a nonempty open concentric annulus
is equivalent to admitting a convergent Laurent series on that annulus. -/
theorem differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus
    {f : ℂ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R) :
    DifferentiableOn ℂ f (eball c R \ closedBall c r) ↔
      ∃ a : ℤ → E, HasLaurentSeriesOnAnnulus f a c r R := by
  refine ⟨fun hf => ?_, fun ⟨_, ha⟩ => ha.differentiableOn⟩
  obtain ⟨ρ, -, hrρ, hρR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hrR
  exact ⟨circleLaurentCoeff f c ρ,
    hf.hasLaurentSeriesOnAnnulus hr (ENNReal.ofReal_lt_ofReal_iff'.1 hrρ).1 hρR⟩

/-- For a complete target space `E`, complex analyticity on a nonempty open concentric annulus is
equivalent to admitting a convergent Laurent series on that annulus. -/
theorem analyticOnNhd_iff_exists_hasLaurentSeriesOnAnnulus
    {f : ℂ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R) :
    AnalyticOnNhd ℂ f (eball c R \ closedBall c r) ↔
      ∃ a : ℤ → E, HasLaurentSeriesOnAnnulus f a c r R :=
  ⟨fun hf => (differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus hr hrR).mp hf.differentiableOn,
    fun ⟨_, ha⟩ => ha.analyticOnNhd⟩

/-! ### Removable-singularity characterization on punctured disks -/

namespace HasLaurentSeriesOnAnnulus

private theorem coeff_eq_of_hasFPowerSeriesOnBall_eventuallyEq
    {f g : ℂ → E} {a : ℤ → E} {p : FormalMultilinearSeries ℂ ℂ E} {c : ℂ} {R R₀ : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (hp : HasFPowerSeriesOnBall g p c R₀)
    (hfg : f =ᶠ[𝓝[≠] c] g) :
    a = fun n : ℤ => if 0 ≤ n then p.coeff n.toNat else 0 := by
  obtain ⟨ε, hε, hεfg⟩ := EMetric.mem_nhdsWithin_iff.1 hfg.symm
  let R₁ : ℝ≥0∞ := min R (min R₀ ε)
  have hR₁_pos : ENNReal.ofReal 0 < R₁ := by
    simpa [R₁] using lt_min h.outerRadius_pos (lt_min hp.r_pos hε)
  have h₁ := h.mono le_rfl (min_le_left _ _) hR₁_pos
  have h₂_g := hp.hasLaurentSeriesOnAnnulus.mono le_rfl
    ((min_le_right _ _).trans (min_le_left _ _)) hR₁_pos
  have h₂ := h₂_g.congr fun z hz => hεfg ⟨eball_subset_eball
    ((min_le_right _ _).trans (min_le_right _ _)) hz.1, by simpa using hz.2⟩
  exact h₁.coeff_unique h₂

/-- If `f` has a Laurent series on `Metric.eball c R \ {c}` and agrees on a punctured neighborhood
of `c` with a function analytic at `c`, then all negative-degree coefficients of `a` vanish. -/
theorem coeff_neg_add_one_eq_zero_of_analyticAt {f g : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (hg : AnalyticAt ℂ g c) (hfg : f =ᶠ[𝓝[≠] c] g)
    (k : ℕ) : a (-((k : ℤ) + 1)) = 0 := by
  obtain ⟨p, R₀, hp⟩ := hg
  simpa only [← Int.negSucc_eq, Int.negSucc_not_nonneg, ↓reduceIte] using
    congrFun (h.coeff_eq_of_hasFPowerSeriesOnBall_eventuallyEq hp hfg) (-((k : ℤ) + 1))

/-- If `f` has a Laurent series on `Metric.eball c R \ {c}` and agrees on a punctured neighborhood
of `c` with a function `g` analytic at `c`, then `a 0 = g c`. -/
theorem coeff_zero_eq_of_analyticAt {f g : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) (hg : AnalyticAt ℂ g c) (hfg : f =ᶠ[𝓝[≠] c] g) :
    a 0 = g c := by
  obtain ⟨p, R₀, hp⟩ := hg
  have heq := congrFun (h.coeff_eq_of_hasFPowerSeriesOnBall_eventuallyEq hp hfg) 0
  simpa [FormalMultilinearSeries.coeff] using heq.trans (hp.coeff_zero 1)

/-- **Characterization of removable singularities via Laurent coefficients.** A function with a
convergent Laurent series on `Metric.eball c R \ {c}` agrees on a punctured neighborhood of `c`
with a function analytic at `c` if and only if all of its negative-degree coefficients vanish. -/
theorem exists_analyticAt_eventuallyEq_iff {f : ℂ → E} {a : ℤ → E} {c : ℂ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c 0 R) :
    (∃ g : ℂ → E, AnalyticAt ℂ g c ∧ f =ᶠ[𝓝[≠] c] g) ↔
      ∀ k : ℕ, a (-((k : ℤ) + 1)) = 0 := by
  refine ⟨fun ⟨g, hg, hfg⟩ k => h.coeff_neg_add_one_eq_zero_of_analyticAt hg hfg k, fun ha => ?_⟩
  refine ⟨Function.update f c (a 0),
    (h.analyticOnNhd_update_of_neg_eq_zero ha) c (mem_eball_self h.outerRadius_pos), ?_⟩
  exact eventually_nhdsWithin_iff.2
    (Eventually.of_forall fun z hzc => (Function.update_of_ne hzc _ _).symm)

/-- **Equality of singular germs modulo analytic germs via Laurent coefficients.** Two functions
admitting Laurent expansions on punctured disks around `c` differ on `𝓝[≠] c` by a function
analytic at `c` if and only if they have the same negative-degree Laurent coefficients. -/
theorem exists_analyticAt_sub_eventuallyEq_iff {f₁ f₂ : ℂ → E} {a₁ a₂ : ℤ → E} {c : ℂ}
    {R₁ R₂ : ℝ≥0∞} (h₁ : HasLaurentSeriesOnAnnulus f₁ a₁ c 0 R₁)
    (h₂ : HasLaurentSeriesOnAnnulus f₂ a₂ c 0 R₂) :
    (∃ g : ℂ → E, AnalyticAt ℂ g c ∧ f₁ - f₂ =ᶠ[𝓝[≠] c] g) ↔
      ∀ k : ℕ, a₁ (-((k : ℤ) + 1)) = a₂ (-((k : ℤ) + 1)) := by
  have hmin : ENNReal.ofReal 0 < min R₁ R₂ := by
    simpa only [ENNReal.ofReal_zero] using lt_min h₁.outerRadius_pos h₂.outerRadius_pos
  have hsub := (h₁.mono le_rfl (min_le_left _ _) hmin).sub
    (h₂.mono le_rfl (min_le_right _ _) hmin)
  simpa only [Pi.sub_def, sub_eq_zero] using hsub.exists_analyticAt_eventuallyEq_iff

/-- Two functions admitting Laurent expansions on punctured disks around `c` have the same global
negative Laurent part `laurentNegPart` if and only if their difference agrees on `𝓝[≠] c` with a
function analytic at `c`. -/
theorem laurentNegPart_eq_iff {f₁ f₂ : ℂ → E} {a₁ a₂ : ℤ → E} {c : ℂ} {R₁ R₂ : ℝ≥0∞}
    (h₁ : HasLaurentSeriesOnAnnulus f₁ a₁ c 0 R₁)
    (h₂ : HasLaurentSeriesOnAnnulus f₂ a₂ c 0 R₂) :
    laurentNegPart a₁ c = laurentNegPart a₂ c ↔
      ∃ g : ℂ → E, AnalyticAt ℂ g c ∧ f₁ - f₂ =ᶠ[𝓝[≠] c] g := by
  refine ⟨fun hneg => ?_, fun h => ?_⟩
  · refine ⟨laurentPosPart a₁ c - laurentPosPart a₂ c,
      (h₁.analyticOnNhd_laurentPosPart c (mem_eball_self h₁.outerRadius_pos)).sub
        (h₂.analyticOnNhd_laurentPosPart c (mem_eball_self h₂.outerRadius_pos)), ?_⟩
    filter_upwards [h₁.eventuallyEq_laurentPosPart_add_laurentNegPart,
      h₂.eventuallyEq_laurentPosPart_add_laurentNegPart] with w hw₁ hw₂
    simp only [Pi.sub_apply, hw₁, hw₂, Pi.add_apply, congrFun hneg w, add_sub_add_right_eq_sub]
  · have hk := (h₁.exists_analyticAt_sub_eventuallyEq_iff h₂).mp h
    funext w
    simp_rw [laurentNegPart_def, hk]

end HasLaurentSeriesOnAnnulus

/-- **Global singular representative of an isolated singularity.** If `f : ℂ → E` is
complex-differentiable on a punctured neighborhood of `c : ℂ`, its negative Laurent part on a small
punctured disk around `c` defines a function `q : ℂ → E` that is complex-analytic on the entire
punctured plane `{c}ᶜ`, vanishes along `Filter.cocompact ℂ`, and differs from `f` on `𝓝[≠] c` by a
function complex-analytic at `c`. -/
theorem exists_analyticOnNhd_compl_singleton_tendsto_cocompact_sub_analyticAt
    {f : ℂ → E} {c : ℂ} (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) :
    ∃ q : ℂ → E, AnalyticOnNhd ℂ q {c}ᶜ ∧ Tendsto q (cocompact ℂ) (𝓝 0) ∧
      ∃ g : ℂ → E, AnalyticAt ℂ g c ∧ ∀ᶠ z in 𝓝[≠] c, f z - q z = g z := by
  obtain ⟨R, hR_pos, hR⟩ := eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hf)
  let R' : ℝ≥0∞ := ENNReal.ofReal R
  have hf_ann : DifferentiableOn ℂ f (eball c R' \ closedBall c 0) := by
    rw [eball_ofReal, closedBall_zero]
    exact fun z ⟨hz_ball, hz_ne⟩ => (hR z hz_ball hz_ne).differentiableWithinAt
  have hρR : ENNReal.ofReal (R / 2) < R' :=
    (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (half_lt_self hR_pos)
  have hL : HasLaurentSeriesOnAnnulus f (circleLaurentCoeff f c (R / 2)) c 0 R' :=
    hf_ann.hasLaurentSeriesOnAnnulus le_rfl (half_pos hR_pos) hρR
  refine ⟨laurentNegPart (circleLaurentCoeff f c (R / 2)) c,
    by simpa only [closedBall_zero] using hL.analyticOnNhd_laurentNegPart,
    hL.tendsto_laurentNegPart_cocompact,
    laurentPosPart (circleLaurentCoeff f c (R / 2)) c,
    hL.analyticOnNhd_laurentPosPart c (mem_eball_self hL.outerRadius_pos), ?_⟩
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds c hR_pos) {c}] with z hz
  have hz_ann : z ∈ eball c R' \ closedBall c 0 := by
    rwa [eball_ofReal, closedBall_zero]
  exact sub_eq_of_eq_add (hL.eq_laurentPosPart_add_laurentNegPart hz_ann)

/-! ### Term-by-term differentiation of Laurent series -/

namespace HasLaurentSeriesOnAnnulus

/-- **Term-by-term differentiation of a convergent Laurent series.** If `f` has the Laurent series
with coefficients `a` on an open annulus, then `deriv f` has the Laurent series with coefficients
`n ↦ ((n + 1 : ℤ) : ℂ) • a (n + 1)` on the same open annulus. -/
theorem deriv {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    HasLaurentSeriesOnAnnulus (_root_.deriv f)
      (fun n : ℤ => ((n + 1 : ℤ) : ℂ) • a (n + 1)) c r R := by
  have hopen : IsOpen (eball c R \ closedBall c r) := isOpen_eball.sdiff isClosed_closedBall
  obtain ⟨ρ, hrρ, hρR⟩ := h.exists_radius
  have hser := (h.differentiableOn.deriv hopen).hasLaurentSeriesOnAnnulus h.r_nonneg hrρ hρR
  have hcoeff : circleLaurentCoeff (_root_.deriv f) c ρ =
      fun n : ℤ => ((n + 1 : ℤ) : ℂ) • a (n + 1) := by
    funext n
    rw [circleLaurentCoeff_deriv h.differentiableOn h.r_nonneg hrρ hρR n,
      h.circleLaurentCoeff_eq hrρ hρR (n + 1)]
  rwa [hcoeff] at hser

/-- Unshifted term-by-term differentiation formula: on the open annulus,
`∑_{n ∈ ℤ} (n * (w - c) ^ (n - 1)) • a n` converges to `deriv f w`. -/
theorem hasSum_deriv {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hw : w ∈ eball c R \ closedBall c r) :
    HasSum (fun n : ℤ => ((n : ℂ) * (w - c) ^ (n - 1)) • a n) (_root_.deriv f w) := by
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff]
  refine (h.deriv.hasSum hw).congr_fun fun n => ?_
  simp only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_comm, mul_smul]

end HasLaurentSeriesOnAnnulus

end CompleteSpace

end TauCeti
