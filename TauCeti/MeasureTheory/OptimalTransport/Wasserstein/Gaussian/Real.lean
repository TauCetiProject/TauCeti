/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rademacher
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PositivePart
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Moments.Variance

/-!
# Wasserstein distances to Gaussian laws on the real line

A real Gaussian law `N(m, v)` has finite moments of every finite order. So it lies in the
finite-moment component of the `p`-Wasserstein distance for every finite `p`: by
`TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment`, a probability law on `ℝ`
is at finite `W_p`-distance from `N(m, v)` exactly when it has a finite `p`-th moment. For the law
of a random variable `X` this says that `X` is in `Lᵖ`, so for `p = 1` that `X` is integrable.

The distance from `N(m, v)` to the unit mass at its mean is the mean absolute deviation, so
`W₁(δ_m, N(m, v)) = √(2v/π)`. The distance from `N(0, v)` to the Rademacher law, with masses
`1/2` at `±1`, is `E | |X| - 1 |`, an instance of the formula
`TauCeti.wassersteinEDist_rademacherMeasure_of_isNegInvariant` for symmetric laws. For `v = 1` it
is `4 (Φ(1) + φ(1)) - 2 φ(0) - 3 = 0.5353…`, with `Φ` the distribution function and `φ` the density
of the standard normal law. These values
are the reference points against which bounds on the distance to the standard normal law, such as
those of Stein's method, are tested. Conversely, weak duality with the `1`-Lipschitz function `|x|`
bounds the distance from `N(0, v)` to any measure `μ` from below by
`E|X| - ∫ |x| dμ = √(2v/π) - ∫ |x| dμ`.

## Main results

* `TauCeti.hasFiniteMoment_gaussianReal`: a real Gaussian law has a finite `p`-th moment for every
  finite `p`.
* `TauCeti.wassersteinEDist_map_gaussianReal_ne_top_iff`: for finite `p`, the law of `X` is at
  finite `W_p`-distance from `N(m, v)` exactly when `X` is in `Lᵖ`.
* `TauCeti.wassersteinEDist_dirac_gaussianReal`: `W₁(δ_m, N(m, v)) = √(2v/π)`.
* `TauCeti.wassersteinEDist_rademacherMeasure_gaussianReal`: the `W₁`-distance from the
  Rademacher law to `N(0, v)` is `E | |X| - 1 |`.
* `TauCeti.wassersteinEDist_rademacherMeasure_gaussianReal_zero_one`: its value
  `4 Φ(1) + 4 φ(1) - 2 φ(0) - 3` for `v = 1`.
* `TauCeti.ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal`:
  `√(2v/π) - ∫ |x| dμ ≤ W₁(μ, N(0, v))`.
* `TauCeti.wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs`:
  `W₁(μ, N(m, v)) ≤ √(2v/π) + ∫ |x - m| dμ` for a probability measure `μ` with a finite first
  moment.
* `TauCeti.wassersteinEDist_map_gaussianReal_integral_le`: the law of a square-integrable variable
  `X` is within `√Var(X) + √(2v/π)` of the Gaussian law `N(E X, v)` with the same mean.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti

/-- A real Gaussian law has a finite `p`-th moment for every finite exponent `p`. -/
theorem hasFiniteMoment_gaussianReal {p : ℝ≥0∞} (hp : p ≠ ∞) (m : ℝ) (v : ℝ≥0) :
    HasFiniteMoment p (gaussianReal m v) :=
  hasFiniteMoment_iff_memLp_id.2 (memLp_id_gaussianReal' p hp)

/-- For a finite exponent `p`, the law of a random variable `X` is at finite `p`-Wasserstein
distance from a real Gaussian law exactly when `X` is in `Lᵖ`. For `p = 1` the right side is
integrability of `X`, by `MeasureTheory.memLp_one_iff_integrable`. -/
theorem wassersteinEDist_map_gaussianReal_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ∞) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (m : ℝ) (v : ℝ≥0) :
    wassersteinEDist p (P.map X) (gaussianReal m v) ≠ ∞ ↔ MemLp X p P := by
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  rw [wassersteinEDist_comm measurable_edist,
    ← hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_gaussianReal hp m v), hasFiniteMoment_iff_memLp_id,
    memLp_map_measure_iff aestronglyMeasurable_id hX, Function.id_comp]

/-- The `1`-Wasserstein distance from a Gaussian law to the unit mass at its mean is its mean
absolute deviation: `W₁(δ_m, N(m, v)) = E|X - m| = √(2v/π)`. -/
theorem wassersteinEDist_dirac_gaussianReal (m : ℝ) (v : ℝ≥0) :
    wassersteinEDist 1 (Measure.dirac m) (gaussianReal m v) = ENNReal.ofReal √(2 * v / π) := by
  have hdist (x : ℝ) : dist m x = |x - m| := by rw [dist_comm, Real.dist_eq]
  have hint : Integrable (fun x : ℝ => dist m x) (gaussianReal m v) := by
    simp_rw [hdist]
    exact ((memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).sub (integrable_const m)).abs
  rw [wassersteinEDist_one_dirac_left measurable_edist hint]
  simp_rw [hdist]
  exact congrArg _ HasLaw.id.integral_abs_sub_gaussianReal

/-- The Rademacher law, with masses `1/2` at `±1`, is at `1`-Wasserstein distance
`E | |X| - 1 |` from a centred Gaussian law `X ∼ N(0, v)`, for every `v`. -/
theorem wassersteinEDist_rademacherMeasure_gaussianReal (v : ℝ≥0) :
    wassersteinEDist 1 Probability.rademacherMeasure (gaussianReal 0 v) =
      ENNReal.ofReal (∫ x, |(|x| - 1)| ∂gaussianReal 0 v) :=
  wassersteinEDist_rademacherMeasure_of_isNegInvariant
    (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 v)

/-- The `1`-Wasserstein distance from the Rademacher law, with masses `1/2` at `±1`, to the
standard Gaussian law is `4 Φ(1) + 4 φ(1) - 2 φ(0) - 3`, where `Φ` and `φ` are the distribution
function and the density of the latter. -/
theorem wassersteinEDist_rademacherMeasure_gaussianReal_zero_one :
    wassersteinEDist 1 Probability.rademacherMeasure (gaussianReal 0 1) =
      ENNReal.ofReal (4 * cdf (gaussianReal 0 1) 1 + 4 * gaussianPDFReal 0 1 1 -
        2 * gaussianPDFReal 0 1 0 - 3) := by
  rw [wassersteinEDist_rademacherMeasure_gaussianReal]
  congr 1
  have hx : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hp (k : ℝ) : Integrable (fun x ↦ max (x - k) 0) (gaussianReal 0 1) :=
    (hx.sub (integrable_const k)).pos_part
  -- the integrand is piecewise linear, with kinks at `-1`, `0` and `1`
  have key (x : ℝ) : |(|x| - 1)| =
      2 * max (x - -1) 0 - 2 * max (x - 0) 0 + 2 * max (x - 1) 0 - (x + 1) := by
    rcases le_total 0 x with h0 | h0 <;> rcases le_total 1 x with h1 | h1 <;>
      rcases le_total (-1) x with h2 | h2 <;>
      grind
  simp_rw [key]
  have hq (k : ℝ) : Integrable (fun x ↦ 2 * max (x - k) 0) (gaussianReal 0 1) :=
    (hp k).const_mul 2
  have h1 : Integrable (fun x ↦ 2 * max (x - -1) 0 - 2 * max (x - 0) 0) (gaussianReal 0 1) :=
    (hq _).sub (hq _)
  have h2 : Integrable (fun x ↦ 2 * max (x - -1) 0 - 2 * max (x - 0) 0 + 2 * max (x - 1) 0)
      (gaussianReal 0 1) := h1.add (hq 1)
  have h3 : Integrable (fun x : ℝ ↦ x + 1) (gaussianReal 0 1) := hx.add (integrable_const 1)
  rw [integral_sub h2 h3, integral_add h1 (hq 1),
    integral_sub (hq _) (hq _), integral_add hx (integrable_const 1)]
  simp only [integral_const_mul, Probability.integral_max_sub_gaussianReal,
    integral_id_gaussianReal, Measure.measureReal_Ioi_eq_one_sub_cdf,
    Probability.cdf_gaussianReal_zero_one_neg, Probability.gaussianPDFReal_zero_neg]
  simp
  ring

/-- Every measure `μ` on `ℝ` is at `1`-Wasserstein distance at least
`E|X| - ∫ |x| dμ = √(2v/π) - ∫ |x| dμ` from a centred Gaussian law `X ∼ N(0, v)`, by
Kantorovich–Rubinstein weak duality with the `1`-Lipschitz function `|x|`. If `|x|` is not
`μ`-integrable, the distance is infinite. -/
theorem ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal (μ : Measure ℝ) (v : ℝ≥0) :
    ENNReal.ofReal (√(2 * v / π) - ∫ x, |x| ∂μ) ≤ wassersteinEDist 1 μ (gaussianReal 0 v) := by
  by_cases hW : wassersteinEDist 1 μ (gaussianReal 0 v) = ∞
  · simp [hW]
  rw [wassersteinEDist_comm measurable_edist] at hW
  have := isProbabilityMeasure_right_of_wassersteinEDist_ne_top hW
  have hμ : Integrable (fun x => |x|) μ :=
    (memLp_one_iff_integrable.1 <| hasFiniteMoment_iff_memLp_id.1 <|
      (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        (hasFiniteMoment_gaussianReal ENNReal.one_ne_top 0 v)).2 hW).abs
  have hlip : LipschitzWith 1 (fun x : ℝ => -|x|) := by
    simp_rw [← Real.norm_eq_abs]
    exact lipschitzWith_one_norm.neg
  have hd := ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hμ.neg
    (Probability.integrable_abs_gaussianReal 0 v).neg
  rwa [integral_neg, integral_neg, Probability.integral_abs_gaussianReal, neg_sub_neg] at hd

/-- A probability measure `μ` on `ℝ` with a finite first moment is at `1`-Wasserstein distance at
most `E|X - m| + ∫ |x - m| dμ = √(2v/π) + ∫ |x - m| dμ` from a Gaussian law `X ∼ N(m, v)`, by the
triangle inequality through the unit mass at `m`. -/
theorem wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable (fun x => x) μ) (m : ℝ) (v : ℝ≥0) :
    wassersteinEDist 1 μ (gaussianReal m v) ≤
      ENNReal.ofReal (√(2 * v / π) + ∫ x, |x - m| ∂μ) := by
  have hm : wassersteinEDist 1 μ (Measure.dirac m) = ENNReal.ofReal (∫ x, |x - m| ∂μ) := by
    simp_rw [← Real.dist_eq]
    refine wassersteinEDist_one_dirac_right measurable_edist ?_
    simp_rw [Real.dist_eq]
    exact (hμ.sub (integrable_const m)).abs
  refine (wassersteinEDist_triangle measurable_edist le_rfl μ (Measure.dirac m) _).trans_eq ?_
  rw [hm, wassersteinEDist_dirac_gaussianReal, add_comm,
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (integral_nonneg fun x => abs_nonneg _)]

/-- The law of a square-integrable random variable `X` is within `√Var(X) + √(2v/π)` of the Gaussian
law `N(E X, v)` with the same mean, in the `1`-Wasserstein distance, since `E|X - E X| ≤ √Var(X)`.
In particular every standardised law is within `1 + √(2/π)` of `N(0, 1)`. -/
theorem wassersteinEDist_map_gaussianReal_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (v : ℝ≥0) :
    wassersteinEDist 1 (P.map X) (gaussianReal P[X] v) ≤
      ENNReal.ofReal (√Var[X; P] + √(2 * v / π)) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have hint : Integrable (fun x => x) (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm).2 (hX.integrable one_le_two)
  refine (wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs hint P[X] v).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_map hXm (by fun_prop), add_comm]
  gcongr
  exact integral_abs_sub_integral_le_sqrt_variance hX

end TauCeti
