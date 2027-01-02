/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.InformationTheory.Hellinger.Integral
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The Hellinger affinity and the squared Hellinger distance

For measures `P` and `Q` on a measurable space, with densities `p = dP/dν` and `q = dQ/dν`
relative to `ν = P + Q`, the *Hellinger affinity* is `∫ √(p q) dν` and the *squared Hellinger
distance* is `2 (1 - ∫ √(p q) dν)`. For probability measures the latter equals
`∫ (√(dP/dμ) - √(dQ/dμ))² dμ` for every σ-finite measure `μ` dominating `P` and `Q`. The
normalization is Tsybakov's: the squared distance is not halved, and takes values in `[0, 2]`.

These quantities measure how far apart two probability laws are. The affinity bounds the least
total error of a test between two laws from below, and it is multiplicative over products of
laws, which is why it is used in lower bounds involving many independent observations.

## Main definitions

* `TauCeti.hellingerAffinity P Q`: the Hellinger affinity `∫ √(dP/dν · dQ/dν) dν`, with
  `ν = P + Q`.
* `TauCeti.sqHellinger P Q`: the squared Hellinger distance `2 (1 - hellingerAffinity P Q)`.

## Main results

* `MeasureTheory.Measure.hellingerAffinity_eq_integral_sqrt_rnDeriv` expresses the affinity
  as the integral of the square root of the Radon–Nikodym derivative.
* `MeasureTheory.Measure.integral_two_mul_sqrt_rnDeriv_sub_one` identifies the mean of
  `2 (√(dP/dQ) - 1)` under a probability law `Q` with `-sqHellinger P Q` for finite `P`.
* `MeasureTheory.Measure.AbsolutelyContinuous.sqHellinger_eq_norm_sub_sq` expresses the
  squared distance of probability laws as the squared norm of the difference in `L²(μ)`.

* `TauCeti.hellingerAffinity_eq_toReal_hellingerIntegral`, `TauCeti.hellingerIntegral_one_half`:
  for σ-finite measures the affinity is the `toReal` value of the Hellinger integral of order `1/2`,
  and for finite measures that integral is the affinity.
* `TauCeti.hellingerAffinity_eq_integral`: for σ-finite `P` and `Q`, the affinity may be computed
  from the densities with respect to any σ-finite measure dominating both measures.
* `TauCeti.hellingerAffinity_eq_integral_of_eq_withDensity`: the affinity of σ-finite measures with
  densities `f` and `g` with respect to a σ-finite `μ` is `∫ √(f g) dμ`.
* `TauCeti.sqHellinger_withDensity_sq_div_le`: the squared distance between the normalized
  densities `a² / ∫ a²` and `b² / ∫ b²` is at most `∫ (a - b)² / √(∫ a² ∫ b²)`.
* `MeasurableEmbedding.hellingerAffinity_map`: the affinity of σ-finite measures is invariant under
  measurable embeddings.
* `TauCeti.sqHellinger_eq_integral`: for probability measures,
  `sqHellinger P Q = ∫ (√(dP/dμ) - √(dQ/dμ))² dμ` for any σ-finite dominating `μ`.
* `TauCeti.ofReal_sqrt_sqHellinger_eq_eLpNorm`: for probability measures, the Hellinger distance
  `√(sqHellinger P Q)` is the `L²(μ)` seminorm of `√(dP/dμ) - √(dQ/dμ)`.
* `TauCeti.hellingerAffinity_zero_left`, `TauCeti.hellingerAffinity_zero_right`: the affinity with
  the zero measure is `0`.
* `TauCeti.hellingerAffinity_mem_Icc`, `TauCeti.sqHellinger_mem_Icc`: for probability measures
  the affinity lies in `[0, 1]` and the squared distance in `[0, 2]`.
* `TauCeti.sqHellinger_eq_zero_iff`: for probability measures, the squared distance vanishes exactly
  on the diagonal.
* `TauCeti.sqrt_sqHellinger_triangle`: the Hellinger distance `√(sqHellinger P Q)`, symmetric by
  `TauCeti.sqHellinger_comm`, satisfies the triangle inequality, so it is a metric on
  probability measures.
* `TauCeti.hellingerAffinity_eq_zero_iff`, `TauCeti.hellingerAffinity_pos_iff`,
  `TauCeti.sqHellinger_eq_two_iff`: for finite measures the affinity vanishes, and for probability
  measures the squared distance is maximal, exactly when they are mutually singular.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 2.3
  and its properties (i)–(iii), p. 83.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Hellinger affinity `∫ √(p q) dν` of two measures `P` and `Q`, where `p` and `q` are the
densities of `P` and `Q` with respect to `ν = P + Q`. By `hellingerAffinity_eq_integral`, for
σ-finite `P` and `Q` any σ-finite measure dominating both gives the same value. -/
noncomputable def hellingerAffinity (P Q : Measure X) : ℝ :=
  ∫ x, √((P.rnDeriv (P + Q) x).toReal * (Q.rnDeriv (P + Q) x).toReal) ∂(P + Q)

/-- The squared Hellinger distance `2 (1 - hellingerAffinity P Q)`. For probability measures it
is `∫ (√p - √q)²` (`sqHellinger_eq_integral`) and lies in `[0, 2]` (`sqHellinger_mem_Icc`); it is
not halved. -/
noncomputable def sqHellinger (P Q : Measure X) : ℝ := 2 * (1 - hellingerAffinity P Q)

section Basic

variable (P Q : Measure X)

/-- The defining formula of the Hellinger affinity, with densities relative to `P + Q`. -/
theorem hellingerAffinity_def :
    hellingerAffinity P Q =
      ∫ x, √((P.rnDeriv (P + Q) x).toReal * (Q.rnDeriv (P + Q) x).toReal) ∂(P + Q) :=
  (rfl)

/-- The defining formula of the squared Hellinger distance. -/
theorem sqHellinger_def : sqHellinger P Q = 2 * (1 - hellingerAffinity P Q) := (rfl)

/-- The Hellinger affinity is symmetric. -/
theorem hellingerAffinity_comm : hellingerAffinity P Q = hellingerAffinity Q P := by
  simp only [hellingerAffinity, add_comm Q P, mul_comm]

/-- The Hellinger affinity with the zero measure is `0`. -/
@[simp]
theorem hellingerAffinity_zero_left : hellingerAffinity 0 Q = 0 := by
  rw [hellingerAffinity_def, zero_add]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.rnDeriv_zero Q] with x hx
  simp [hx]

/-- The Hellinger affinity with the zero measure is `0`. -/
@[simp]
theorem hellingerAffinity_zero_right : hellingerAffinity P 0 = 0 := by
  rw [hellingerAffinity_comm, hellingerAffinity_zero_left]

/-- The squared Hellinger distance is symmetric. -/
theorem sqHellinger_comm : sqHellinger P Q = sqHellinger Q P := by
  rw [sqHellinger, sqHellinger, hellingerAffinity_comm]

/-- The Hellinger affinity is nonnegative. -/
theorem hellingerAffinity_nonneg : 0 ≤ hellingerAffinity P Q :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- The squared Hellinger distance is at most `2`, since the affinity is nonnegative. -/
theorem sqHellinger_le_two : sqHellinger P Q ≤ 2 := by
  rw [sqHellinger]
  linarith [hellingerAffinity_nonneg P Q]

end Basic

/-- The `toReal` value of `∫⁻ f^(1/2) g^(1/2) dμ` is `∫ √(f g) dμ`, for densities `f`, `g` that are
finite almost everywhere. -/
private lemma toReal_lintegral_rpow_half_mul {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hf' : ∀ᵐ x ∂μ, f x < ∞)
    (hg' : ∀ᵐ x ∂μ, g x < ∞) :
    (∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 - 1 / 2 : ℝ) ∂μ).toReal =
      ∫ x, √((f x).toReal * (g x).toReal) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    (by fun_prop)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hf', hg'] with x hp hq
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hp.ne, ENNReal.ofReal_toReal hq.ne]

/-- The Hellinger affinity of σ-finite measures is the `toReal` value of their Hellinger integral
of order `1/2`. -/
theorem hellingerAffinity_eq_toReal_hellingerIntegral (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] : hellingerAffinity P Q = (hellingerIntegral (1 / 2) P Q).toReal := by
  rw [hellingerAffinity_def, hellingerIntegral_def, toReal_lintegral_rpow_half_mul
    (P.measurable_rnDeriv _).aemeasurable (Q.measurable_rnDeriv _).aemeasurable
    (P.rnDeriv_lt_top _) (Q.rnDeriv_lt_top _)]

/-- The Hellinger affinity is the integral of the square root of the density of the
absolutely continuous part of `P` with respect to `Q`. -/
theorem _root_.MeasureTheory.Measure.hellingerAffinity_eq_integral_sqrt_rnDeriv
    (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerAffinity P Q = ∫ x, √(P.rnDeriv Q x).toReal ∂Q := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral,
    hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl (by norm_num))]
  simpa using toReal_lintegral_rpow_half_mul (P.measurable_rnDeriv Q).aemeasurable
    (g := fun _ ↦ 1) aemeasurable_const (P.rnDeriv_lt_top Q)
    (ae_of_all _ fun _ ↦ ENNReal.one_lt_top)

/-- For finite `P` and probability `Q`, the `Q`-mean of `2 (√(dP/dQ) - 1)` equals
`-sqHellinger P Q`, even when `P` has a singular part relative to `Q`. -/
theorem _root_.MeasureTheory.Measure.integral_two_mul_sqrt_rnDeriv_sub_one
    (P Q : Measure X) [IsFiniteMeasure P] [IsProbabilityMeasure Q] :
    ∫ x, 2 * (√(P.rnDeriv Q x).toReal - 1) ∂Q = -sqHellinger P Q := by
  have hi := (P.memLp_two_sqrt_toReal_rnDeriv Q).integrable one_le_two
  rw [integral_const_mul, integral_sub hi (integrable_const 1), sqHellinger_def,
    P.hellingerAffinity_eq_integral_sqrt_rnDeriv, integral_const, probReal_univ, one_smul]
  ring

/-- At order `1/2`, the Hellinger integral of finite measures is the Hellinger affinity. -/
theorem hellingerIntegral_one_half (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hellingerIntegral (1 / 2) P Q = ENNReal.ofReal (hellingerAffinity P Q) := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral,
    ENNReal.ofReal_toReal (hellingerIntegral_lt_top (by norm_num) (by norm_num)).ne]

/-- The Hellinger affinity of σ-finite `P` and `Q` does not depend on the dominating measure: for
every σ-finite `μ` with `P ≪ μ` and `Q ≪ μ`, it is `∫ √(dP/dμ · dQ/dμ) dμ`. -/
theorem hellingerAffinity_eq_integral {P Q μ : Measure X} [SigmaFinite P] [SigmaFinite Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    hellingerAffinity P Q = ∫ x, √((P.rnDeriv μ x).toReal * (Q.rnDeriv μ x).toReal) ∂μ := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral, hellingerIntegral_eq_lintegral hP hQ,
    toReal_lintegral_rpow_half_mul (P.measurable_rnDeriv μ).aemeasurable
      (Q.measurable_rnDeriv μ).aemeasurable (P.rnDeriv_lt_top μ) (Q.rnDeriv_lt_top μ)]

/-- The Hellinger affinity of two σ-finite measures with densities `f` and `g` relative to a
σ-finite measure `μ` is `∫ √(f g) dμ`. -/
theorem hellingerAffinity_eq_integral_of_eq_withDensity {P Q μ : Measure X}
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ] {f g : X → ℝ≥0∞}
    (hP : P = μ.withDensity f) (hQ : Q = μ.withDensity g)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    hellingerAffinity P Q = ∫ x, √((f x).toReal * (g x).toReal) ∂μ := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral,
    hellingerIntegral_eq_lintegral_of_eq_withDensity hP hQ hf hg]
  subst P Q
  -- The densities `f` and `g` are the Radon-Nikodym derivatives, which are finite a.e.
  refine toReal_lintegral_rpow_half_mul hf hg ?_ ?_
  · filter_upwards [Measure.rnDeriv_withDensity₀ μ hf, (μ.withDensity f).rnDeriv_lt_top μ]
      with x h1 h2 using h1 ▸ h2
  · filter_upwards [Measure.rnDeriv_withDensity₀ μ hg, (μ.withDensity g).rnDeriv_lt_top μ]
      with x h1 h2 using h1 ▸ h2

/-- **Hellinger distance of normalized squares.** For measurable real functions `a` and `b` with
`A = ∫ a²` and `B = ∫ b²` positive (so `a` and `b` are square integrable), the squared Hellinger
distance between the probability measures with densities `a² / A` and `b² / B` is at most
`∫ (a - b)² / √(A B)`. -/
theorem sqHellinger_withDensity_sq_div_le {μ : Measure X} [SigmaFinite μ] {a b : X → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (hA : 0 < ∫ x, a x ^ 2 ∂μ)
    (hB : 0 < ∫ x, b x ^ 2 ∂μ) :
    sqHellinger (μ.withDensity fun x ↦ ENNReal.ofReal (a x ^ 2 / ∫ x, a x ^ 2 ∂μ))
        (μ.withDensity fun x ↦ ENNReal.ofReal (b x ^ 2 / ∫ x, b x ^ 2 ∂μ)) ≤
      (∫ x, (a x - b x) ^ 2 ∂μ) / √((∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ) := by
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, b x ^ 2 ∂μ
  have ha2 : Integrable (fun x ↦ a x ^ 2) μ := Integrable.of_integral_ne_zero hA.ne'
  have hb2 : Integrable (fun x ↦ b x ^ 2) μ := Integrable.of_integral_ne_zero hB.ne'
  have hab : Integrable (fun x ↦ a x * b x) μ :=
    ((memLp_two_iff_integrable_sq ha).2 ha2).integrable_mul ((memLp_two_iff_integrable_sq hb).2 hb2)
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (a x ^ 2 / A)) :=
    isFiniteMeasure_withDensity_ofReal (ha2.div_const A).2
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (b x ^ 2 / B)) :=
    isFiniteMeasure_withDensity_ofReal (hb2.div_const B).2
  have hs : 0 < √(A * B) := Real.sqrt_pos.2 (mul_pos hA hB)
  -- The affinity is `∫ |a b| / √(A B)`, at least `∫ a b / √(A B)`.
  have haff : (∫ x, a x * b x ∂μ) / √(A * B) ≤ hellingerAffinity
      (μ.withDensity fun x ↦ ENNReal.ofReal (a x ^ 2 / A))
      (μ.withDensity fun x ↦ ENNReal.ofReal (b x ^ 2 / B)) := by
    rw [hellingerAffinity_eq_integral_of_eq_withDensity rfl rfl
      ((ha.aemeasurable.pow_const 2).div_const A).ennreal_ofReal
      ((hb.aemeasurable.pow_const 2).div_const B).ennreal_ofReal]
    have hpt (x : X) : √((ENNReal.ofReal (a x ^ 2 / A)).toReal *
        (ENNReal.ofReal (b x ^ 2 / B)).toReal) = |a x * b x| / √(A * B) := by
      rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hA.le),
        ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hB.le), div_mul_div_comm, ← mul_pow,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    simp only [hpt]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (integral_mono hab hab.abs fun x ↦ le_abs_self _) hs.le
  have hD : ∫ x, (a x - b x) ^ 2 ∂μ = A + B - 2 * ∫ x, a x * b x ∂μ := by
    have h : (fun x ↦ (a x - b x) ^ 2) = fun x ↦ a x ^ 2 + b x ^ 2 - 2 * (a x * b x) := by
      funext x
      ring
    rw [h, integral_sub (by exact ha2.add hb2) (hab.const_mul 2), integral_add ha2 hb2,
      integral_const_mul]
  have hamgm : 2 * √(A * B) ≤ A + B := by
    rw [Real.sqrt_mul hA.le]
    nlinarith [sq_nonneg (√A - √B), Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  have hI := (div_le_iff₀ hs).1 haff
  rw [sqHellinger_def, hD, le_div_iff₀ hs]
  nlinarith

/-- The Hellinger affinity of σ-finite measures is invariant under a measurable embedding. -/
theorem _root_.MeasurableEmbedding.hellingerAffinity_map {Y : Type*} [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerAffinity (P.map f) (Q.map f) = hellingerAffinity P Q := by
  have := hf.sigmaFinite_map (μ := P)
  have := hf.sigmaFinite_map (μ := Q)
  rw [hellingerAffinity_eq_toReal_hellingerIntegral, hellingerAffinity_eq_toReal_hellingerIntegral,
    hf.hellingerIntegral_map]

/-- The Hellinger affinity of a σ-finite measure with itself is its total mass (the junk value
`0` when that mass is infinite). -/
@[simp]
theorem hellingerAffinity_self (P : Measure X) [SigmaFinite P] :
    hellingerAffinity P P = P.real univ := by
  rw [hellingerAffinity_eq_integral (μ := P) .rfl .rfl]
  simp only [Real.sqrt_mul_self ENNReal.toReal_nonneg]
  exact Measure.integral_toReal_rnDeriv .rfl

/-- The squared Hellinger distance of a probability measure to itself is `0`. -/
@[simp]
theorem sqHellinger_self (P : Measure X) [IsProbabilityMeasure P] : sqHellinger P P = 0 := by
  simp [sqHellinger]

/-- The Hellinger affinity of two finite measures is at most the average of their masses. -/
theorem hellingerAffinity_le_add_div_two (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    hellingerAffinity P Q ≤ (P.real univ + Q.real univ) / 2 := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  calc hellingerAffinity P Q
      ≤ ∫ x, ((P.rnDeriv (P + Q) x).toReal + (Q.rnDeriv (P + Q) x).toReal) / 2 ∂(P + Q) :=
        integral_mono (Measure.integrable_sqrt_toReal_rnDeriv_mul P Q _)
          ((Measure.integrable_toReal_rnDeriv.add Measure.integrable_toReal_rnDeriv).div_const 2)
          fun _ ↦ Real.sqrt_mul_le_half_add (by positivity)
    _ = (P.real univ + Q.real univ) / 2 := by
        rw [integral_div, integral_add Measure.integrable_toReal_rnDeriv
          Measure.integrable_toReal_rnDeriv, Measure.integral_toReal_rnDeriv hP,
          Measure.integral_toReal_rnDeriv hQ]

section Probability

variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The Hellinger affinity of two probability measures is at most `1`. -/
theorem hellingerAffinity_le_one : hellingerAffinity P Q ≤ 1 :=
  (hellingerAffinity_le_add_div_two P Q).trans_eq (by norm_num)

/-- The Hellinger affinity of two probability measures lies in `[0, 1]`. -/
theorem hellingerAffinity_mem_Icc : hellingerAffinity P Q ∈ Icc 0 1 :=
  ⟨hellingerAffinity_nonneg P Q, hellingerAffinity_le_one P Q⟩

/-- The squared Hellinger distance between probability measures is nonnegative. -/
theorem sqHellinger_nonneg : 0 ≤ sqHellinger P Q := by
  rw [sqHellinger]
  linarith [hellingerAffinity_le_one P Q]

/-- The squared Hellinger distance between probability measures lies in `[0, 2]`. -/
theorem sqHellinger_mem_Icc : sqHellinger P Q ∈ Icc 0 2 :=
  ⟨sqHellinger_nonneg P Q, sqHellinger_le_two P Q⟩

variable {P Q}

/-- For probability measures, the squared Hellinger distance is `∫ (√(dP/dμ) - √(dQ/dμ))² dμ`
for every σ-finite measure `μ` dominating `P` and `Q`. -/
theorem sqHellinger_eq_integral {μ : Measure X} [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    sqHellinger P Q = ∫ x, (√(P.rnDeriv μ x).toReal - √(Q.rnDeriv μ x).toReal) ^ 2 ∂μ := by
  simp only [Real.sq_sqrt_sub_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have hp : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hq : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hpq : Integrable (fun x ↦ (P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal) μ := hp.add hq
  rw [integral_sub hpq ((Measure.integrable_sqrt_toReal_rnDeriv_mul P Q μ).const_mul 2),
    integral_add hp hq,
    integral_const_mul, Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ,
    ← hellingerAffinity_eq_integral hP hQ, sqHellinger]
  simp only [probReal_univ]
  ring

/-- For probability laws dominated by a σ-finite measure `μ`, the squared Hellinger distance
is the squared `L²(μ)` norm of the difference of the square-root densities. -/
theorem _root_.MeasureTheory.Measure.AbsolutelyContinuous.sqHellinger_eq_norm_sub_sq
    {μ : Measure X} [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    sqHellinger P Q = ‖(P.memLp_two_sqrt_toReal_rnDeriv μ).toLp -
      (Q.memLp_two_sqrt_toReal_rnDeriv μ).toLp‖ ^ 2 := by
  rw [sqHellinger_eq_integral hP hQ, ← MemLp.toLp_sub,
    L2.norm_sq_eq_integral_sq_of_ae_eq (MemLp.coeFn_toLp _)]
  simp only [Pi.sub_apply]

/-- For probability measures, the Hellinger distance `√(sqHellinger P Q)` is the `L²(μ)` seminorm
of `√(dP/dμ) - √(dQ/dμ)` for every σ-finite measure `μ` dominating `P` and `Q`. -/
theorem ofReal_sqrt_sqHellinger_eq_eLpNorm {μ : Measure X} [SigmaFinite μ] (hP : P ≪ μ)
    (hQ : Q ≪ μ) :
    ENNReal.ofReal √(sqHellinger P Q) =
      eLpNorm (fun x ↦ √(P.rnDeriv μ x).toReal - √(Q.rnDeriv μ x).toReal) 2 μ := by
  refine Eq.trans ?_ ((Measure.memLp_two_sqrt_toReal_rnDeriv P μ).sub
    (Measure.memLp_two_sqrt_toReal_rnDeriv Q μ)).eLpNorm_two_eq_ofReal_sqrt_integral.symm
  rw [sqHellinger_eq_integral hP hQ]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]

/-- The squared Hellinger distance between probability measures vanishes exactly when the
measures are equal. -/
theorem sqHellinger_eq_zero_iff : sqHellinger P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sqHellinger_self P⟩
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  rw [sqHellinger_eq_integral hP hQ, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (Measure.integrable_sq_sqrt_toReal_rnDeriv_sub P Q _)] at h
  refine (Measure.withDensity_rnDeriv_eq P _ hP).symm.trans
    ((withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq Q _ hQ))
  filter_upwards [h, Measure.rnDeriv_ne_top P (P + Q), Measure.rnDeriv_ne_top Q (P + Q)]
    with x hx hPx hQx
  rw [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero,
    Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at hx
  exact (ENNReal.toReal_eq_toReal_iff' hPx hQx).mp hx

end Probability

/-- The Hellinger affinity of two finite measures vanishes exactly when they are mutually
singular. -/
theorem hellingerAffinity_eq_zero_iff {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hellingerAffinity P Q = 0 ↔ P ⟂ₘ Q := by
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), hellingerAffinity,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
      (Measure.integrable_sqrt_toReal_rnDeriv_mul P Q _), Filter.EventuallyEq]
  refine Filter.eventually_congr ?_
  filter_upwards [Measure.rnDeriv_ne_top P (P + Q), Measure.rnDeriv_ne_top Q (P + Q)]
    with x hPx hQx
  rw [Pi.zero_apply, Real.sqrt_eq_zero (by positivity), mul_eq_zero, ENNReal.toReal_eq_zero_iff,
    ENNReal.toReal_eq_zero_iff]
  simp [hPx, hQx]

/-- The Hellinger affinity of two finite measures is positive exactly when they are not mutually
singular. -/
theorem hellingerAffinity_pos_iff {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    0 < hellingerAffinity P Q ↔ ¬ P ⟂ₘ Q := by
  rw [← hellingerAffinity_eq_zero_iff, (hellingerAffinity_nonneg P Q).lt_iff_ne']

/-- The squared Hellinger distance between probability measures takes its maximal value `2`
exactly when the measures are mutually singular. -/
theorem sqHellinger_eq_two_iff {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : sqHellinger P Q = 2 ↔ P ⟂ₘ Q := by
  rw [← hellingerAffinity_eq_zero_iff, sqHellinger]
  constructor <;> intro h <;> linarith

/-- The Hellinger distance `√(sqHellinger P Q)` satisfies the triangle inequality: it is the
`L²(μ)` distance between `√(dP/dμ)` and `√(dQ/dμ)` for `μ = P + Q + R`. -/
theorem sqrt_sqHellinger_triangle (P Q R : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    √(sqHellinger P R) ≤ √(sqHellinger P Q) + √(sqHellinger Q R) := by
  have hP : P ≪ P + Q + R := (Measure.absolutelyContinuous_self_add P Q).add_right R
  have hQ : Q ≪ P + Q + R := (Measure.absolutelyContinuous_add_self P Q).add_right R
  have hR : R ≪ P + Q + R := Measure.absolutelyContinuous_add_self _ R
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ofReal_sqrt_sqHellinger_eq_eLpNorm hP hR, ofReal_sqrt_sqHellinger_eq_eLpNorm hP hQ,
    ofReal_sqrt_sqHellinger_eq_eLpNorm hQ hR]
  -- Minkowski's inequality in `L²(P + Q + R)`.
  refine le_of_eq_of_le (congrArg (eLpNorm · 2 (P + Q + R)) (funext fun x ↦ ?_))
    (eLpNorm_add_le (μ := P + Q + R)
      (f := fun x ↦ √(P.rnDeriv (P + Q + R) x).toReal - √(Q.rnDeriv (P + Q + R) x).toReal)
      (g := fun x ↦ √(Q.rnDeriv (P + Q + R) x).toReal - √(R.rnDeriv (P + Q + R) x).toReal)
      one_le_two)
  simp only [Pi.add_apply, sub_add_sub_cancel]

end TauCeti
