/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.GaussianSmoothing
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener

/-!
# Concentration probabilities of random walks

For a probability measure `ν` on `ℂ` and complex weights `v = (vᵢ)`, the random walk
`W_x(v) = ∑ᵢ vᵢ xᵢ` has independent steps `xᵢ` of law `ν`; its law is
`TauCeti.Probability.weightedSumLaw ν v`. Tao and Vu measure how concentrated the walk is through
the *small ball probability* `p_{r,x}(v) = sup_z P(W_x(v) ∈ B(z, r))`
(`TauCeti.Probability.smallBallProb`) and through the *concentration probability*
`P_μ(v) = E exp(-π |W_{x(μ)}(v)|²)` (`TauCeti.Probability.concentrationProb`) of the walk whose
steps are the lazy symmetrization `x(μ) = (x₁ - x₂) I_{μ/2}`: the difference of two independent
copies of `x`, kept with probability `μ / 2` and replaced by `0` otherwise
(`TauCeti.Probability.lazySymmetrization`).

The concentration probability has a Fourier representation as a Gaussian average of a product
over the steps, each factor `1 - μ/2 + μ/2 ‖charFun ν (2 π conj vᵢ ξ)‖²` lying in `[0, 1]`
(`TauCeti.Probability.concentrationProb_eq_integral`). It controls the small ball probability:
`p_{r,x}(v) ≤ exp(π r²) P_1(v)` (`TauCeti.Probability.smallBallProb_le_ofReal_exp_mul`), and it
can only decrease when steps are added (`TauCeti.Probability.concentrationProb_le_comp`). These
are the analytic inputs of the inverse Littlewood–Offord theorem of Tao and Vu, which describes
the weight vectors with a large small ball probability and gives the polynomial lower bound for
the least singular value of `M + N`, with `M` deterministic of polynomial norm and `N` a matrix
of i.i.d. entries of finite nonzero variance.

## Main definitions

* `TauCeti.Probability.weightedSumLaw ν v`: the law of `∑ᵢ vᵢ xᵢ` for independent `xᵢ` of law
  `ν`.
* `TauCeti.Probability.lazySymmetrization ν μ`: the law of `(x₁ - x₂) I_{μ/2}`.
* `TauCeti.Probability.smallBallProb ν v r`: the small ball probability `p_{r,x}(v)`.
* `TauCeti.Probability.concentrationProb ν μ v`: the concentration probability `P_μ(v)`.

## Main results

* `TauCeti.Probability.concentrationProb_eq_integral`: the Fourier representation of `P_μ(v)`.
* `TauCeti.Probability.smallBallProb_le_ofReal_exp_mul`: `p_{r,x}(v) ≤ exp(π r²) P_1(v)`.
* `TauCeti.Probability.concentrationProb_le_comp`: `P_μ` does not increase when the weight vector
  is extended.
* `TauCeti.Probability.smallBallProb_le_iff`, `TauCeti.Probability.concentrationProb_nonneg` and
  `TauCeti.Probability.concentrationProb_le_one`: the supremum defining `p_{r,x}(v)` and the range
  `0 ≤ P_μ(v) ≤ 1`.

## Implementation notes

Tao and Vu write the characteristic function as `E e(Re(ξ x))`, with `e(t) = exp(2 π i t)`.
Mathlib's `charFun ν t = E exp(i ⟪x, t⟫)` uses the real inner product `⟪x, t⟫ = Re(conj x * t)`
of `ℂ`, so their `E e(Re(ξ vᵢ x))` is `charFun ν (2 π conj (vᵢ ξ))`. The Fourier representation
here is their formula (8) after the measure-preserving substitution `ξ ↦ conj ξ`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Definition 3.1, §4 (formulas (5)–(8), Lemmas 4.2 and 4.3, Lemma 4.5(ii)),
  https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric ProbabilityTheory Real
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The law of the random walk `∑ᵢ vᵢ xᵢ` whose steps `xᵢ` are independent with law `ν`. -/
noncomputable def weightedSumLaw (ν : Measure ℂ) (v : ι → ℂ) : Measure ℂ :=
  (Measure.pi fun _ : ι ↦ ν).map fun y ↦ ∑ i, v i * y i

/-- The walk law is the image of the product law of the steps under `y ↦ ∑ᵢ vᵢ yᵢ`. -/
theorem weightedSumLaw_def (ν : Measure ℂ) (v : ι → ℂ) :
    weightedSumLaw ν v = (Measure.pi fun _ : ι ↦ ν).map fun y ↦ ∑ i, v i * y i :=
  (rfl)

instance (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) :
    IsProbabilityMeasure (weightedSumLaw ν v) := by
  rw [weightedSumLaw]
  infer_instance

/-- The characteristic function of the random walk with weights `v` is the product of the
characteristic functions of the steps, evaluated at `conj vᵢ * t`. -/
@[simp]
theorem charFun_weightedSumLaw (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ) (t : ℂ) :
    charFun (weightedSumLaw ν v) t = ∏ i, charFun ν (conj (v i) * t) := by
  have hmap : weightedSumLaw ν v =
      (Measure.pi fun i ↦ ν.map (v i * ·)).map fun y ↦ ∑ i, y i := by
    rw [← Measure.pi_map_pi fun i ↦ (measurable_const_mul (v i)).aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop), weightedSumLaw, Function.comp_def]
  rw [hmap, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1 with x
  simp only [Complex.inner, map_mul]
  ring_nf

/-- `charFun_weightedSumLaw` at the point `(2 π) • ξ` used by the Fourier representation. -/
private theorem charFun_weightedSumLaw_two_pi_smul (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (v : ι → ℂ) (ξ : ℂ) :
    charFun (weightedSumLaw ν v) ((2 * π) • ξ) = ∏ i, charFun ν (2 * π * conj (v i) * ξ) := by
  rw [charFun_weightedSumLaw]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- The law of Tao and Vu's lazy symmetrization `x(μ) = (x₁ - x₂) I_{μ/2}`, for independent
`x₁, x₂` of law `ν` and an independent indicator `I_{μ/2}` of an event of probability `μ / 2`:
the point mass at `0` with weight `1 - μ / 2`, plus the law of `x₁ - x₂` with weight `μ / 2`. -/
noncomputable def lazySymmetrization (ν : Measure ℂ) (μ : ℝ≥0) : Measure ℂ :=
  (1 - μ / 2) • Measure.dirac 0 + (μ / 2) • (ν.prod ν).map fun p ↦ p.1 - p.2

/-- The lazy symmetrization is the mixture of `δ₀` and the law of `x₁ - x₂` with weights
`1 - μ / 2` and `μ / 2`. -/
theorem lazySymmetrization_def (ν : Measure ℂ) (μ : ℝ≥0) :
    lazySymmetrization ν μ =
      (1 - μ / 2) • Measure.dirac 0 + (μ / 2) • (ν.prod ν).map fun p ↦ p.1 - p.2 :=
  (rfl)

theorem isProbabilityMeasure_lazySymmetrization (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {μ : ℝ≥0} (hμ : μ ≤ 2) : IsProbabilityMeasure (lazySymmetrization ν μ) := by
  constructor
  rw [lazySymmetrization]
  simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
  rw [← ENNReal.coe_add, tsub_add_cancel_of_le ((div_le_one two_pos).2 hμ), ENNReal.coe_one]

/-- The characteristic function of the lazy symmetrization is real:
`1 - μ/2 + μ/2 ‖charFun ν t‖²`. -/
theorem charFun_lazySymmetrization (ν : Measure ℂ) [IsFiniteMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (t : ℂ) :
    charFun (lazySymmetrization ν μ) t = ((1 - μ / 2 + μ / 2 * ‖charFun ν t‖ ^ 2 : ℝ) : ℂ) := by
  have hint (m : Measure ℂ) [IsFiniteMeasure m] :
      Integrable (fun x : ℂ ↦ cexp (⟪x, t⟫ * I)) m :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ (norm_exp_ofReal_mul_I _).le)
  rw [lazySymmetrization, charFun_apply, integral_add_measure (hint _) (hint _),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, ← charFun_apply,
    charFun_map_sub_prod, mul_conj, normSq_eq_norm_sq, NNReal.smul_def, NNReal.smul_def,
    NNReal.coe_sub ((div_le_one two_pos).2 hμ)]
  simp

/-- The small ball probability `p_{r,x}(v) = sup_z P(W_x(v) ∈ B(z, r))` of the random walk with
weights `v` and steps of law `ν`, at radius `r`. -/
noncomputable def smallBallProb (ν : Measure ℂ) (v : ι → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ z, weightedSumLaw ν v (closedBall z r)

/-- The small ball probability is the supremum over centres `z` of the walk law of the closed
ball of radius `r` about `z`. -/
theorem smallBallProb_def (ν : Measure ℂ) (v : ι → ℂ) (r : ℝ) :
    smallBallProb ν v r = ⨆ z, weightedSumLaw ν v (closedBall z r) :=
  (rfl)

/-- Every closed ball of radius `r` has walk-law mass at most the small ball probability. -/
theorem measure_closedBall_le_smallBallProb (ν : Measure ℂ) (v : ι → ℂ) (z : ℂ) (r : ℝ) :
    weightedSumLaw ν v (closedBall z r) ≤ smallBallProb ν v r :=
  le_iSup (fun z ↦ weightedSumLaw ν v (closedBall z r)) z

/-- The small ball probability is at most `c` if and only if every closed ball of radius `r` has
walk-law mass at most `c`. -/
theorem smallBallProb_le_iff {ν : Measure ℂ} {v : ι → ℂ} {r : ℝ} {c : ℝ≥0∞} :
    smallBallProb ν v r ≤ c ↔ ∀ z, weightedSumLaw ν v (closedBall z r) ≤ c :=
  iSup_le_iff

/-- The small ball probability is monotone in the radius. -/
theorem smallBallProb_mono (ν : Measure ℂ) (v : ι → ℂ) : Monotone (smallBallProb ν v) :=
  fun _ _ hrs ↦ iSup_mono fun _ ↦ measure_mono (closedBall_subset_closedBall hrs)

/-- The concentration probability `P_μ(v) = E exp(-π |W_{x(μ)}(v)|²)` of Tao and Vu: the
Gaussian smoothing at `0` of the random walk with weights `v` whose steps are the lazy
symmetrization `x(μ)` of a variable of law `ν`. -/
noncomputable def concentrationProb (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) : ℝ :=
  ∫ w, rexp (-π * ‖w‖ ^ 2) ∂weightedSumLaw (lazySymmetrization ν μ) v

/-- The concentration probability is the integral of `exp (-π ‖w‖²)` against the law of the
walk whose steps are the lazy symmetrization. -/
theorem concentrationProb_def (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) :
    concentrationProb ν μ v =
      ∫ w, rexp (-π * ‖w‖ ^ 2) ∂weightedSumLaw (lazySymmetrization ν μ) v :=
  (rfl)

/-- The concentration probability is nonnegative. -/
theorem concentrationProb_nonneg (ν : Measure ℂ) (μ : ℝ≥0) (v : ι → ℂ) :
    0 ≤ concentrationProb ν μ v :=
  integral_nonneg fun _ ↦ (exp_pos _).le

/-- The concentration probability is at most `1` when `μ ≤ 2` and `ν` is a probability
measure. -/
theorem concentrationProb_le_one (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) : concentrationProb ν μ v ≤ 1 := by
  have := isProbabilityMeasure_lazySymmetrization ν hμ
  rw [concentrationProb]
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun w ↦ ?_)).trans_eq ?_)
  · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    nlinarith [pi_pos, sq_nonneg ‖w‖]
  · simp

/-- Each factor `1 - μ/2 + μ/2 ‖charFun ν t‖²` of the Fourier representation lies in `[0, 1]`
when `μ ≤ 2`. -/
private theorem factor_mem_Icc (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2)
    (t : ℂ) : 1 - μ / 2 + μ / 2 * ‖charFun ν t‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ‖charFun ν t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  have hμ' : (μ : ℝ) ≤ 2 := by exact_mod_cast hμ
  have hμ0 : (0 : ℝ) ≤ μ := μ.property
  constructor <;> nlinarith [sq_nonneg ‖charFun ν t‖]

omit [Fintype ι] in
/-- Every partial product of the factors of the Fourier representation lies in `[0, 1]`. -/
private theorem prod_factor_mem_Icc (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) (s : Finset ι) (ξ : ℂ) :
    ∏ i ∈ s, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2) ∈
      Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ (factor_mem_Icc ν hμ _).1,
    Finset.prod_le_one₀ (fun _ _ ↦ (factor_mem_Icc ν hμ _).1) fun _ _ ↦ (factor_mem_Icc ν hμ _).2⟩

/-- The integrand of the Fourier representation is integrable. -/
private theorem integrable_prod_factor_mul (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) : Integrable fun ξ : ℂ ↦
      (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
        rexp (-π * ‖ξ‖ ^ 2) := by
  refine (integrable_exp_neg_mul_sq_norm pi_pos).bdd_mul (c := 1)
    (Finset.measurable_prod _ fun _ _ ↦ measurable_const.add (measurable_const.mul
      ((measurable_charFun.comp (measurable_const_mul _)).norm.pow_const 2))).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have h := prod_factor_mem_Icc ν hμ v Finset.univ ξ
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- **Fourier representation of the concentration probability.** For `μ ≤ 2`,
`P_μ(v) = ∫ ∏ᵢ (1 - μ/2 + μ/2 ‖charFun ν (2 π conj vᵢ ξ)‖²) exp (-π |ξ|²) dξ`. -/
theorem concentrationProb_eq_integral (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : ι → ℂ) :
    concentrationProb ν μ v = ∫ ξ : ℂ,
      (∏ i, (1 - μ / 2 + μ / 2 * ‖charFun ν (2 * π * conj (v i) * ξ)‖ ^ 2)) *
        rexp (-π * ‖ξ‖ ^ 2) := by
  have := isProbabilityMeasure_lazySymmetrization ν hμ
  have h :=
    ofReal_integral_exp_neg_pi_mul_sq_norm_sub (weightedSumLaw (lazySymmetrization ν μ) v) 0
  simp only [sub_zero, inner_zero_left, mul_zero, neg_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] at h
  rw [← ofReal_inj, concentrationProb, h, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp_rw [charFun_weightedSumLaw_two_pi_smul, charFun_lazySymmetrization ν hμ]
  push_cast
  ring

/-- **Concentration probability bounds small ball probability.** The small ball probability of
the random walk with weights `v` and steps of law `ν` at radius `r` is at most
`exp (π r²) P_1(v)`. -/
theorem smallBallProb_le_ofReal_exp_mul (ν : Measure ℂ) [IsProbabilityMeasure ν] (v : ι → ℂ)
    (r : ℝ) :
    smallBallProb ν v r ≤ ENNReal.ofReal (rexp (π * r ^ 2) * concentrationProb ν 1 v) := by
  refine smallBallProb_le_iff.2 fun z ↦ ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal
    ((measureReal_closedBall_le_exp_mul_integral_norm_charFun _ z r).trans
      (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
  rw [concentrationProb_eq_integral ν one_le_two v]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ by positivity)
    (integrable_prod_factor_mul ν one_le_two v) (ae_of_all _ fun ξ ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [charFun_weightedSumLaw_two_pi_smul, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [NNReal.coe_one]
  nlinarith [sq_nonneg (‖charFun ν (2 * π * conj (v i) * ξ)‖ - 1)]

/-- **Adding steps decreases the concentration probability.** For `μ ≤ 2`, the concentration
probability of a weight vector is at most that of any subfamily `v ∘ e` of its weights. In
particular `P_μ(v w) ≤ P_μ(v)` for the concatenation `v w` of two weight vectors. -/
theorem concentrationProb_le_comp (ν : Measure ℂ) [IsProbabilityMeasure ν] {μ : ℝ≥0}
    (hμ : μ ≤ 2) (v : κ → ℂ) (e : ι ↪ κ) :
    concentrationProb ν μ v ≤ concentrationProb ν μ (v ∘ e) := by
  classical
  rw [concentrationProb_eq_integral ν hμ, concentrationProb_eq_integral ν hμ]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ξ ↦ mul_nonneg (prod_factor_mem_Icc ν hμ v _ ξ).1 (exp_pos _).le)
    (integrable_prod_factor_mul ν hμ (v ∘ e)) (ae_of_all _ fun ξ ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  exact mul_le_of_le_one_right (prod_factor_mem_Icc ν hμ (v ∘ e) _ ξ).1
    (prod_factor_mem_Icc ν hμ v _ ξ).2

end TauCeti.Probability
