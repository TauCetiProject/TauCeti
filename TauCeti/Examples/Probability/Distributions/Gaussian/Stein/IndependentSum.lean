/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.IndependentSum
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.PoissonBinomial.NormalApproximation
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Checks for the `W₁` bound for sums of independent variables

Let `γ = gaussianReal 0 1`. The bound
`W₁(law of ∑ Xᵢ, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³` of
`TauCeti.Probability.wassersteinEDist_map_sum_le` is evaluated in three cases, and its
third-moment hypothesis is shown to be needed.

* `n ≥ 1` independent Rademacher signs scaled by `1/√n`: each summand has `E Xᵢ² = 1/n`,
  `E|Xᵢ| = 1/√n` and `E|Xᵢ|³ = 1/(n √n)`, so the bound is `3/√n`. One sign gives `3`, and nine
  signs scaled by `1/3` give `1`.
* Independent Bernoulli variables `Bᵢ` with a common success probability `p` and `q = 1 - p`,
  centred and scaled by `√(n p q)`: the bound is `(1 + 2 p q) / √(n p q)`
  (`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le`). For `n = 4` and
  `p = 1/5` it is `33/20 = 1.65`, where the cruder bound
  `3 ∑ E|Xᵢ|³ = 3 (1 - 2 p q) / √(n p q)` of
  `TauCeti.Probability.wassersteinEDist_map_sum_le_three_mul` is `51/20 = 2.55`.
* A single standard normal variable: the distance is `0`, but the bound is
  `2 E|Z| + E|Z|³ = 4 √(2/π) > 3`, since `E|Z| = √(2/π)` and `E|Z|³ = 2 √(2/π)`. The bound does
  not vanish at the normal law.
* The third-moment hypothesis cannot be dropped, because the Bochner integral of a non-integrable
  function is `0`. The law `sparsePareto` is `0` with probability `74/75`, and otherwise a fair
  random sign times a Pareto variable of threshold `5` and shape `3`. It is centred with
  `E X² = 1` and `E|X| = 1/10`, but `E|X|³ = ∞`. So the right side of the bound for this single
  variable would be `2 E X² E|X| = 1/5`, while the distance is at least
  `E|Z| - E|X| = √(2/π) - 1/10 > 0.69` (`not_wassersteinEDist_map_le_of_hasLaw_sparsePareto`).
-/

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SteinIndependentSum

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι]

/-- **Independent Rademacher signs.** For `n ≥ 1` independent signs `εᵢ`, the law of
`∑ εᵢ / √n` is within `3 / √n` of the standard normal law in `W₁`. -/
example [Nonempty ι] {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) :
    wassersteinEDist 1 (P.map fun ω => ∑ i, ε i ω / √(Fintype.card ι)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(Fintype.card ι)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by simpa [hn_def] using Fintype.card_pos
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hs3 : √n ^ 3 = n * √n := by rw [pow_succ, Real.sq_sqrt hn.le]
  have h1 (i : ι) : ∫ ω, ε i ω / √n ∂P = 0 := by
    rw [integral_div, (hε i).integral_rademacherMeasure, zero_div]
  have h2 (i : ι) : ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 / n := by
    simp_rw [div_pow]
    rw [integral_div, (hε i).integral_pow_rademacherMeasure 2, Real.sq_sqrt hn.le]
    simp
  -- each scaled sign has absolute value `1 / √n` almost surely
  have habs (i : ι) : ∀ᵐ ω ∂P, |ε i ω / √n| = 1 / √n :=
    (hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω => by
      rw [abs_div, ← Real.norm_eq_abs, hω, abs_of_pos hs]
  have h3 (i : ι) : ∫ ω, |ε i ω / √n| ∂P = 1 / √n := integral_eq_const (habs i)
  have h4 (i : ι) : ∫ ω, |ε i ω / √n| ^ 3 ∂P = 1 / (n * √n) := by
    rw [integral_eq_const ((habs i).mono fun ω hω => congrArg (· ^ 3) hω), div_pow, one_pow,
      hs3]
  have hX : ∀ i, MemLp (fun ω => ε i ω / √n) 3 P := fun i =>
    .of_bound ((hε i).aemeasurable.div_const _).aestronglyMeasurable (1 / √n)
      ((habs i).mono fun ω hω => ((Real.norm_eq_abs _).trans hω).le)
  have hvar : ∑ i, ∫ ω, (ε i ω / √n) ^ 2 ∂P = 1 := by
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
    field_simp
  refine (wassersteinEDist_map_sum_le (X := fun i ω => ε i ω / √n)
    (hindep.comp (fun _ x => x / √n) fun _ => measurable_id.div_const _) hX h1 hvar).trans_eq ?_
  simp only [h2, h3, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
  congr 1
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- **Four centred Bernoulli variables with `p = 1/5`.** Here `n p q = 16/25`, so the
standardised sum is `(∑ Bᵢ - 4/5) · 5/4`, and its law is within `33/20 = 1.65` of the standard
normal law in `W₁`. -/
example {B : Fin 4 → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, ⟨1 / 5, by norm_num, by norm_num⟩) P) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, B i ω - 4 / 5) * (5 / 4)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (33 / 20) := by
  have h := wassersteinEDist_map_sum_bernoulli_const_le (by norm_num) (by norm_num)
    hindep hB
  have hs : √(((4 : ℕ) : ℝ) * (1 / 5 * (1 - 1 / 5))) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [Fintype.card_fin, hs] at h
  convert h using 2
  · congr 1
    ext ω
    norm_num
    ring
  · norm_num

/-- **The bound at the normal law.** For a single variable `Z` with law `γ`, the right side of
the bound is `4 √(2/π)`, which exceeds `3`, although `Z` has law `γ` and the distance is `0`. -/
example {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    2 * ∑ _i : Fin 1, (∫ ω, Z ω ^ 2 ∂P) * (∫ ω, |Z ω| ∂P) + ∑ _i : Fin 1, ∫ ω, |Z ω| ^ 3 ∂P =
      4 * √(2 / π) ∧ 3 < 4 * √(2 / π) := by
  have h1 : ∫ ω, |Z ω| ∂P = √(2 / π) := by simpa using hZ.integral_abs_sub_gaussianReal
  have h2 : ∫ ω, Z ω ^ 2 ∂P = 1 := by simpa using hZ.integral_sq_gaussianReal
  have h3 : ∫ ω, |Z ω| ^ 3 ∂P = 2 * √(2 / π) := by
    rw [← Function.comp_def (f := fun x : ℝ => |x| ^ 3), hZ.integral_comp (by fun_prop),
      integral_abs_pow_three_gaussianReal]
    simp
  rw [h1, h2, h3]
  refine ⟨by simp only [Finset.univ_unique, Finset.sum_singleton]; ring, ?_⟩
  -- `3 < 4 √(2/π)` amounts to `9/16 < 2/π`, that is `π < 32/9`
  have hπ : 9 / 16 < 2 / π := by
    rw [lt_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  have h34 : 3 / 4 < √(2 / π) := Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

/-! ### The third-moment hypothesis cannot be dropped -/

/-- The law of the third-moment check: the unit mass at `0` with weight `74/75` and, with
weight `1/75`, the symmetric Pareto law of threshold `5` and shape `3`, which is the law of a fair
random sign times a variable with law `paretoMeasure 5 3`. It is centred, with second moment `1`
and first absolute moment `1/10`, and it has no third moment. -/
noncomputable def sparsePareto : Measure ℝ :=
  (74 / 75 : ℝ≥0∞) • Measure.dirac 0 +
    (150⁻¹ : ℝ≥0∞) • (paretoMeasure 5 3 + (paretoMeasure 5 3).map (-·))

/-- Unfolding `sparsePareto`. -/
theorem sparsePareto_def : sparsePareto =
    (74 / 75 : ℝ≥0∞) • Measure.dirac 0 +
      (150⁻¹ : ℝ≥0∞) • (paretoMeasure 5 3 + (paretoMeasure 5 3).map (-·)) :=
  (rfl)

instance : IsProbabilityMeasure sparsePareto := by
  have := isProbabilityMeasure_paretoMeasure (t := 5) (r := 3) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure ((paretoMeasure 5 3).map (-·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨?_⟩
  simp only [sparsePareto_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- A continuous function integrable against the Pareto law and its reflection is integrable
against `sparsePareto`. -/
private theorem integrable_sparsePareto {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Integrable f (paretoMeasure 5 3))
    (hf' : Integrable (fun x => f (-x)) (paretoMeasure 5 3)) :
    Integrable f sparsePareto := by
  have hneg : Integrable f ((paretoMeasure 5 3).map (-·)) :=
    (integrable_map_measure hc.aestronglyMeasurable (by fun_prop)).2 hf'
  rw [sparsePareto_def]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((hf.add_measure hneg).smul_measure (by simp))

/-- Integrals against `sparsePareto` of a continuous function `f` that is integrable against
the Pareto law and its reflection. -/
private theorem integral_sparsePareto {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Integrable f (paretoMeasure 5 3))
    (hf' : Integrable (fun x => f (-x)) (paretoMeasure 5 3)) :
    ∫ x, f x ∂sparsePareto =
      74 / 75 * f 0 + (∫ x, f x ∂paretoMeasure 5 3 + ∫ x, f (-x) ∂paretoMeasure 5 3) / 150 := by
  have hneg : Integrable f ((paretoMeasure 5 3).map (-·)) :=
    (integrable_map_measure hc.aestronglyMeasurable (by fun_prop)).2 hf'
  rw [sparsePareto_def, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((hf.add_measure hneg).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_add_measure hf hneg, integral_dirac,
    integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The Pareto law of threshold `5` lives on `[5, ∞)`, where `|x| = x`. -/
private theorem integral_abs_paretoMeasure_five_three :
    ∫ x, |x| ∂paretoMeasure 5 3 = 15 / 2 := by
  rw [integral_congr_ae ((ae_paretoMeasure_mem_Ici 5 3).mono fun x hx =>
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)),
    integral_id_paretoMeasure (by norm_num) (by norm_num)]
  norm_num

/-- The law `sparsePareto` is centred. -/
theorem integral_id_sparsePareto : ∫ x, x ∂sparsePareto = 0 := by
  have hint : Integrable (fun x : ℝ => x) (paretoMeasure 5 3) :=
    (integrable_id_paretoMeasure_iff (by norm_num) (by norm_num)).2 (by norm_num)
  rw [integral_sparsePareto (f := fun x => x) continuous_id hint hint.neg, integral_neg]
  simp

/-- The Pareto law of threshold `5` and shape `3` has a finite second moment. -/
private theorem integrable_sq_paretoMeasure_five_three :
    Integrable (fun x : ℝ => x ^ 2) (paretoMeasure 5 3) :=
  (integrable_sq_paretoMeasure_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- The second moment of `sparsePareto` is `1`. -/
theorem integral_sq_sparsePareto : ∫ x, x ^ 2 ∂sparsePareto = 1 := by
  rw [integral_sparsePareto (by fun_prop) integrable_sq_paretoMeasure_five_three
    (by simpa using integrable_sq_paretoMeasure_five_three)]
  simp only [neg_sq]
  rw [integral_pow_paretoMeasure (n := 2) (by norm_num) (by norm_num)]
  norm_num

/-- The first absolute moment of `sparsePareto` is `1/10`. -/
theorem integral_abs_sparsePareto : ∫ x, |x| ∂sparsePareto = 1 / 10 := by
  have hint : Integrable (fun x : ℝ => |x|) (paretoMeasure 5 3) :=
    ((integrable_id_paretoMeasure_iff (by norm_num) (by norm_num)).2 (by norm_num)).abs
  rw [integral_sparsePareto continuous_abs hint (by simpa using hint)]
  simp only [abs_neg, integral_abs_paretoMeasure_five_three]
  norm_num

/-- The law `sparsePareto` has a finite second moment. -/
theorem memLp_two_id_sparsePareto : MemLp id 2 sparsePareto :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 <|
    integrable_sparsePareto (by fun_prop) integrable_sq_paretoMeasure_five_three
      (by simpa using integrable_sq_paretoMeasure_five_three)

/-- The third absolute moment of `sparsePareto` is infinite. -/
theorem not_integrable_abs_pow_three_sparsePareto :
    ¬ Integrable (fun x : ℝ => |x| ^ 3) sparsePareto := by
  intro h
  have h3 := (integrable_add_measure.1 h).2
  rw [integrable_smul_measure (by simp) (by simp)] at h3
  have : Integrable (fun x : ℝ => x ^ 3) (paretoMeasure 5 3) := by
    refine (integrable_add_measure.1 h3).1.congr
      ((ae_paretoMeasure_mem_Ici 5 3).mono fun x hx => ?_)
    simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  rw [integrable_pow_paretoMeasure_iff (by norm_num) (by norm_num)] at this
  norm_num at this

/-- The law `sparsePareto` has no finite third moment. -/
theorem not_memLp_three_id_sparsePareto : ¬ MemLp id 3 sparsePareto := fun h =>
  not_integrable_abs_pow_three_sparsePareto (by
    simpa using h.integrable_norm_pow (p := 3) (by norm_num))

/-- The law `sparsePareto` is at `W₁` distance at least `E|Z| - 1/10 = √(2/π) - 1/10` from the
standard normal law, by weak duality with the `1`-Lipschitz function `|x|`. -/
theorem ofReal_sub_le_wassersteinEDist_sparsePareto :
    ENNReal.ofReal (√(2 / π) - 1 / 10) ≤ wassersteinEDist 1 sparsePareto (gaussianReal 0 1) := by
  have hlip : LipschitzWith 1 (fun x : ℝ => -|x|) := by
    simp_rw [← Real.norm_eq_abs]
    exact lipschitzWith_one_norm.neg
  have hint : Integrable (fun x : ℝ => |x|) sparsePareto :=
    (memLp_two_id_sparsePareto.integrable one_le_two).abs
  have hd := ofReal_integral_sub_integral_le_wassersteinEDist_one hlip hint.neg
    (integrable_abs_gaussianReal 0 1).neg
  rw [integral_neg, integral_neg, integral_abs_sparsePareto,
    show ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) by simpa using integral_abs_gaussianReal 1] at hd
  convert hd using 2
  ring

omit [IsProbabilityMeasure P] in
/-- **The third-moment hypothesis cannot be dropped.** Let `X` have law `sparsePareto`. It is
centred with `E X² = 1`, so `X` alone satisfies every hypothesis of
`TauCeti.Probability.wassersteinEDist_map_sum_le` except the finite third moment. As `|X|³` is not
integrable, its Bochner integral is `0`, and the right side of the bound is
`2 E X² E|X| = 1/5`; but the law of `X` is at `W₁` distance at least `√(2/π) - 1/10 > 0.69` from
the standard normal law. -/
theorem not_wassersteinEDist_map_le_of_hasLaw_sparsePareto {X : Ω → ℝ}
    (hX : HasLaw X sparsePareto P) :
    ¬ wassersteinEDist 1 (P.map fun ω => ∑ _i : Fin 1, X ω) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * ∑ _i : Fin 1, (∫ ω, X ω ^ 2 ∂P) * (∫ ω, |X ω| ∂P) +
        ∑ _i : Fin 1, ∫ ω, |X ω| ^ 3 ∂P) := by
  have h2 : ∫ ω, X ω ^ 2 ∂P = 1 := by
    rw [← Function.comp_def (f := fun x : ℝ => x ^ 2), hX.integral_comp (by fun_prop),
      integral_sq_sparsePareto]
  have h1 : ∫ ω, |X ω| ∂P = 1 / 10 := by
    rw [← Function.comp_def (f := fun x : ℝ => |x|), hX.integral_comp (by fun_prop),
      integral_abs_sparsePareto]
  have h3 : ∫ ω, |X ω| ^ 3 ∂P = 0 := by
    rw [← Function.comp_def (f := fun x : ℝ => |x| ^ 3), hX.integral_comp (by fun_prop),
      integral_undef not_integrable_abs_pow_three_sparsePareto]
  simp only [Finset.univ_unique, Finset.sum_singleton, h1, h2, h3, hX.map_eq, not_le]
  refine lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨?_, ?_⟩)
    ofReal_sub_le_wassersteinEDist_sparsePareto <;>
  linarith [sqrt_two_div_pi_gt_d6]

/-- A variable `X` with law `sparsePareto`, as a family indexed by `Fin 1`, satisfies every
hypothesis of `TauCeti.Probability.wassersteinEDist_map_sum_le` other than the finite third
moment. -/
example {X : Ω → ℝ} (hX : HasLaw X sparsePareto P) :
    iIndepFun (fun _ : Fin 1 => X) P ∧ (∀ _i : Fin 1, ∫ ω, X ω ∂P = 0) ∧
      ∑ _i : Fin 1, ∫ ω, X ω ^ 2 ∂P = 1 ∧ MemLp X 2 P ∧ ¬ MemLp X 3 P := by
  refine ⟨iIndepFun.of_subsingleton, fun _ => ?_, ?_, hX.memLp memLp_two_id_sparsePareto, ?_⟩
  · rw [hX.integral_eq, integral_id_sparsePareto]
  · rw [Finset.univ_unique, Finset.sum_singleton, ← Function.comp_def (f := fun x : ℝ => x ^ 2),
      hX.integral_comp (by fun_prop), integral_sq_sparsePareto]
  · intro h
    refine not_memLp_three_id_sparsePareto ?_
    rw [← hX.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 h

/-- Such a variable exists: the identity on `(ℝ, sparsePareto)`, for which the conclusion of
`TauCeti.Probability.wassersteinEDist_map_sum_le` fails. -/
example :
    ¬ wassersteinEDist 1 (sparsePareto.map fun x => ∑ _i : Fin 1, x) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * ∑ _i : Fin 1, (∫ x, x ^ 2 ∂sparsePareto) * (∫ x, |x| ∂sparsePareto) +
        ∑ _i : Fin 1, ∫ x, |x| ^ 3 ∂sparsePareto) :=
  not_wassersteinEDist_map_le_of_hasLaw_sparsePareto HasLaw.id

end TauCeti.Examples.SteinIndependentSum
