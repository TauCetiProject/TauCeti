/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.MarkovRandomField.AutoModel.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The auto-Poisson model

Besag's *auto-Poisson model* on counts `x : S → ℕ` at finitely many sites `S` has the
unnormalized weight
`exp (∑_i (α_i x_i - log x_i!) + ½ ∑_{i ≠ j} β_{ij} x_i x_j)`,
the auto-model of `TauCeti.autoModel` with `B_i(x) = x` and `C_i(x) = -log x!`. Each unordered
pair `{i, j}` has weight `(β_{ij} + β_{ji}) / 2`, so the pair term is
`∑_{i<j} ((β_{ij} + β_{ji}) / 2) x_i x_j`; for symmetric `β` it is `∑_{i<j} β_{ij} x_i x_j`.

For symmetric `β` its full conditional at a site `i`, with respect to the counting measure, is
the Poisson law whose mean is `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`. The weight is summable, so that
it defines a joint law, if and only if `β_{ij} + β_{ji} ≤ 0` for all `i ≠ j`; for symmetric `β`,
if and only if every interaction `β_{ij}`, `i ≠ j`, is nonpositive. If `β_{ij} + β_{ji} ≤ 0` for
all `i ≠ j`, the pair term is nonpositive, so the weight is at most the product of the Poisson
weights `e^{α_i x_i} / x_i!`, whose sum is `∏_i exp (e^{α_i})`. If `β_{ij} + β_{ji} > 0` for some
`i ≠ j`, the weights of the configurations with `x_i = x_j = k` and the other counts `0` are
`exp ((α_i + α_j) k + ((β_{ij} + β_{ji}) / 2) k²) / k!²`, which tends to infinity since
`k! ≤ k^k` and `log k = o(k)`.

## Main definitions

* `TauCeti.autoPoissonWeight α β x`: the unnormalized auto-Poisson weight.

## Main results

* `TauCeti.tsum_autoPoissonWeight_ne_top`: if `β_{ij} + β_{ji} ≤ 0` for all `i ≠ j`, the weight
  has finite total mass.
* `TauCeti.tsum_autoPoissonWeight_eq_top`: if `β_{ij} + β_{ji} > 0` for some `i ≠ j`, the total
  mass is infinite.
* `TauCeti.tsum_autoPoissonWeight_ne_top_iff_add_nonpos`: for every `β`, the total mass is finite
  if and only if `β_{ij} + β_{ji} ≤ 0` for all `i ≠ j`.
* `TauCeti.tsum_autoPoissonWeight_ne_top_iff`: **auto-Poisson normalizability**: for symmetric
  `β`, the total mass is finite if and only if `β_{ij} ≤ 0` for all `i ≠ j`.
* `TauCeti.fullConditional_autoPoisson`: **Poisson full conditionals**: for symmetric `β`, the
  full conditional at `i` is the Poisson mass function with mean
  `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`.
* `TauCeti.withDensity_fullConditional_autoPoisson`: the corresponding statement for measures:
  the counting measure with the full conditional as density is `poissonMeasure`.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236: §4.2.4, p. 202.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010: pp. 69–70. Their
  energy is printed with `+ log x_i!`; the Poisson conditionals need `- log x_i!`, as in Besag.
-/

public section

open MeasureTheory Finset Filter ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The unnormalized **auto-Poisson weight**
`exp (∑_i (α_i x_i - log x_i!) + ½ ∑_{i ≠ j} β_{ij} x_i x_j)` on `ℕ^S`: the auto-model with
`B_i(x) = x` and `C_i(x) = -log x!`. Each unordered pair `{i, j}` has weight
`(β_{ij} + β_{ji}) / 2`; for symmetric `β` the pair term is `∑_{i<j} β_{ij} x_i x_j`. -/
noncomputable def autoPoissonWeight (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) : ℝ :=
  Real.exp (autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n !) x)

/-- The auto-Poisson weight, unfolded. -/
theorem autoPoissonWeight_def (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) :
    autoPoissonWeight α β x =
      Real.exp (autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n !) x) :=
  (rfl)

/-- The auto-Poisson weight is positive. -/
theorem autoPoissonWeight_pos (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) :
    0 < autoPoissonWeight α β x :=
  Real.exp_pos _

/-- The exponential of one Poisson term of the auto-Poisson exponent: `e^{a n - log n!}` is the
unnormalized Poisson weight `(e^a)^n / n!`. -/
private theorem exp_mul_add_neg_log_factorial (a : ℝ) (n : ℕ) :
    Real.exp (a * n + -Real.log n !) = Real.exp a ^ n / n ! := by
  rw [← sub_eq_add_neg, Real.exp_sub, Real.exp_log (by positivity), mul_comm,
    Real.exp_natCast_mul]

/-- The exponential series in `ℝ≥0∞`: for `r ≥ 0`, `∑_n r^n / n! = e^r`. -/
private theorem tsum_ofReal_pow_div_factorial {r : ℝ} (hr : 0 ≤ r) :
    ∑' n : ℕ, ENNReal.ofReal (r ^ n / n !) = ENNReal.ofReal (Real.exp r) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (Real.summable_pow_div_factorial _),
    Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp r).tsum_eq]

/-- If `β_{ij} + β_{ji} ≤ 0` for all `i ≠ j`, the auto-Poisson weight is at most the product of
the unnormalized Poisson weights `(e^{α_i})^{x_i} / x_i!`. -/
theorem autoPoissonWeight_le_prod (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, i ≠ j → β i j + β j i ≤ 0) (x : S → ℕ) :
    autoPoissonWeight α β x ≤ ∏ i, Real.exp (α i) ^ x i / (x i)! := by
  have hsym : ∑ i, ∑ j ∈ univ.erase i, (β i j + β j i) * (x i : ℝ) * x j ≤ 0 :=
    sum_nonpos fun i _ ↦ sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hβ i j (ne_of_mem_erase hj).symm) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have hanti : ∑ i, ∑ j ∈ univ.erase i, (β j i - β i j) * (x i : ℝ) * x j = 0 :=
    sum_sum_erase_eq_zero (f := fun i j ↦ (β j i - β i j) * (x i : ℝ) * x j) _
      fun _ _ _ _ _ ↦ by ring
  have hpair : ∑ i, ∑ j ∈ univ.erase i, β i j * (x i : ℝ) * x j ≤ 0 := by
    have h : ∑ i, ∑ j ∈ univ.erase i, (β i j + β j i) * (x i : ℝ) * x j =
        2 * ∑ i, ∑ j ∈ univ.erase i, β i j * (x i : ℝ) * x j +
          ∑ i, ∑ j ∈ univ.erase i, (β j i - β i j) * (x i : ℝ) * x j := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [autoPoissonWeight_def, autoModel_def]
  calc Real.exp (∑ i, (α i * x i + -Real.log (x i)!) +
          2⁻¹ * ∑ i, ∑ j ∈ univ.erase i, β i j * (x i : ℝ) * x j)
      ≤ Real.exp (∑ i, (α i * x i + -Real.log (x i)!)) :=
        Real.exp_le_exp.2 (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
          (by norm_num) hpair))
    _ = ∏ i, Real.exp (α i) ^ x i / (x i)! := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun i _ ↦ exp_mul_add_neg_log_factorial _ _

/-- **Normalizability with nonpositive interactions** (Besag, §4.2.4). If `β_{ij} + β_{ji} ≤ 0`
for all `i ≠ j`, the auto-Poisson weight has finite total mass. -/
theorem tsum_autoPoissonWeight_ne_top (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, i ≠ j → β i j + β j i ≤ 0) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≠ ∞ := by
  have hle : ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≤
      ∏ i, ∑' n : ℕ, ENNReal.ofReal (Real.exp (α i) ^ n / n !) := by
    rw [ENNReal.prod_tsum]
    refine tsum_le_tsum fun x ↦ ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
    exact ENNReal.ofReal_le_ofReal (autoPoissonWeight_le_prod α hβ x)
  refine ne_top_of_le_ne_top (ENNReal.prod_ne_top fun i _ ↦ ?_) hle
  rw [tsum_ofReal_pow_div_factorial (Real.exp_pos _).le]
  exact ENNReal.ofReal_ne_top

/-- The exponent `(α_i + α_j) k + ((β_{ij} + β_{ji}) / 2) k² - 2 log k!` of the auto-Poisson
weight at the configuration with counts `k` at the distinct sites `i`, `j` and `0` elsewhere. -/
private theorem autoModel_update_update_zero (α : S → ℝ) (β : S → S → ℝ) {i j : S}
    (hij : i ≠ j) (k : ℕ) :
    autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n !)
        (Function.update (Function.update (0 : S → ℕ) i k) j k) =
      (α i + α j) * k + 2⁻¹ * (β i j + β j i) * k ^ 2 - 2 * Real.log k ! := by
  have h0 : autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n !)
      (0 : S → ℕ) = 0 := by
    simp [autoModel_def]
  have h1 := autoModel_update_sub (E := fun _ ↦ ℕ) α β (fun _ n ↦ n)
    (fun _ n ↦ -Real.log n !) i (0 : S → ℕ) k 0
  have h2 := autoModel_update_sub (E := fun _ ↦ ℕ) α β (fun _ n ↦ n)
    (fun _ n ↦ -Real.log n !) j (Function.update (0 : S → ℕ) i k) k 0
  have hsum : ∑ m ∈ univ.erase j, (β j m + β m j) *
      ((Function.update (0 : S → ℕ) i k m : ℕ) : ℝ) = (β j i + β i j) * k := by
    rw [sum_eq_single_of_mem i (mem_erase.2 ⟨hij, mem_univ i⟩) fun m _ hm ↦ by
      rw [Function.update_of_ne hm]; simp, Function.update_self]
  have hji : Function.update (Function.update (0 : S → ℕ) i k) j 0 =
      Function.update (0 : S → ℕ) i k := by
    rw [Function.update_eq_self_iff, Function.update_of_ne hij.symm, Pi.zero_apply]
  rw [hji, hsum] at h2
  have hi0 : Function.update (0 : S → ℕ) i 0 = 0 := Function.update_eq_self_iff.2 rfl
  rw [hi0, h0] at h1
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, sum_const_zero, add_zero, sub_zero,
    Nat.factorial_zero, Nat.cast_one, Real.log_one, neg_zero] at h1 h2
  linear_combination h1 + h2

/-- For `b > 0`, `(a k + b k² - 2 log k!)` tends to infinity along the natural numbers: since
`k! ≤ k^k`, it is at least `k (b k + a - 2 log k)`, and `log k = o(k)`. -/
private theorem tendsto_mul_add_mul_sq_sub_log_factorial (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ ↦ a * k + b * k ^ 2 - 2 * Real.log k !) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ ↦ b / 2 * t + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a (tendsto_id.const_mul_atTop (by positivity))
  have hlog : ∀ᶠ t : ℝ in atTop, b / 2 * t + a ≤ b * t + a - 2 * Real.log t := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (c := b / 4) (by positivity),
      eventually_ge_atTop 0] with t ht ht0
    rw [Real.norm_eq_abs, id, Real.norm_of_nonneg ht0] at ht
    linarith [le_abs_self (Real.log t)]
  have hreal : Tendsto (fun t : ℝ ↦ t * (b * t + a - 2 * Real.log t)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_mono' atTop hlog hlin)
  refine tendsto_atTop_mono (fun k ↦ ?_) (hreal.comp tendsto_natCast_atTop_atTop)
  have hfac : Real.log k ! ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  simp only [Function.comp_apply]
  nlinarith

/-- **Divergence with a positive interaction** (Besag, §4.2.4). If `β_{ij} + β_{ji} > 0` for
some distinct sites `i`, `j`, the auto-Poisson weight has infinite total mass. -/
theorem tsum_autoPoissonWeight_eq_top (α : S → ℝ) {β : S → S → ℝ} {i j : S} (hij : i ≠ j)
    (hβ : 0 < β i j + β j i) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) = ∞ := by
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (autoPoissonWeight α β
      (Function.update (Function.update (0 : S → ℕ) i k) j k))) atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp ?_)
    simpa only [Function.comp_def, autoModel_update_update_zero α β hij] using
      tendsto_mul_add_mul_sq_sub_log_factorial (α i + α j) (b := 2⁻¹ * (β i j + β j i))
        (by positivity)
  exact top_le_iff.1 (le_of_tendsto' hlim fun k ↦
    le_tsum (fun x : S → ℕ ↦ ENNReal.ofReal (autoPoissonWeight α β x)) _)

/-- **Auto-Poisson normalizability for arbitrary interactions** (Besag, §4.2.4). The auto-Poisson
weight has finite total mass if and only if `β_{ij} + β_{ji} ≤ 0` for all `i ≠ j`. -/
theorem tsum_autoPoissonWeight_ne_top_iff_add_nonpos (α : S → ℝ) (β : S → S → ℝ) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≠ ∞ ↔
      ∀ i j, i ≠ j → β i j + β j i ≤ 0 :=
  ⟨fun h _ _ hij ↦ not_lt.1 fun hpos ↦ h (tsum_autoPoissonWeight_eq_top α hij hpos),
    tsum_autoPoissonWeight_ne_top α⟩

/-- **Auto-Poisson normalizability** (Besag, §4.2.4, p. 202; Gaetan–Guyon, pp. 69–70). For
symmetric `β`, the auto-Poisson weight has finite total mass if and only if every interaction
`β_{ij}`, `i ≠ j`, is nonpositive. -/
theorem tsum_autoPoissonWeight_ne_top_iff (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, β i j = β j i) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≠ ∞ ↔
      ∀ i j, i ≠ j → β i j ≤ 0 := by
  rw [tsum_autoPoissonWeight_ne_top_iff_add_nonpos]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  rw [hβ j i]
  constructor <;> intro h <;> linarith

/-- **Poisson full conditionals** (Besag, §4.2.4, p. 202). For symmetric `β`, the full
conditional at the site `i` of the auto-Poisson weight, with respect to the counting measures, is
the Poisson mass function with mean `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`, at every configuration
`x`. -/
theorem fullConditional_autoPoisson (α : S → ℝ) {β : S → S → ℝ} (hβ : ∀ i j, β i j = β j i)
    (i : S) (x : S → ℕ) (y : ℕ) :
    fullConditional (E := fun _ ↦ ℕ) (fun _ ↦ Measure.count)
        (fun x ↦ (autoPoissonWeight α β x).toNNReal) i x y =
      poissonMeasure (Real.exp (α i + ∑ j ∈ univ.erase i, β i j * x j)).toNNReal {y} := by
  set r := Real.exp (α i + ∑ j ∈ univ.erase i, β i j * x j) with hr
  have hr0 : 0 < r := Real.exp_pos _
  simp only [autoPoissonWeight_def]
  rw [fullConditional_autoModel (E := fun _ ↦ ℕ) _ α hβ, lintegral_count, poissonMeasure_singleton,
    Real.coe_toNNReal _ hr0.le]
  simp only [exp_mul_add_neg_log_factorial, ← hr, tsum_ofReal_pow_div_factorial hr0.le]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg]
  congr 1
  field_simp

/-- **Poisson full conditional laws.** For symmetric `β`, the law on `ℕ` with density the full
conditional at the site `i` of the auto-Poisson weight, with respect to the counting measure, is
the Poisson law with mean `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`. -/
theorem withDensity_fullConditional_autoPoisson (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, β i j = β j i) (i : S) (x : S → ℕ) :
    Measure.count.withDensity (fullConditional (E := fun _ ↦ ℕ) (fun _ ↦ Measure.count)
        (fun x ↦ (autoPoissonWeight α β x).toNNReal) i x) =
      poissonMeasure (Real.exp (α i + ∑ j ∈ univ.erase i, β i j * x j)).toNNReal := by
  refine Measure.ext_iff_singleton.2 fun y ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac, fullConditional_autoPoisson α hβ]

end TauCeti
