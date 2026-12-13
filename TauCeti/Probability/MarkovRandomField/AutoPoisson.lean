/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.MarkovRandomField.AutoModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The auto-Poisson model

On the counts `x : S → ℕ` of finitely many sites, Besag's *auto-Poisson model* with site
parameters `α i` and pair parameters `β i j` has the unnormalized weight
`exp (∑_i (α_i x_i - log x_i!) + ∑_{i<j} β_{ij} x_i x_j)`: the auto-model `TauCeti.autoModel`
with `B_i(x) = x` and `C_i(x) = -log x!`.

For symmetric `β`, the full conditional at the site `i` with respect to the counting measure is
the Poisson law with mean `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`: the weight of `y` is
`λ ^ y / y!` up to a factor that does not depend on `y`, and the exponential series sums these
to `e ^ λ`.

The weight is summable over `ℕ ^ S` exactly when every interaction is nonpositive. If
`β_{ij} ≤ 0` for `i ≠ j`, the weight is at most the product `∏_i e ^ {α_i x_i} / x_i!` of
Poisson weights, whose sum is `∏_i exp (e ^ {α_i})`. If `β_{ij} + β_{ji} > 0` for some `i ≠ j`,
the weights of the configurations with `x_i = x_j = k` and the other counts `0` are
`exp ((α_i + α_j) k + ((β_{ij} + β_{ji}) / 2) k² - 2 log k!)`, and they tend to infinity since
`log k! ≤ k log k` and `log k = o(k)`. The interactions of the auto-Poisson model must therefore
be competitive.

## Main definitions

* `TauCeti.autoPoissonWeight α β x`: the unnormalized auto-Poisson weight.

## Main results

* `TauCeti.fullConditional_autoPoisson`: the full conditionals are Poisson laws.
* `TauCeti.tsum_autoPoissonWeight_ne_top`: nonpositive interactions give a finite total weight.
* `TauCeti.tsum_autoPoissonWeight_eq_top`: a positive interaction gives an infinite total
  weight.
* `TauCeti.tsum_autoPoissonWeight_ne_top_iff`: for symmetric `β`, the total weight is finite if
  and only if every interaction is nonpositive.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236: §4.2.4, p. 202.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010: pp. 69–70.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Nat

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The unnormalized **auto-Poisson weight**
`exp (∑_i (α_i x_i - log x_i!) + ∑_{i<j} β_{ij} x_i x_j)` on `ℕ ^ S`, for symmetric `β`; in
general each unordered pair has the weight `(β_{ij} + β_{ji}) / 2`. -/
def autoPoissonWeight (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) : ℝ :=
  Real.exp (autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n.factorial) x)

theorem autoPoissonWeight_def (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) :
    autoPoissonWeight α β x =
      Real.exp (autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n) (fun _ n ↦ -Real.log n.factorial)
        x) :=
  (rfl)

theorem autoPoissonWeight_pos (α : S → ℝ) (β : S → S → ℝ) (x : S → ℕ) :
    0 < autoPoissonWeight α β x :=
  Real.exp_pos _

/-- The Poisson weight `exp (η n - log n!) = (e ^ η) ^ n / n!`. -/
theorem exp_mul_add_neg_log_factorial (η : ℝ) (n : ℕ) :
    Real.exp (η * n + -Real.log n !) = Real.exp η ^ n / n ! := by
  rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), mul_comm η,
    Real.exp_natCast_mul, div_eq_mul_inv]

/-- The Poisson weights `exp (η n - log n!)` sum to `exp (e ^ η)`. -/
theorem tsum_ofReal_exp_mul_add_neg_log_factorial (η : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (η * n + -Real.log n !)) =
      ENNReal.ofReal (Real.exp (Real.exp η)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (Real.exp η)
  rw [← Real.exp_eq_exp_ℝ] at h
  simp_rw [exp_mul_add_neg_log_factorial]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable, h.tsum_eq]

/-- **The auto-Poisson model** (Besag, p. 202). For symmetric `β`, the full conditional at the
site `i` of the auto-Poisson weight, with respect to the counting measure, is the Poisson law
with mean `exp (α_i + ∑_{j ≠ i} β_{ij} x_j)`. -/
theorem fullConditional_autoPoisson (α : S → ℝ) {β : S → S → ℝ} (hβ : ∀ i j, β i j = β j i)
    (i : S) (x : S → ℕ) (y : ℕ) :
    fullConditional (E := fun _ ↦ ℕ) (fun _ ↦ Measure.count)
        (fun x ↦ (autoPoissonWeight α β x).toNNReal) i x y =
      poissonMeasure (Real.exp (α i + ∑ j ∈ univ.erase i, β i j * x j)).toNNReal {y} := by
  simp_rw [autoPoissonWeight_def]
  rw [fullConditional_autoModel (E := fun _ ↦ ℕ) _ α hβ, lintegral_count,
    tsum_ofReal_exp_mul_add_neg_log_factorial, poissonMeasure_singleton,
    Real.coe_toNNReal _ (Real.exp_nonneg _), exp_mul_add_neg_log_factorial,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg]
  congr 1
  field_simp

/-! ### Summability -/

/-- **Nonpositive interactions give a finite total weight**: if `β_{ij} ≤ 0` for all `i ≠ j`,
the auto-Poisson weight is summable over `ℕ ^ S`. -/
theorem tsum_autoPoissonWeight_ne_top (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, i ≠ j → β i j ≤ 0) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≠ ∞ := by
  -- The weight is at most the product of the Poisson weights `e ^ {α_i x_i} / x_i!`.
  refine (lt_of_le_of_lt ?_ (ENNReal.prod_lt_top (s := univ)
    (f := fun i ↦ ENNReal.ofReal (Real.exp (Real.exp (α i)))) fun _ _ ↦ ENNReal.ofReal_lt_top)).ne
  calc ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x)
      ≤ ∑' x : S → ℕ, ∏ i, ENNReal.ofReal (Real.exp (α i * x i + -Real.log (x i)!)) := by
        refine tsum_le_tsum fun x ↦ ?_
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
          autoPoissonWeight_def, autoModel_def]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hpair : 2⁻¹ * ∑ l, ∑ m ∈ univ.erase l, β l m * (x l : ℝ) * x m ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by norm_num) <| sum_nonpos fun l _ ↦
            sum_nonpos fun m hm ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (hβ l m (ne_of_mem_erase hm).symm) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        linarith
    _ = ∏ i, ∑' n : ℕ, ENNReal.ofReal (Real.exp (α i * n + -Real.log n !)) :=
        (ENNReal.prod_tsum fun i n ↦ ENNReal.ofReal (Real.exp (α i * n + -Real.log n !))).symm
    _ = ∏ i, ENNReal.ofReal (Real.exp (Real.exp (α i))) := by
        simp_rw [tsum_ofReal_exp_mul_add_neg_log_factorial]

/-- **A positive interaction gives an infinite total weight**: if `β_{ij} + β_{ji} > 0` for some
`i ≠ j`, the auto-Poisson weight is not summable over `ℕ ^ S`. -/
theorem tsum_autoPoissonWeight_eq_top (α : S → ℝ) {β : S → S → ℝ} {i j : S} (hij : i ≠ j)
    (hβ : 0 < β i j + β j i) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) = ∞ := by
  set a := α i + α j
  set b := (β i j + β j i) / 2
  -- The configurations with `x_i = x_j = k` and the other counts `0`.
  let xk : ℕ → S → ℕ := fun k l ↦ if l = i ∨ l = j then k else 0
  have hw (k : ℕ) : autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n)
      (fun _ n ↦ -Real.log n.factorial) (xk k) = a * k + b * k ^ 2 - 2 * Real.log k ! := by
    have hji : j ≠ i := hij.symm
    have h1 : ∑ l, (α l * (xk k l : ℝ) + -Real.log (xk k l)!) =
        α i * k + α j * k - 2 * Real.log k ! := by
      rw [sum_eq_add i j hij (fun l _ hl ↦ by simp [xk, hl.1, hl.2]) (by simp) (by simp)]
      simp only [xk, true_or, or_true, ite_true]
      ring
    have h2 : ∑ l, ∑ m ∈ univ.erase l, β l m * (xk k l : ℝ) * xk k m =
        (β i j + β j i) * k ^ 2 := by
      rw [sum_eq_add i j hij (fun l _ hl ↦ sum_eq_zero fun m _ ↦ by simp [xk, hl.1, hl.2])
        (by simp) (by simp),
        sum_eq_single_of_mem j (mem_erase.2 ⟨hji, mem_univ _⟩) fun m hm hmj ↦ by
          simp [xk, hmj, ne_of_mem_erase hm],
        sum_eq_single_of_mem i (mem_erase.2 ⟨hij, mem_univ _⟩) fun m hm hmi ↦ by
          simp [xk, hmi, ne_of_mem_erase hm]]
      simp only [xk, true_or, or_true, ite_true]
      ring
    rw [autoModel_def, h1, h2]
    ring
  have hlog : ∀ᶠ k : ℕ in atTop, Real.log k ≤ b / 4 * k := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < b / 4))] with k hk
    simpa [Real.norm_natCast] using (Real.le_norm_self _).trans hk
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) * (a + b / 2 * k)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_atTop_add_const_left _ a
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  by_contra h
  obtain ⟨k, hk, hkM⟩ := (hlog.and (htend.eventually_gt_atTop
    (∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x)).toReal)).exists
  have hle := (ENNReal.ofReal_le_iff_le_toReal h).1
    (le_tsum (fun x : S → ℕ ↦ ENNReal.ofReal (autoPoissonWeight α β x)) (xk k))
  -- `log k! ≤ k log k ≤ (b / 4) k²`, so the exponent is at least `k (a + (b / 2) k)`.
  have hfac : Real.log k ! ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have hk' : (k : ℝ) * Real.log k ≤ k * (b / 4 * k) :=
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  have hexp := Real.add_one_le_exp (autoModel (E := fun _ ↦ ℕ) α β (fun _ n ↦ n)
    (fun _ n ↦ -Real.log n.factorial) (xk k))
  rw [autoPoissonWeight_def] at hle
  rw [hw] at hexp hle
  nlinarith

/-- **Auto-Poisson normalizability** (Besag, §4.2.4, p. 202). For symmetric `β`, the
auto-Poisson weight is summable over `ℕ ^ S` if and only if every interaction is nonpositive. -/
theorem tsum_autoPoissonWeight_ne_top_iff (α : S → ℝ) {β : S → S → ℝ}
    (hβ : ∀ i j, β i j = β j i) :
    ∑' x : S → ℕ, ENNReal.ofReal (autoPoissonWeight α β x) ≠ ∞ ↔
      ∀ i j, i ≠ j → β i j ≤ 0 := by
  refine ⟨fun h i j hij ↦ ?_, tsum_autoPoissonWeight_ne_top α⟩
  by_contra! hpos
  exact h (tsum_autoPoissonWeight_eq_top α hij (by rw [← hβ i j]; linarith))

end TauCeti
