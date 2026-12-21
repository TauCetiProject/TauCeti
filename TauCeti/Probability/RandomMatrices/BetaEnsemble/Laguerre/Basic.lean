/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Data.Fin.StrictAnti
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Constructions.Pi

/-!
# The Laguerre beta ensemble

For real parameters `β > 0` and `α > -1` and a size `n`, the Laguerre beta ensemble is the
probability measure on `Fin n → ℝ` whose density with respect to Lebesgue measure is proportional
to the weight

`∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-(β / 2) xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β`,

the Laguerre `β`-ensemble with weight `x ^ α e^{-β x / 2}` in the normalization of Forrester,
*Log-Gases and Random Matrices*, Chapter 3. It is the eigenvalue law of Gaussian Gram matrices:
for a real `p × ν` matrix `X` with independent standard Gaussian entries and `p ≤ ν`, the
eigenvalues of `X Xᵀ` form the ensemble with `β = 1` and `α = (ν - p - 1) / 2`
(`TauCeti.Probability.map_orderedEigenvalues_wishartGram_columns_ginibreReal`); classically, the
complex analogue gives `β = 2` and `α = ν - p`, which is not proved here. Its particles live on
the half-line `(0, ∞)`, which is why it is not a beta gas with a real-valued potential.

The weight is integrable: the pair interaction grows at most exponentially with a small rate in
`∑ᵢ xᵢ`, so the weight is dominated by a product of one-particle Gamma weights. It is continuous
and positive on the open set of positive configurations without collisions, so its integral, the
partition function, is positive. Dividing by it gives a probability density, without the explicit
value of the partition function (the Laguerre–Selberg integral). The weight is invariant under
permutations of the coordinates, so the strictly decreasing chamber has mass `1 / n!` and every
permutation-invariant statistic has the same law under the ensemble and under `n!` times its
restriction to the chamber. For `n = 1` the ensemble is the Gamma law of shape `α + 1` and rate
`β / 2`.

## Main definitions

* `TauCeti.Probability.laguerreBetaWeight`: the unnormalized weight.
* `TauCeti.Probability.laguerreBetaPartition`: its integral, the partition function.
* `TauCeti.Probability.laguerreBetaPDFReal`: the normalized density.
* `TauCeti.Probability.laguerreBetaEnsemble`: the measure with that density.

## Main results

* `TauCeti.Probability.integrable_laguerreBetaWeight` and
  `TauCeti.Probability.laguerreBetaPartition_pos`: the partition function is finite and positive.
* `TauCeti.Probability.isProbabilityMeasure_laguerreBetaEnsemble`.
* `TauCeti.Probability.ae_forall_pos_laguerreBetaEnsemble`: the particles are almost surely
  positive.
* `TauCeti.Probability.measurePreserving_comp_perm_laguerreBetaEnsemble`: permutation invariance.
* `TauCeti.Probability.laguerreBetaEnsemble_setOf_strictAnti` and
  `TauCeti.Probability.map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble`: the strictly
  decreasing chamber has mass `1 / n!`, and `n!` times the ensemble on it gives every
  permutation-invariant statistic the same law as the whole ensemble.
* `TauCeti.Probability.laguerreBetaPartition_one` and
  `TauCeti.Probability.laguerreBetaEnsemble_one_map_eval_zero`: for `n = 1` the partition function
  is `Γ(α + 1) (β / 2) ^ (-(α + 1))` and the ensemble is `gammaMeasure (α + 1) (β / 2)`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Chapter 3.
* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti.Probability

variable {β α : ℝ} {n : ℕ}

/-! ### The weight -/

/-- The **unnormalized Laguerre beta weight**
`∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-(β / 2) xᵢ) * |det V(x)| ^ β` on `Fin n → ℝ`, where `V(x)` is the
Vandermonde matrix of `x`, so that `|det V(x)| = ∏_{i<j} |xᵢ - xⱼ|`. -/
def laguerreBetaWeight (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) (x i)) *
    |(Matrix.vandermonde x).det| ^ β

/-- Defining formula for `TauCeti.Probability.laguerreBetaWeight`. -/
theorem laguerreBetaWeight_def (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreBetaWeight β α n x =
      (∏ i, (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) (x i)) *
        |(Matrix.vandermonde x).det| ^ β := (rfl)

/-- At a configuration with positive coordinates the Laguerre beta weight is
`∏ᵢ xᵢ ^ α exp (-(β / 2) xᵢ) * |det V(x)| ^ β`. -/
theorem laguerreBetaWeight_of_forall_pos {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    laguerreBetaWeight β α n x =
      (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * |(Matrix.vandermonde x).det| ^ β := by
  rw [laguerreBetaWeight_def]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ indicator_of_mem (mem_Ioi.2 (hx i)) _

/-- The Laguerre beta weight vanishes at configurations with a nonpositive coordinate. -/
theorem laguerreBetaWeight_of_exists_nonpos {x : Fin n → ℝ} (hx : ∃ i, x i ≤ 0) :
    laguerreBetaWeight β α n x = 0 := by
  obtain ⟨i, hi⟩ := hx
  rw [laguerreBetaWeight_def, Finset.prod_eq_zero (Finset.mem_univ i)
    (indicator_of_notMem (notMem_Ioi.2 hi) _), zero_mul]

/-- The Laguerre beta weight is nonnegative. -/
theorem laguerreBetaWeight_nonneg (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ laguerreBetaWeight β α n x := by
  by_cases hx : ∀ i, 0 < x i
  · rw [laguerreBetaWeight_of_forall_pos hx]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ by have := hx i; positivity) (by positivity)
  · simp only [not_forall, not_lt] at hx
    rw [laguerreBetaWeight_of_exists_nonpos hx]

/-- The Laguerre beta weight is positive at configurations with positive and distinct
coordinates. -/
theorem laguerreBetaWeight_pos {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    0 < laguerreBetaWeight β α n x := by
  rw [laguerreBetaWeight_of_forall_pos hx]
  refine mul_pos (Finset.prod_pos fun i _ ↦ by have := hx i; positivity)
    (rpow_pos_of_pos (abs_pos.2 ?_) β)
  exact Matrix.det_vandermonde_ne_zero_iff.2 hinj

/-- The Laguerre beta weight is invariant under permutations of the coordinates. -/
@[simp]
theorem laguerreBetaWeight_comp_perm (β α : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : laguerreBetaWeight β α n (x ∘ σ) = laguerreBetaWeight β α n x := by
  have hV : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [laguerreBetaWeight_def, laguerreBetaWeight_def, hV, Matrix.det_permute, abs_mul]
  simp only [Function.comp_apply, Equiv.prod_comp σ fun i ↦
    (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) (x i)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The Laguerre beta weight is measurable. -/
@[fun_prop]
theorem measurable_laguerreBetaWeight (β α : ℝ) (n : ℕ) :
    Measurable (laguerreBetaWeight β α n) := by
  have h : Measurable fun t : ℝ ↦ t ^ α * rexp (-(β / 2) * t) := by fun_prop
  refine (Finset.measurable_prod _ fun i _ ↦
    (h.indicator measurableSet_Ioi).comp (measurable_pi_apply i)).mul ?_
  have hdet : Continuous fun x : Fin n → ℝ ↦ (Matrix.vandermonde x).det := by
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  exact hdet.abs.measurable.pow_const β

/-- The pair interaction of positive particles grows at most exponentially in their sum: with
`S = ∑ᵢ xᵢ` and `c ≥ 1`, `|det V(x)| ≤ exp (n² (log c + S / c))`. -/
private theorem abs_det_vandermonde_le_exp {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {c : ℝ}
    (hc : 1 ≤ c) :
    |(Matrix.vandermonde x).det| ≤ rexp (n * (n * (Real.log c + (∑ i, x i) / c))) := by
  set S := ∑ i, x i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hx i
  have hc0 : 0 < c := one_pos.trans_le hc
  have hL : 0 ≤ Real.log c + S / c := add_nonneg (Real.log_nonneg hc) (by positivity)
  -- Every pair distance is at most `S ≤ c exp (S / c) = exp (log c + S / c)`.
  have hpair (i j : Fin n) : |x j - x i| ≤ rexp (Real.log c + S / c) := by
    have hxi : x i ≤ S := Finset.single_le_sum (fun k _ ↦ hx k) (Finset.mem_univ i)
    have hxj : x j ≤ S := Finset.single_le_sum (fun k _ ↦ hx k) (Finset.mem_univ j)
    have hSc : S ≤ c * rexp (S / c) := by
      have := Real.add_one_le_exp (S / c)
      rw [div_add_one hc0.ne', div_le_iff₀ hc0] at this
      nlinarith [Real.exp_pos (S / c)]
    rw [Real.exp_add, Real.exp_log hc0]
    exact (abs_sub_le_iff.2 ⟨by linarith [hx i], by linarith [hx j]⟩).trans hSc
  calc |(Matrix.vandermonde x).det|
      = ∏ i, ∏ j ∈ Finset.Ioi i, |x j - x i| := by
        simp only [Matrix.det_vandermonde, Finset.abs_prod]
    _ ≤ ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, rexp (Real.log c + S / c) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hpair i j
    _ = rexp (∑ i : Fin n, (Finset.Ioi i).card * (Real.log c + S / c)) := by
        simp only [Finset.prod_const, ← Real.exp_natCast_mul, ← Real.exp_sum]
    _ ≤ rexp (n * (n * (Real.log c + S / c))) := by
        refine Real.exp_le_exp.2 ?_
        calc ∑ i : Fin n, ((Finset.Ioi i).card : ℝ) * (Real.log c + S / c)
            ≤ ∑ _i : Fin n, (n : ℝ) * (Real.log c + S / c) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hL
          _ = n * (n * (Real.log c + S / c)) := by simp

/-- With the rate `c = 4 n² + 1`, the interaction `|det V(x)| ^ β` of positive particles is at
most a constant times `exp ((β / 4) ∑ᵢ xᵢ)`, half of the confinement rate. -/
private theorem abs_det_vandermonde_rpow_le {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hβ : 0 ≤ β) :
    |(Matrix.vandermonde x).det| ^ β ≤
      rexp (n * (n * Real.log (4 * (n * n) + 1)) * β) * rexp (β / 4 * ∑ i, x i) := by
  set c : ℝ := 4 * (n * n) + 1 with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [sq_nonneg (n : ℝ)]
  have hS : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx i
  refine (rpow_le_rpow (abs_nonneg _) (abs_det_vandermonde_le_exp hx hc1) hβ).trans ?_
  rw [← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- The excess rate `n² / c` is at most `1 / 4`.
  have hn : (n : ℝ) * (n * ((∑ i, x i) / c)) * β ≤ β / 4 * ∑ i, x i := by
    rw [show (n : ℝ) * (n * ((∑ i, x i) / c)) * β = β * (∑ i, x i) * (n * n / c) by field_simp,
      show β / 4 * ∑ i, x i = β * (∑ i, x i) * (1 / 4) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hβ hS)
    rw [div_le_div_iff₀ (one_pos.trans_le hc1) (by norm_num)]
    linarith
  nlinarith

/-- For `β > 0` and `α > -1` the Laguerre beta weight is integrable: it is dominated by a constant
times the product of the one-particle weights `1_{t > 0} t ^ α exp (-(β / 4) t)`. -/
theorem integrable_laguerreBetaWeight (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    Integrable (laguerreBetaWeight β α n) := by
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-(β / 4) * t)
  have hf : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa only [rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos (by positivity : 0 < β / 4)
  have hf0 (t : ℝ) : 0 ≤ f t := by
    by_cases ht : 0 < t
    · simp only [f, indicator_of_mem (mem_Ioi.2 ht)]
      positivity
    · simp [f, indicator_of_notMem (notMem_Ioi.2 (not_lt.1 ht))]
  let K := rexp (n * (n * Real.log (4 * (n * n) + 1)) * β)
  refine ((Integrable.fintype_prod (fun _ : Fin n ↦ hf)).const_mul K).mono'
    (measurable_laguerreBetaWeight β α n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (laguerreBetaWeight_nonneg β α n x)]
  by_cases hx : ∀ i, 0 < x i
  · have hP : 0 ≤ ∏ i, x i ^ α * rexp (-(β / 2) * x i) :=
      Finset.prod_nonneg fun i _ ↦ by have := hx i; positivity
    rw [laguerreBetaWeight_of_forall_pos hx]
    calc (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * |(Matrix.vandermonde x).det| ^ β
        ≤ (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * (K * rexp (β / 4 * ∑ i, x i)) :=
          mul_le_mul_of_nonneg_left (abs_det_vandermonde_rpow_le (fun i ↦ (hx i).le) hβ.le) hP
      _ = K * ∏ i, f (x i) := by
          rw [mul_comm, mul_assoc, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [f, indicator_of_mem (mem_Ioi.2 (hx i))]
          rw [mul_comm, mul_assoc, ← Real.exp_add]
          ring_nf
  · simp only [not_forall, not_lt] at hx
    rw [laguerreBetaWeight_of_exists_nonpos hx]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ hf0 _)

/-! ### The partition function and the normalized density -/

/-- The **partition function** of the Laguerre beta ensemble, the integral of
`TauCeti.Probability.laguerreBetaWeight` over `Fin n → ℝ`. -/
def laguerreBetaPartition (β α : ℝ) (n : ℕ) : ℝ :=
  ∫ x, laguerreBetaWeight β α n x

/-- Defining formula for `TauCeti.Probability.laguerreBetaPartition`. -/
theorem laguerreBetaPartition_def (β α : ℝ) (n : ℕ) :
    laguerreBetaPartition β α n = ∫ x, laguerreBetaWeight β α n x := (rfl)

/-- For `β > 0` and `α > -1` the partition function of the Laguerre beta ensemble is positive:
the weight is positive on the nonempty open set of positive configurations without collisions. -/
theorem laguerreBetaPartition_pos (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    0 < laguerreBetaPartition β α n := by
  rw [laguerreBetaPartition_def, integral_pos_iff_support_of_nonneg
    (laguerreBetaWeight_nonneg β α n) (integrable_laguerreBetaWeight hβ hα n)]
  let U : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i} ∩ {x | Function.Injective x}
  have hU : IsOpen U := by
    refine IsOpen.inter ?_ (TauCeti.isOpen_setOf_injective (X := ℝ) (κ := Fin n))
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hne : U.Nonempty := ⟨fun i ↦ (i : ℝ) + 1, fun i ↦ by positivity, fun i j h ↦ by
    simpa [Fin.ext_iff] using h⟩
  exact (hU.measure_pos volume hne).trans_le
    (measure_mono fun x hx ↦ (laguerreBetaWeight_pos hx.1 hx.2).ne')

/-- The **normalized Laguerre beta density**, the weight divided by the partition function. -/
def laguerreBetaPDFReal (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (laguerreBetaPartition β α n)⁻¹ * laguerreBetaWeight β α n x

/-- Defining formula for `TauCeti.Probability.laguerreBetaPDFReal`. -/
theorem laguerreBetaPDFReal_def (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreBetaPDFReal β α n x =
      (laguerreBetaPartition β α n)⁻¹ * laguerreBetaWeight β α n x := (rfl)

/-- The normalized Laguerre beta density is nonnegative. -/
theorem laguerreBetaPDFReal_nonneg (β α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ laguerreBetaPDFReal β α n x := by
  have h : 0 ≤ laguerreBetaPartition β α n :=
    integral_nonneg (laguerreBetaWeight_nonneg β α n)
  rw [laguerreBetaPDFReal_def]
  exact mul_nonneg (inv_nonneg.2 h) (laguerreBetaWeight_nonneg β α n x)

/-- The normalized Laguerre beta density is measurable. -/
@[fun_prop]
theorem measurable_laguerreBetaPDFReal (β α : ℝ) (n : ℕ) :
    Measurable (laguerreBetaPDFReal β α n) :=
  (measurable_laguerreBetaWeight β α n).const_mul _

/-- The normalized Laguerre beta density is invariant under permutations of the coordinates. -/
@[simp]
theorem laguerreBetaPDFReal_comp_perm (β α : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : laguerreBetaPDFReal β α n (x ∘ σ) = laguerreBetaPDFReal β α n x := by
  rw [laguerreBetaPDFReal_def, laguerreBetaWeight_comp_perm, laguerreBetaPDFReal_def]

/-- For `β > 0` and `α > -1` the normalized Laguerre beta density integrates to `1`. -/
theorem integral_laguerreBetaPDFReal (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    ∫ x, laguerreBetaPDFReal β α n x = 1 := by
  simp_rw [laguerreBetaPDFReal_def]
  rw [integral_const_mul, ← laguerreBetaPartition_def,
    inv_mul_cancel₀ (laguerreBetaPartition_pos hβ hα n).ne']

/-! ### The ensemble -/

/-- The **Laguerre beta ensemble** of size `n` with parameters `β` and `α`: the measure on
`Fin n → ℝ` with density `TauCeti.Probability.laguerreBetaPDFReal β α n` with respect to Lebesgue
measure. It is a probability measure for `β > 0` and `α > -1`
(`TauCeti.Probability.isProbabilityMeasure_laguerreBetaEnsemble`). -/
def laguerreBetaEnsemble (β α : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laguerreBetaPDFReal β α n x)

/-- Defining formula for `TauCeti.Probability.laguerreBetaEnsemble`. -/
theorem laguerreBetaEnsemble_def (β α : ℝ) (n : ℕ) :
    laguerreBetaEnsemble β α n =
      volume.withDensity fun x ↦ ENNReal.ofReal (laguerreBetaPDFReal β α n x) := (rfl)

/-- For `β > 0` and `α > -1` the Laguerre beta ensemble is a probability measure. -/
theorem isProbabilityMeasure_laguerreBetaEnsemble (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    IsProbabilityMeasure (laguerreBetaEnsemble β α n) := by
  have hint : Integrable (laguerreBetaPDFReal β α n) :=
    (integrable_laguerreBetaWeight hβ hα n).const_mul _
  constructor
  rw [laguerreBetaEnsemble_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (laguerreBetaPDFReal_nonneg β α n)),
    integral_laguerreBetaPDFReal hβ hα n, ENNReal.ofReal_one]

/-- Integrating against the Laguerre beta ensemble is integrating against its real density with
respect to Lebesgue measure. -/
theorem integral_laguerreBetaEnsemble_eq_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (β α : ℝ) (n : ℕ) (f : (Fin n → ℝ) → E) :
    ∫ x, f x ∂laguerreBetaEnsemble β α n = ∫ x, laguerreBetaPDFReal β α n x • f x :=
  TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_laguerreBetaPDFReal β α n).aemeasurable
    (.of_forall (laguerreBetaPDFReal_nonneg β α n)) f

/-- The particles of the Laguerre beta ensemble are almost surely positive. -/
theorem ae_forall_pos_laguerreBetaEnsemble (β α : ℝ) (n : ℕ) :
    ∀ᵐ x ∂laguerreBetaEnsemble β α n, ∀ i, 0 < x i := by
  rw [laguerreBetaEnsemble_def, ae_withDensity_iff
    (measurable_laguerreBetaPDFReal β α n).ennreal_ofReal]
  refine .of_forall fun x hx ↦ ?_
  by_contra h
  simp only [not_forall, not_lt] at h
  simp [laguerreBetaPDFReal_def, laguerreBetaWeight_of_exists_nonpos h] at hx

/-- The particles of the Laguerre beta ensemble are almost surely distinct, since the ensemble
has a density with respect to Lebesgue measure. -/
theorem ae_injective_laguerreBetaEnsemble (β α : ℝ) (n : ℕ) :
    ∀ᵐ x ∂laguerreBetaEnsemble β α n, Function.Injective x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_pi fun _ : Fin n ↦ volume)

/-- The Laguerre beta ensemble is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_laguerreBetaEnsemble (β α : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (laguerreBetaEnsemble β α n)
      (laguerreBetaEnsemble β α n) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ)
  have he : ⇑e = fun x ↦ x ∘ σ := MeasurableEquiv.coe_arrowCongr'_symm_refl σ
  have hvol : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' σ.symm (.refl ℝ) (.id volume)
  have hpdf : (fun x ↦ ENNReal.ofReal (laguerreBetaPDFReal β α n x)) ∘ e =
      fun x ↦ ENNReal.ofReal (laguerreBetaPDFReal β α n x) := by
    funext x
    simp [he]
  rw [← he]
  refine ⟨e.measurable, ?_⟩
  conv_lhs => rw [laguerreBetaEnsemble_def, ← hpdf]
  rw [e.measurableEmbedding.map_withDensity_comp, hvol.map_eq, laguerreBetaEnsemble_def]

/-- For `β > 0` and `α > -1` the Laguerre beta ensemble gives mass `1 / n!` to the strictly
decreasing chamber. -/
theorem laguerreBetaEnsemble_setOf_strictAnti (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    laguerreBetaEnsemble β α n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have := isProbabilityMeasure_laguerreBetaEnsemble hβ hα n
  have h := measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    (measurePreserving_comp_perm_laguerreBetaEnsemble β α n)
    (ae_injective_laguerreBetaEnsemble β α n) (S := Set.univ) (fun _ _ ↦ Iff.rfl) Fin.revPerm
  rw [Set.univ_inter, setOf_strictMono_comp_revPerm, measure_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

/-- A permutation-invariant statistic has the same law under the Laguerre beta ensemble as under
`n!` times its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble (β α : ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ℝ≥0∞) • (laguerreBetaEnsemble β α n).restrict {x | StrictAnti x}).map F =
      (laguerreBetaEnsemble β α n).map F := by
  rw [Measure.map_smul _ hF.aemeasurable, map_eq_nsmul_map_restrict_setOf_strictMono_comp
    (measurePreserving_comp_perm_laguerreBetaEnsemble β α n)
    (ae_injective_laguerreBetaEnsemble β α n) hF hFσ Fin.revPerm, setOf_strictMono_comp_revPerm,
    Nat.cast_smul_eq_nsmul]

/-! ### One particle -/

/-- The one-point Laguerre beta weight is the Gamma weight `1_{t > 0} t ^ α exp (-(β / 2) t)`. -/
@[simp]
theorem laguerreBetaWeight_one (β α : ℝ) (x : Fin 1 → ℝ) :
    laguerreBetaWeight β α 1 x =
      (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) (x 0) := by
  simp [laguerreBetaWeight_def, Matrix.det_unique]

/-- The partition function of the one-point Laguerre beta ensemble is
`Γ(α + 1) (β / 2) ^ (-(α + 1))`. -/
theorem laguerreBetaPartition_one (hβ : 0 < β) (hα : -1 < α) :
    laguerreBetaPartition β α 1 = Real.Gamma (α + 1) * (β / 2) ^ (-(α + 1)) := by
  have h1 : ∫ x : Fin 1 → ℝ, laguerreBetaWeight β α 1 x =
      ∫ t, (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) t := by
    simp only [laguerreBetaWeight_one]
    exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (g := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-(β / 2) * t))
  rw [laguerreBetaPartition_def, h1, integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (by linarith)
    (by positivity : 0 < β / 2)
  simp only [add_sub_cancel_right] at h
  simp only [neg_mul, h, one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ β / 2),
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ β / 2)]
  ring

/-- **The one-point Laguerre beta ensemble is a Gamma law**: for `β > 0`, `α > -1` and `n = 1`
the ensemble is `gammaMeasure (α + 1) (β / 2)`, of shape `α + 1` and rate `β / 2`. -/
theorem laguerreBetaEnsemble_one_map_eval_zero (hβ : 0 < β) (hα : -1 < α) :
    (laguerreBetaEnsemble β α 1).map (fun x ↦ x 0) = gammaMeasure (α + 1) (β / 2) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ⇑e = fun x ↦ x 0 := by
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have hvol : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpdf : (fun x ↦ ENNReal.ofReal (laguerreBetaPDFReal β α 1 x)) =
      (fun t ↦ ENNReal.ofReal ((laguerreBetaPartition β α 1)⁻¹ *
        (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-(β / 2) * t)) t)) ∘ e := by
    funext x
    simp [laguerreBetaPDFReal_def, he]
  rw [← he, laguerreBetaEnsemble_def, hpdf, e.measurableEmbedding.map_withDensity_comp,
    hvol.map_eq, gammaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
  rw [gammaPDF, gammaPDFReal, laguerreBetaPartition_one hβ hα]
  rcases ht.lt_or_gt with ht | ht
  · simp [indicator_of_notMem (notMem_Ioi.2 ht.le), not_le.2 ht]
  · simp only [indicator_of_mem (mem_Ioi.2 ht), ht.le, ↓reduceIte, add_sub_cancel_right]
    congr 1
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ β / 2)]
    field_simp

end TauCeti.Probability
