/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Order.FiniteFamily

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
(`TauCeti.Probability.map_orderedEigenvalues_wishartGram_columns_ginibreReal`), and for complex
Gaussian entries the eigenvalues of `X Xᴴ` form the ensemble with `β = 2` and `α = ν - p`
(`TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex`). Its particles live on
the half-line `(0, ∞)`, which is why it is not a beta gas with a real-valued potential.

The weight is integrable: the pair interaction is at most the product of the one-coordinate powers
`(1 + xᵢ) ^ (β (n - 1))`, so the weight is dominated by a product of the integrable one-particle
functions `1_{t > 0} t ^ α (1 + t) ^ (β (n - 1)) e^{-β t / 2}`. It vanishes exactly at
configurations with a nonpositive coordinate or a collision, and it is continuous and positive on
the open set of positive configurations without collisions, so its integral, the partition
function, is positive. Dividing by it gives a probability density, without the explicit
value of the partition function (the Laguerre–Selberg integral), which is
`TauCeti.Probability.laguerreBetaPartition_eq_prod_Gamma`. The weight is invariant under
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

* `TauCeti.Probability.laguerreBetaWeight_eq_zero_iff`: for `β ≠ 0` the weight vanishes exactly at
  configurations with a nonpositive coordinate or a collision.
* `TauCeti.Probability.integrable_laguerreBetaWeight` and
  `TauCeti.Probability.laguerreBetaPartition_pos`: the partition function is finite and positive.
* `TauCeti.Probability.integrable_laguerreBetaPDFReal` and
  `TauCeti.Probability.isProbabilityMeasure_laguerreBetaEnsemble`.
* `TauCeti.Probability.ae_forall_pos_laguerreBetaEnsemble`: the particles are almost surely
  positive.
* `TauCeti.Probability.measurePreserving_comp_perm_laguerreBetaEnsemble`: permutation invariance.
* `TauCeti.Probability.laguerreBetaEnsemble_setOf_strictAnti` and
  `TauCeti.Probability.map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble`: the strictly
  decreasing chamber has mass `1 / n!`, and `n!` times the ensemble on it gives every
  permutation-invariant statistic the same law as the whole ensemble.
* `TauCeti.Probability.smul_restrict_setOf_strictAnti_laguerreBetaEnsemble_eq_withDensity`: the
  density of that multiple of the restriction.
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

/-- The Laguerre beta weight is the beta weight with the one-particle weight
`1_{t > 0} t ^ α exp (-(β / 2) t)`. -/
theorem laguerreBetaWeight_eq_oneBodyBetaWeight (β α : ℝ) (n : ℕ) :
    laguerreBetaWeight β α n =
      oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-(β / 2) * t)) n :=
  funext fun x ↦ by rw [laguerreBetaWeight_def, oneBodyBetaWeight_def]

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

/-- For `β ≠ 0` the Laguerre beta weight vanishes exactly at configurations with a nonpositive
coordinate or a collision. -/
theorem laguerreBetaWeight_eq_zero_iff (hβ : β ≠ 0) {x : Fin n → ℝ} :
    laguerreBetaWeight β α n x = 0 ↔ (∃ i, x i ≤ 0) ∨ ¬Function.Injective x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hx
    simp only [not_or, not_exists, not_le, not_not] at hx
    exact (laguerreBetaWeight_pos hx.1 hx.2).ne' h
  · rintro (hx | hx)
    · exact laguerreBetaWeight_of_exists_nonpos hx
    · have hdet : (Matrix.vandermonde x).det = 0 :=
        by_contra fun h ↦ hx (Matrix.det_vandermonde_ne_zero_iff.1 h)
      rw [laguerreBetaWeight_def, hdet, abs_zero, Real.zero_rpow hβ, mul_zero]

/-- The Laguerre beta weight is invariant under permutations of the coordinates. -/
@[simp]
theorem laguerreBetaWeight_comp_perm (β α : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : laguerreBetaWeight β α n (x ∘ σ) = laguerreBetaWeight β α n x := by
  rw [laguerreBetaWeight_eq_oneBodyBetaWeight, oneBodyBetaWeight_comp_perm]

/-- The Laguerre beta weight is measurable. -/
@[fun_prop]
theorem measurable_laguerreBetaWeight (β α : ℝ) (n : ℕ) :
    Measurable (laguerreBetaWeight β α n) := by
  have h : Measurable fun t : ℝ ↦ t ^ α * rexp (-(β / 2) * t) := by fun_prop
  rw [laguerreBetaWeight_eq_oneBodyBetaWeight]
  exact measurable_oneBodyBetaWeight (h.indicator measurableSet_Ioi)

/-- For `β > 0` and `α > -1` the Laguerre beta weight is integrable: the pair interaction is at
most `∏ᵢ (1 + xᵢ) ^ (β (n - 1))` (`TauCeti.Probability.prod_abs_sub_rpow_le_coord_prod`), so the
weight is dominated by the product of the one-particle functions
`1_{t > 0} t ^ α (1 + t) ^ (β (n - 1)) exp (-(β / 2) t)`. -/
theorem integrable_laguerreBetaWeight (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    Integrable (laguerreBetaWeight β α n) := by
  set r : ℝ := β * ((n - 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * (1 + t) ^ r * rexp (-(β / 2 * t))
  have hf : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_one_add_rpow_mul_exp r (σ := α + 1) (by linarith)
        (half_pos hβ)
  refine (Integrable.fintype_prod fun _ : Fin n ↦ hf).mono'
    (measurable_laguerreBetaWeight β α n).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (laguerreBetaWeight_nonneg β α n x)]
  by_cases hx : ∀ i, 0 < x i
  · rw [laguerreBetaWeight_of_forall_pos hx, abs_det_vandermonde_rpow_eq_prod]
    calc (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β
        ≤ (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * ∏ i, (1 + |x i|) ^ r :=
          mul_le_mul_of_nonneg_left (prod_abs_sub_rpow_le_coord_prod n hβ.le x)
            (Finset.prod_nonneg fun i _ ↦ by have := hx i; positivity)
      _ = ∏ i, f (x i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [f, indicator_of_mem (mem_Ioi.2 (hx i)), abs_of_pos (hx i)]
          rw [neg_mul, mul_right_comm]
  · simp only [not_forall, not_lt] at hx
    rw [laguerreBetaWeight_of_exists_nonpos hx]
    exact Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun t (ht : 0 < t) ↦ by positivity) _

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

/-- The normalized Laguerre beta density is integrable for all parameters: when the weight is not
integrable, the partition function and hence the density vanish. -/
theorem integrable_laguerreBetaPDFReal (β α : ℝ) (n : ℕ) :
    Integrable (laguerreBetaPDFReal β α n) := by
  by_cases h : Integrable (laguerreBetaWeight β α n)
  · exact h.const_mul _
  · have h0 : laguerreBetaPDFReal β α n = 0 := funext fun x ↦ by
      rw [laguerreBetaPDFReal_def, laguerreBetaPartition_def, integral_undef h, inv_zero, zero_mul,
        Pi.zero_apply]
    rw [h0]
    exact integrable_zero _ _ _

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

/-- The Laguerre beta ensemble is the beta ensemble with the one-particle weight
`1_{t > 0} t ^ α exp (-(β / 2) t)`. -/
theorem laguerreBetaEnsemble_eq_oneBodyBetaEnsemble (β α : ℝ) (n : ℕ) :
    laguerreBetaEnsemble β α n =
      oneBodyBetaEnsemble β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-(β / 2) * t)) n := by
  simp only [laguerreBetaEnsemble_def, laguerreBetaPDFReal_def, laguerreBetaPartition_def,
    laguerreBetaWeight_eq_oneBodyBetaWeight, oneBodyBetaEnsemble_def, oneBodyBetaPartition_def]

/-- For `β > 0` and `α > -1` the Laguerre beta ensemble is a probability measure. -/
theorem isProbabilityMeasure_laguerreBetaEnsemble (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    IsProbabilityMeasure (laguerreBetaEnsemble β α n) := by
  rw [laguerreBetaEnsemble_def]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall (laguerreBetaPDFReal_nonneg β α n)) (integral_laguerreBetaPDFReal hβ hα n)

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
    ∀ᵐ x ∂laguerreBetaEnsemble β α n, Function.Injective x := by
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]
  exact ae_injective_oneBodyBetaEnsemble _ _ _

/-- The Laguerre beta ensemble is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_laguerreBetaEnsemble (β α : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (laguerreBetaEnsemble β α n)
      (laguerreBetaEnsemble β α n) := by
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]
  exact measurePreserving_comp_perm_oneBodyBetaEnsemble _ _ _ σ

/-- For `β > 0` and `α > -1` the Laguerre beta ensemble gives mass `1 / n!` to the strictly
decreasing chamber. -/
theorem laguerreBetaEnsemble_setOf_strictAnti (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    laguerreBetaEnsemble β α n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have := isProbabilityMeasure_laguerreBetaEnsemble hβ hα n
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble] at this ⊢
  exact oneBodyBetaEnsemble_setOf_strictAnti _ _ _

/-- A permutation-invariant statistic has the same law under the Laguerre beta ensemble as under
`n!` times its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble (β α : ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ℝ≥0∞) • (laguerreBetaEnsemble β α n).restrict {x | StrictAnti x}).map F =
      (laguerreBetaEnsemble β α n).map F := by
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble,
    map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble _ _ hF hFσ]

/-- **The ordered Laguerre beta density.** The measure `n!` times the Laguerre beta ensemble on the
strictly decreasing chamber, the law of the decreasing rearrangement of its particles for `β > 0`
and `α > -1`, has the density `n! Z⁻¹ ∏ᵢ xᵢ ^ α exp (-(β / 2) xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` on the
strictly decreasing tuples with positive entries and zero elsewhere, where
`Z = TauCeti.Probability.laguerreBetaPartition β α n`. -/
theorem smul_restrict_setOf_strictAnti_laguerreBetaEnsemble_eq_withDensity (β α : ℝ) (n : ℕ) :
    (n.factorial : ℝ≥0∞) • (laguerreBetaEnsemble β α n).restrict {x | StrictAnti x} =
      volume.withDensity ({x : Fin n → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}.indicator fun x ↦
        ENNReal.ofReal (n.factorial / laguerreBetaPartition β α n *
          (∏ i, x i ^ α * rexp (-(β / 2) * x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)) := by
  rw [laguerreBetaEnsemble_def, restrict_withDensity isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_indicator isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  classical
  simp only [Pi.smul_apply, indicator_apply, mem_ofPred_eq, smul_eq_mul, mul_ite, mul_zero,
    ite_and]
  refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
  split_ifs with hx
  · rw [laguerreBetaPDFReal_def, laguerreBetaWeight_of_forall_pos hx,
      abs_det_vandermonde_rpow_eq_prod, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  · rw [laguerreBetaPDFReal_def, laguerreBetaWeight_of_exists_nonpos (by simpa using hx), mul_zero,
      ENNReal.ofReal_zero, mul_zero]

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
