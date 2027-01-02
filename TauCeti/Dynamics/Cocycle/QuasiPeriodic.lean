/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Dynamics.Cocycle.AveragedExponent
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Quasi-periodic cocycles

A one-frequency quasi-periodic cocycle `(α, A)` is a continuous matrix-valued function `A` on the
circle `ℝ / ℤ`, invertible or not, over the rotation `x ↦ x + α`. Its products are
`A_m(x) = A(x + (m - 1) α) ⋯ A(x)`, that is, `TauCeti.cocycle A (· + α) m x`. Matrices act on the
Euclidean space `𝕜ⁿ` and carry the operator norm. With `log 0 = -∞` and the Lebesgue probability
measure `dx` of the circle, the averaged exponent is
`L(α, A) = ⨅ m > 0, (1 / m) ∫ log ‖A_m(x)‖ dx` in `[-∞, ∞)`, and the sum of the first `j` exponents
is `L^j(α, A) = ⨅ m > 0, (1 / m) ∫ log (σ_0(A_m(x)) ⋯ σ_(j-1)(A_m(x))) dx`, where
`σ_0 ≥ σ_1 ≥ ⋯` are the singular values. The exponent of index `i`, counted from `0`, is
`L^(i+1) - L^i`, which is `-∞` if `L^i = -∞`.

These are the averaged exponents of `TauCeti.Dynamics.Cocycle.AveragedExponent` for the operators
defined by the matrices.

## Main definitions

* `TauCeti.quasiPeriodicExponent`: the averaged exponent `L(α, A)`.
* `TauCeti.quasiPeriodicExponentSum`: the sum `L^j(α, A)` of the first `j` exponents.
* `TauCeti.quasiPeriodicPartialExponent`: the exponent of index `i`.

## Main results

* `TauCeti.tendsto_quasiPeriodicExponent`, `TauCeti.tendsto_quasiPeriodicExponentSum`,
  `TauCeti.tendsto_quasiPeriodicPartialExponent`: the three quantities are limits.
* `TauCeti.antitone_quasiPeriodicPartialExponent`: the exponents decrease.
* `TauCeti.ae_tendsto_maxExponent_quasiPeriodic`,
  `TauCeti.quasiPeriodicExponent_eq_erealIntegral_maxExponent`: the maximal exponent is a limit
  almost everywhere, and `L(α, A)` is its integral.
* `TauCeti.quasiPeriodicExponentSum_card`: `L^k(α, A) = ∫ log |det A(x)| dx` for matrices of
  size `k`.
* `TauCeti.quasiPeriodicExponent_const`: a constant matrix `B` has exponent `log ρ(B)`, where `ρ`
  is the spectral radius.

## References

* A. Avila, *Global theory of one-frequency Schrödinger operators*, Acta Math. 215 (2015), 1–54,
  arXiv:0905.3902v1, (4), p. 2, and §1.3, pp. 6–7.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The averaged exponent `L(α, A)` of the quasi-periodic cocycle `(α, A)`: the infimum over `m > 0`
of `(1 / m) ∫ log ‖A_m(x)‖ dx`, with the operator norm on the Euclidean space. -/
noncomputable def quasiPeriodicExponent (α : UnitAddCircle) (A : UnitAddCircle → Matrix ι ι 𝕜) :
    EReal :=
  averagedGrowthRate volume fun m x ↦ ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)‖ₑ

/-- The sum `L^j(α, A)` of the first `j` exponents of the quasi-periodic cocycle `(α, A)`: the
infimum over `m > 0` of `(1 / m) ∫ log (σ_0(A_m(x)) ⋯ σ_(j-1)(A_m(x))) dx`. -/
noncomputable def quasiPeriodicExponentSum (α : UnitAddCircle)
    (A : UnitAddCircle → Matrix ι ι 𝕜) (j : ℕ) : EReal :=
  averagedGrowthRate volume fun m x ↦ ENNReal.ofReal
    (∏ i ∈ Finset.range j, (Matrix.toEuclideanLin (cocycle A (· + α) m x)).singularValues i)

/-- The exponent of index `i`, counted from `0`, of the quasi-periodic cocycle `(α, A)`: the
difference `L^(i+1)(α, A) - L^i(α, A)`, which is `-∞` if `L^i(α, A) = -∞` by
`TauCeti.quasiPeriodicPartialExponent_eq_bot`. -/
noncomputable def quasiPeriodicPartialExponent (α : UnitAddCircle)
    (A : UnitAddCircle → Matrix ι ι 𝕜) (i : ℕ) : EReal :=
  quasiPeriodicExponentSum α A (i + 1) - quasiPeriodicExponentSum α A i

variable {α : UnitAddCircle} {A : UnitAddCircle → Matrix ι ι 𝕜}

/-- Unfolds `L(α, A)` as an infimum of normalized integrals. -/
theorem quasiPeriodicExponent_def (α : UnitAddCircle) (A : UnitAddCircle → Matrix ι ι 𝕜) :
    quasiPeriodicExponent α A = ⨅ (m : ℕ) (_ : 0 < m), erealIntegral volume (fun x ↦ ENNReal.log
      ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)‖ₑ) / m :=
  averagedGrowthRate_def _ _

/-- Unfolds `L^j(α, A)` as an infimum of normalized integrals. -/
theorem quasiPeriodicExponentSum_def (α : UnitAddCircle) (A : UnitAddCircle → Matrix ι ι 𝕜)
    (j : ℕ) :
    quasiPeriodicExponentSum α A j = ⨅ (m : ℕ) (_ : 0 < m),
      erealIntegral volume (fun x ↦ ENNReal.log (ENNReal.ofReal (∏ i ∈ Finset.range j,
        (Matrix.toEuclideanLin (cocycle A (· + α) m x)).singularValues i))) / m :=
  averagedGrowthRate_def _ _

/-- Unfolds the exponent of index `i` as a difference. -/
theorem quasiPeriodicPartialExponent_def (α : UnitAddCircle) (A : UnitAddCircle → Matrix ι ι 𝕜)
    (i : ℕ) : quasiPeriodicPartialExponent α A i =
      quasiPeriodicExponentSum α A (i + 1) - quasiPeriodicExponentSum α A i := (rfl)

/-- `L(α, A)` is the averaged growth rate of the norms of the operators defined by `A`. -/
theorem quasiPeriodicExponent_eq_averagedGrowthRate (α : UnitAddCircle)
    (A : UnitAddCircle → Matrix ι ι 𝕜) :
    quasiPeriodicExponent α A = averagedGrowthRate volume fun m x ↦
      ‖cocycle (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) m x‖ₑ := by
  simp only [quasiPeriodicExponent, map_cocycle]

/-- `L^j(α, A)` is the sum of the first `j` averaged exponents of the operators defined by `A`. -/
theorem quasiPeriodicExponentSum_eq_averagedExponentSum (α : UnitAddCircle)
    (A : UnitAddCircle → Matrix ι ι 𝕜) (j : ℕ) :
    quasiPeriodicExponentSum α A j = averagedExponentSum volume
      (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) j := by
  simp only [quasiPeriodicExponentSum, averagedExponentSum_def,
    ← map_cocycle (Matrix.toEuclideanCLM (𝕜 := 𝕜)),
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- The exponent of index `i` is the averaged exponent of the operators defined by `A`. -/
theorem quasiPeriodicPartialExponent_eq_averagedExponent (α : UnitAddCircle)
    (A : UnitAddCircle → Matrix ι ι 𝕜) (i : ℕ) :
    quasiPeriodicPartialExponent α A i = averagedExponent volume
      (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) i := by
  rw [quasiPeriodicPartialExponent, averagedExponent_def,
    quasiPeriodicExponentSum_eq_averagedExponentSum,
    quasiPeriodicExponentSum_eq_averagedExponentSum]

/-- The empty sum of exponents is `0`. -/
@[simp]
theorem quasiPeriodicExponentSum_zero : quasiPeriodicExponentSum α A 0 = 0 := by
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum, averagedExponentSum_zero]

/-- `L^1(α, A) = L(α, A)`, since the largest singular value is the operator norm. -/
@[simp]
theorem quasiPeriodicExponentSum_one :
    quasiPeriodicExponentSum α A 1 = quasiPeriodicExponent α A := by
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum, averagedExponentSum_one,
    quasiPeriodicExponent_eq_averagedGrowthRate]

/-- The exponent of index zero is the averaged exponent. -/
@[simp]
theorem quasiPeriodicPartialExponent_zero :
    quasiPeriodicPartialExponent α A 0 = quasiPeriodicExponent α A := by
  simp [quasiPeriodicPartialExponent_def]

/-- Once a sum of exponents is `-∞`, all later sums are `-∞`. -/
theorem quasiPeriodicExponentSum_eq_bot_of_le {i j : ℕ} (hij : i ≤ j)
    (hi : quasiPeriodicExponentSum α A i = ⊥) : quasiPeriodicExponentSum α A j = ⊥ := by
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum] at hi ⊢
  exact averagedExponentSum_eq_bot_of_le hij hi

private theorem integrable_posLog_norm_toEuclideanCLM (hA : Continuous A) :
    Integrable (fun x ↦ Real.posLog ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (A x)‖) volume :=
  (Real.continuous_posLog.comp
    (Matrix.continuous_toEuclideanCLM.comp hA).norm).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private theorem measurePreserving_add (α : UnitAddCircle) :
    MeasurePreserving (· + α) (volume : Measure UnitAddCircle) volume :=
  measurePreserving_add_right volume α

/-- **Partial exponents as limits.** For continuous `A`,
`(1 / m) ∫ log (σ_0(A_m(x)) ⋯ σ_(j-1)(A_m(x))) dx` converges to `L^j(α, A)` in `[-∞, ∞)`. -/
theorem tendsto_quasiPeriodicExponentSum (hA : Continuous A) (α : UnitAddCircle) (j : ℕ) :
    Tendsto (fun m : ℕ ↦ erealIntegral volume (fun x ↦ ENNReal.log (ENNReal.ofReal
      (∏ i ∈ Finset.range j,
        (Matrix.toEuclideanLin (cocycle A (· + α) m x)).singularValues i))) / m) atTop
      (𝓝 (quasiPeriodicExponentSum α A j)) := by
  have hB : Continuous fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y) :=
    Matrix.continuous_toEuclideanCLM.comp hA
  simpa only [quasiPeriodicExponentSum_eq_averagedExponentSum,
    ← map_cocycle (Matrix.toEuclideanCLM (𝕜 := 𝕜)),
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    (measurePreserving_add α).tendsto_averagedExponentSum hB.aestronglyMeasurable
      (integrable_posLog_norm_toEuclideanCLM hA) j

/-- **The averaged exponent as a limit.** For continuous `A`, `(1 / m) ∫ log ‖A_m(x)‖ dx` converges
to `L(α, A)` in `[-∞, ∞)`. -/
theorem tendsto_quasiPeriodicExponent (hA : Continuous A) (α : UnitAddCircle) :
    Tendsto (fun m : ℕ ↦ erealIntegral volume (fun x ↦ ENNReal.log
      ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)‖ₑ) / m) atTop
      (𝓝 (quasiPeriodicExponent α A)) := by
  have h := tendsto_quasiPeriodicExponentSum hA α 1
  simpa only [quasiPeriodicExponentSum_one, Finset.prod_range_one,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    ← ContinuousLinearMap.norm_eq_singularValues_zero, ofReal_norm] using h

/-- **Single exponents as limits.** For continuous `A`, `(1 / m) ∫ log σ_i(A_m(x)) dx` converges to
the exponent of index `i` in `[-∞, ∞)`. -/
theorem tendsto_quasiPeriodicPartialExponent (hA : Continuous A) (α : UnitAddCircle) (i : ℕ) :
    Tendsto (fun m : ℕ ↦ erealIntegral volume (fun x ↦ ENNReal.log (ENNReal.ofReal
      ((Matrix.toEuclideanLin (cocycle A (· + α) m x)).singularValues i))) / m) atTop
      (𝓝 (quasiPeriodicPartialExponent α A i)) := by
  have hB : Continuous fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y) :=
    Matrix.continuous_toEuclideanCLM.comp hA
  rw [quasiPeriodicPartialExponent_eq_averagedExponent]
  refine ((measurePreserving_add α).tendsto_averagedExponent hB.aestronglyMeasurable
    (integrable_posLog_norm_toEuclideanCLM hA) i).congr fun m ↦ ?_
  simp only [← map_cocycle (Matrix.toEuclideanCLM (𝕜 := 𝕜)),
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- The first `j` single exponents sum to `L^j(α, A)`. -/
theorem sum_range_quasiPeriodicPartialExponent (hA : Continuous A) (α : UnitAddCircle) (j : ℕ) :
    ∑ i ∈ Finset.range j, quasiPeriodicPartialExponent α A i = quasiPeriodicExponentSum α A j := by
  simp only [quasiPeriodicPartialExponent_eq_averagedExponent,
    quasiPeriodicExponentSum_eq_averagedExponentSum]
  exact sum_range_averagedExponent (A := fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y))
    (integrable_posLog_norm_toEuclideanCLM hA) _ j

/-- The sums of the first exponents are not `∞`. -/
theorem quasiPeriodicExponentSum_lt_top (hA : Continuous A) (α : UnitAddCircle) (j : ℕ) :
    quasiPeriodicExponentSum α A j < ⊤ := by
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum]
  exact averagedExponentSum_lt_top (A := fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y))
    (integrable_posLog_norm_toEuclideanCLM hA) _ j

/-- If the sum of the first `i` exponents is `-∞`, then the exponent of index `i` is `-∞`. -/
theorem quasiPeriodicPartialExponent_eq_bot {i : ℕ} (hi : quasiPeriodicExponentSum α A i = ⊥) :
    quasiPeriodicPartialExponent α A i = ⊥ := by
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum] at hi
  rw [quasiPeriodicPartialExponent_eq_averagedExponent, averagedExponent_eq_bot hi]

private theorem aestronglyMeasurable_toEuclideanCLM (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A x)) volume :=
  Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable hA

/-- **The exponents are in decreasing order.** This holds for every measurable `A`. -/
theorem antitone_quasiPeriodicPartialExponent (hA : AEStronglyMeasurable A volume)
    (α : UnitAddCircle) : Antitone (quasiPeriodicPartialExponent α A) := by
  have h := (measurePreserving_add α).quasiMeasurePreserving.antitone_averagedExponent
    (aestronglyMeasurable_toEuclideanCLM hA)
  rwa [← funext (quasiPeriodicPartialExponent_eq_averagedExponent α A)] at h

/-- **The sum of all exponents.** For measurable `A` with values in the matrices of size `k`,
`L^k(α, A) = ∫ log |det A(x)| dx`. -/
theorem quasiPeriodicExponentSum_card (hA : AEStronglyMeasurable A volume) (α : UnitAddCircle) :
    quasiPeriodicExponentSum α A (Fintype.card ι) =
      erealIntegral volume (fun x ↦ ENNReal.log ‖(A x).det‖ₑ) := by
  have h := (measurePreserving_add α).averagedExponentSum_finrank
    (aestronglyMeasurable_toEuclideanCLM hA)
  simpa only [← quasiPeriodicExponentSum_eq_averagedExponentSum, finrank_euclideanSpace,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.det_toLpLin] using h

/-- **The exponents of the `m`-step cocycle.** For `m > 0`, the cocycle `(m α, A_m)` has `m` times
the sums of exponents of `(α, A)`. -/
theorem quasiPeriodicExponentSum_nsmul (hA : Continuous A) (α : UnitAddCircle) {m : ℕ}
    (hm : 0 < m) (j : ℕ) :
    quasiPeriodicExponentSum (m • α) (cocycle A (· + α) m) j =
      m * quasiPeriodicExponentSum α A j := by
  have hB : Continuous fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y) :=
    Matrix.continuous_toEuclideanCLM.comp hA
  have h := (measurePreserving_add α).averagedExponentSum_iterate hB.aestronglyMeasurable
    (integrable_posLog_norm_toEuclideanCLM hA) hm j
  rw [quasiPeriodicExponentSum_eq_averagedExponentSum,
    quasiPeriodicExponentSum_eq_averagedExponentSum, ← h, add_right_iterate]
  simp only [map_cocycle]

/-- Each single exponent scales by `m` under passage to the `m`-step cocycle. -/
theorem quasiPeriodicPartialExponent_nsmul (hA : Continuous A) (α : UnitAddCircle) {m : ℕ}
    (hm : 0 < m) (i : ℕ) :
    quasiPeriodicPartialExponent (m • α) (cocycle A (· + α) m) i =
      m * quasiPeriodicPartialExponent α A i := by
  have h := (measurePreserving_add α).averagedExponent_iterate
    (A := fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y))
    (Matrix.continuous_toEuclideanCLM.comp hA).aestronglyMeasurable
    (integrable_posLog_norm_toEuclideanCLM hA) hm i
  rw [quasiPeriodicPartialExponent_eq_averagedExponent,
    quasiPeriodicPartialExponent_eq_averagedExponent, ← h, add_right_iterate]
  simp only [map_cocycle]

private theorem ae_tendsto_and_eq (hA : Continuous A) (α : UnitAddCircle) :
    (∀ᵐ x, Tendsto (fun m : ℕ ↦ ENNReal.log
        ‖cocycle (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) m x‖ₑ / m) atTop
      (𝓝 (maxExponent fun m ↦
        cocycle (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) m x)) ∧
      (maxExponent fun m ↦
        cocycle (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) m x) < ⊤) ∧
    quasiPeriodicExponent α A = erealIntegral volume (fun x ↦ maxExponent fun m ↦
      cocycle (fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y)) (· + α) m x) := by
  rw [quasiPeriodicExponent_eq_averagedGrowthRate]
  exact (measurePreserving_add α).ae_tendsto_maxExponent_and_averagedGrowthRate_eq
    (A := fun y ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (A y))
    (Matrix.continuous_toEuclideanCLM.comp hA).aestronglyMeasurable
    (integrable_posLog_norm_toEuclideanCLM hA)

/-- **The maximal exponent as a limit.** For continuous `A`, invertible or not,
`(1 / m) log ‖A_m(x)‖` converges for almost every `x` to the maximal exponent `χ(x)` of the
cocycle, in `[-∞, ∞)`. -/
theorem ae_tendsto_maxExponent_quasiPeriodic (hA : Continuous A) (α : UnitAddCircle) :
    ∀ᵐ x, Tendsto (fun m : ℕ ↦ ENNReal.log
        ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)‖ₑ / m) atTop
      (𝓝 (maxExponent fun m ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x))) ∧
      (maxExponent fun m ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)) < ⊤ := by
  simp only [map_cocycle]
  exact (ae_tendsto_and_eq hA α).1

/-- **Agreement with the maximal exponent.** For continuous `A`, invertible or not, `L(α, A)` is the
integral `∫ χ(x) dx` of the maximal exponent of the cocycle. -/
theorem quasiPeriodicExponent_eq_erealIntegral_maxExponent (hA : Continuous A)
    (α : UnitAddCircle) :
    quasiPeriodicExponent α A = erealIntegral volume (fun x ↦
      maxExponent fun m ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (cocycle A (· + α) m x)) := by
  simp only [map_cocycle]
  exact (ae_tendsto_and_eq hA α).2

/-- For measurable `A`, a nonnegative integral of `log |det A|` implies `L(α, A) ≥ 0`.
This applies in particular to matrices of determinant one. -/
theorem quasiPeriodicExponent_nonneg [Nonempty ι] (hA : AEStronglyMeasurable A volume)
    (hdet : 0 ≤ erealIntegral volume (fun x ↦ ENNReal.log ‖(A x).det‖ₑ)) :
    0 ≤ quasiPeriodicExponent α A := by
  have h := (measurePreserving_add α).erealIntegral_log_norm_det_le_finrank_mul_averagedExponentSum
    (aestronglyMeasurable_toEuclideanCLM hA)
  simp only [← quasiPeriodicExponentSum_eq_averagedExponentSum, finrank_euclideanSpace,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.det_toLpLin,
    quasiPeriodicExponentSum_one] at h
  have hd : (0 : EReal) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact ((EReal.mul_nonneg_iff.mp (hdet.trans h)).resolve_right fun hn ↦ hd.not_ge hn.1).2

/-- **Constant cocycles.** The averaged exponent of a constant complex matrix `B` is the logarithm
of its spectral radius, which is `-∞` for nilpotent `B`. -/
@[simp]
theorem quasiPeriodicExponent_const (α : UnitAddCircle) (B : Matrix ι ι ℂ) :
    quasiPeriodicExponent α (fun _ ↦ B) = ENNReal.log (spectralRadius ℂ B) := by
  refine tendsto_nhds_unique (tendsto_quasiPeriodicExponent continuous_const α) ?_
  have hrad : spectralRadius ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B) = spectralRadius ℂ B := by
    rw [spectralRadius, spectralRadius, AlgEquiv.quasispectrum_eq]
  have h := (ENNReal.continuous_log.tendsto _).comp
    (pow_eNorm_pow_one_div_tendsto_nhds_spectralRadius (Matrix.toEuclideanCLM (𝕜 := ℂ) B))
  rw [hrad] at h
  refine h.congr fun m ↦ ?_
  have huniv : (volume : Measure UnitAddCircle).real Set.univ = 1 := by simp [measureReal_def]
  simp only [Function.comp_apply, cocycle_const, erealIntegral_const, ENNReal.log_rpow, map_pow,
    huniv, EReal.coe_one, one_mul]
  rw [one_div, EReal.coe_inv, EReal.coe_natCast, EReal.div_eq_inv_mul]

end TauCeti
