/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.PhiPsi

/-!
# Translating measures on `ℤ_p`

Translation by `b ∈ ℤ_p` pushes a measure `μ` on `ℤ_p` forward along `x ↦ x + b`. On Amice
transforms it is multiplication by the binomial series `(1 + T) ^ b`: this is the coefficientwise
form of `(1 + T) ^ (x + b) = (1 + T) ^ b (1 + T) ^ x`, that is, of the Chu–Vandermonde identity
`(x + b choose n) = ∑_{i + j = n} (b choose i) (x choose j)` for the Mahler basis.

The operator `ψ` intertwines translation by `p b` with translation by `b`, because
`x + p b ∈ pℤ_p` exactly when `x ∈ pℤ_p`, and then `(x + p b) / p = x / p + b`. On Amice
transforms this is the semilinearity of `ψ` with respect to the binomial series:

`ψ ((1 + T) ^ (p b) F) = (1 + T) ^ b ψ F`.

## Main results

* `AbstractMeasure.amiceTransform_map_addRight`: `A_(τ_b μ) = (1 + T) ^ b A_μ`.
* `AbstractMeasure.psiMeasure_map_addRight_mul`: `ψ (τ_(p b) μ) = τ_b (ψ μ)`.
* `TauCeti.psiSeries_binomialSeries_mul_mul`: `ψ ((1 + T) ^ (p b) F) = (1 + T) ^ b ψ F`.
* `TauCeti.psiSeries_one_add_X_pow_mul_mul`: the same for natural exponents.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §II.2.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.5.
-/

public noncomputable section

open ContinuousMap PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

/-- **Translation on Amice transforms**: pushing a measure forward along `x ↦ x + b` multiplies
its Amice transform by the binomial series `(1 + T) ^ b`. -/
theorem amiceTransform_map_addRight {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]
    (b : ℤ_[p]) (μ : D(ℤ_[p], R)) :
    (map (ContinuousMap.addRight b) μ).amiceTransform =
      binomialSeries R b * μ.amiceTransform := by
  ext n
  -- the Chu–Vandermonde identity for the Mahler basis, pushed into `R`
  have htest : ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))).comp
      (ContinuousMap.addRight b) = ∑ ij ∈ Finset.antidiagonal n,
        algebraMap ℤ_[p] R (Ring.choose b ij.1) • ((mahler ij.2 : C(ℤ_[p], ℤ_[p])) • 1) := by
    ext x
    simp only [comp_apply, coe_addRight, smul_apply', mahler_apply, coe_sum, Finset.sum_apply]
    rw [add_comm, Ring.add_choose_eq n (Commute.all b x), Finset.sum_smul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [Algebra.smul_def, mahler_apply]
  rw [coeff_amiceTransform, map_apply, htest, map_sum, coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [map_smul, coeff_amiceTransform, binomialSeries_coeff, smul_eq_mul,
    Algebra.smul_def (Ring.choose b ij.1) (1 : R), mul_one]

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- `ψ` intertwines translation by `p b` with translation by `b`:
`ψ (τ_(p b) μ) = τ_b (ψ μ)`. -/
theorem psiMeasure_map_addRight_mul (b : ℤ_[p]) (μ : D(ℤ_[p], R)) :
    psiMeasure (map (ContinuousMap.addRight ((p : ℤ_[p]) * b)) μ) =
      map (ContinuousMap.addRight b) (psiMeasure μ) := by
  ext f
  simp only [psiMeasure_apply, map_apply]
  congr 1
  ext x
  by_cases hx : (p : ℤ_[p]) ∣ x
  · obtain ⟨y, rfl⟩ := hx
    simp [← mul_add, PadicInt.divideByP_mul,
      pMultiplesIndicator_eq_one (dvd_mul_right (p : ℤ_[p]) _)]
  · have hxb : ¬(p : ℤ_[p]) ∣ x + p * b := fun h ↦
      hx (by simpa using dvd_sub h (dvd_mul_right (p : ℤ_[p]) b))
    simp [pMultiplesIndicator_eq_zero hx, pMultiplesIndicator_eq_zero hxb]

end AbstractMeasure

namespace TauCeti

open AbstractMeasure

/-- **Semilinearity of `ψ`** on integral Amice transforms:
`ψ ((1 + T) ^ (p b) F) = (1 + T) ^ b ψ F`. -/
theorem psiSeries_binomialSeries_mul_mul (b : ℤ_[p]) (F : ℤ_[p]⟦X⟧) :
    psiSeries p (binomialSeries ℤ_[p] ((p : ℤ_[p]) * b) * F) =
      binomialSeries ℤ_[p] b * psiSeries p F := by
  obtain ⟨μ, rfl⟩ := amiceTransformEquiv.surjective F
  rw [amiceTransformEquiv_apply, ← amiceTransform_map_addRight, psiSeries_amiceTransform,
    psiMeasure_map_addRight_mul, amiceTransform_map_addRight, psiSeries_amiceTransform]

/-- **Semilinearity of `ψ`** for natural exponents: `ψ ((1 + T) ^ (p n) F) = (1 + T) ^ n ψ F`. -/
theorem psiSeries_one_add_X_pow_mul_mul (n : ℕ) (F : ℤ_[p]⟦X⟧) :
    psiSeries p ((1 + X) ^ (p * n) * F) = (1 + X) ^ n * psiSeries p F := by
  simpa only [← Nat.cast_mul, binomialSeries_nat] using
    psiSeries_binomialSeries_mul_mul (p := p) (n : ℤ_[p]) F

-- At `p = 3`, `ψ ((1 + T) ^ 3 (1 + T)) = (1 + T) ψ (1 + T) = 0`: the factor `(1 + T) ^ 3` passes
-- through `ψ` as `1 + T`, while the remaining atom at the unit `1` is killed.
example : psiSeries 3 ((1 + X) ^ (3 * 1) * (1 + X)) = 0 := by
  rw [psiSeries_one_add_X_pow_mul_mul, psiSeries_one_add_X, mul_zero]

end TauCeti
