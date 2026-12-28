/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell.MetricVariation
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Energy of the Maxwell field

The time direction is `none`, and the spatial directions are `some i`. In signature
`(+, -, …, -)` write `Eⁱ = Fⁱ⁰` and `Φ = A₀`. The magnetic energy is written in terms of the
spatial two-form, so no choice of orientation or restriction to three spatial dimensions is
needed. In three spatial dimensions `∑ᵢⱼ Fᵢⱼ² = 2 |B|²`.

## Main results

* `PolynomialJet.maxwellStress_maxwellMinkowskiMetric_none_none` expresses the improved
  energy as a sum of squares.
* `PolynomialJet.maxwellTranslationCurrent_sub_maxwellStress_none_none` gives the discrepancy
  `E · ∇Φ` for the canonical density. Its sign is unrestricted.
* `PolynomialJet.integral_maxwellTranslationCurrent_eq` proves equality of the energies
  on a spatial slice satisfying the free Gauss constraint, assuming integrability of the
  improved density and compact support of the flux `Φ E`.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial MeasureTheory

noncomputable section

variable {R ι β : Type*} [CommRing R]

/-- The flat inverse metric in the time-positive convention of the Maxwell energy formula. -/
def maxwellMinkowskiMetric (R ι : Type*) [CommRing R] [DecidableEq ι] :
    Matrix (Option ι) (Option ι) R :=
  Matrix.diagonal (fun i ↦ i.elim 1 fun _ ↦ -1)

theorem maxwellMinkowskiMetric_def [DecidableEq ι] :
    maxwellMinkowskiMetric R ι = Matrix.diagonal (fun i ↦ i.elim 1 fun _ ↦ -1) :=
  (rfl)

theorem isSymm_maxwellMinkowskiMetric [DecidableEq ι] :
    (maxwellMinkowskiMetric R ι).IsSymm :=
  Matrix.isSymm_diagonal _

variable [Fintype ι]

theorem isUnit_det_maxwellMinkowskiMetric [DecidableEq ι] :
    IsUnit (maxwellMinkowskiMetric R ι).det := by
  rw [maxwellMinkowskiMetric_def, Matrix.det_diagonal, IsUnit.prod_univ_iff]
  rintro (_ | _) <;> simp

@[simp]
theorem maxwellMinkowskiMetric_inv [DecidableEq ι] :
    (maxwellMinkowskiMetric R ι)⁻¹ = maxwellMinkowskiMetric R ι := by
  apply Matrix.inv_eq_left_inv
  rw [maxwellMinkowskiMetric_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i <;> simp

/-- The difference between the two energy densities, in terms of the spatial gradient of
the electric potential. No equations of motion are assumed. -/
theorem maxwellTranslationCurrent_sub_maxwellStress_none_none [Invertible (2 : R)]
    (g : Matrix (Option ι) (Option ι) R) :
    maxwellTranslationCurrent (β := β) g none none - maxwellStress g none none =
      ∑ i, raisedFieldStrength g (some i) none *
        X (Sum.inr (Sum.inl none, Finsupp.single (some i) 1)) := by
  rw [← sub_apply, maxwellTranslationCurrent_sub_maxwellStress, maxwellBoundaryTerm_apply,
    Fintype.sum_option]
  simp only [raisedFieldStrength_self, zero_mul, zero_add, maxwellGauge_inl, totalDeriv_X_field,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [raisedFieldStrength_swap g (some i) none, neg_mul, neg_neg]

private theorem maxwell_energy_arithmetic [Invertible (2 : R)] {M : Type*} [AddCommGroup M]
    [Module R M] (a b : M) :
    a - (-(⅟2 * ⅟2 : R) • (-a + (-a + b))) =
      (⅟2 : R) • a + (⅟2 * ⅟2 : R) • b := by
  have h : (⅟2 + ⅟2 : R) = 1 := invOf_two_add_invOf_two
  linear_combination (norm := module) (-(⅟2 + 1 : R)) • (h • a)

variable [DecidableEq ι]

/-- Raising both indices turns the electric components `F₀ᵢ` into `Fⁱ⁰` in signature
`(+, -, …, -)`. -/
@[simp]
theorem raisedFieldStrength_maxwellMinkowskiMetric_some_none (i : ι) :
    raisedFieldStrength (β := β) (maxwellMinkowskiMetric R ι) (some i) none =
      fieldStrength none (some i) := by
  rw [maxwellMinkowskiMetric, raisedFieldStrength_diagonal, fieldStrength_swap]
  simp

/-- The two spatial signs cancel when raising the magnetic components. -/
@[simp]
theorem raisedFieldStrength_maxwellMinkowskiMetric_some_some (i j : ι) :
    raisedFieldStrength (β := β) (maxwellMinkowskiMetric R ι) (some i) (some j) =
      fieldStrength (some i) (some j) := by
  rw [maxwellMinkowskiMetric_def, raisedFieldStrength_diagonal]
  simp

private theorem maxwell_minkowski_time_contraction :
    ∑ a, fieldStrength none a *
        raisedFieldStrength (β := β) (maxwellMinkowskiMetric R ι) none a =
      -∑ i, fieldStrength none (some i) ^ 2 := by
  rw [Fintype.sum_option, fieldStrength_self, zero_mul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [raisedFieldStrength_swap, raisedFieldStrength_maxwellMinkowskiMetric_some_none, mul_neg, sq]

private theorem maxwell_minkowski_space_contraction (i : ι) :
    ∑ a, fieldStrength (some i) a *
        raisedFieldStrength (β := β) (maxwellMinkowskiMetric R ι) (some i) a =
      -(fieldStrength none (some i) ^ 2) + ∑ j, fieldStrength (some i) (some j) ^ 2 := by
  rw [Fintype.sum_option, raisedFieldStrength_maxwellMinkowskiMetric_some_none,
    fieldStrength_swap none (some i), neg_mul, ← sq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [raisedFieldStrength_maxwellMinkowskiMetric_some_some, sq]

variable [Invertible (2 : R)]

/-- The Maxwell energy density. The factor `1/4` in the magnetic term compensates for
counting both orderings of each spatial pair. -/
theorem maxwellStress_maxwellMinkowskiMetric_none_none :
    maxwellStress (β := β) (maxwellMinkowskiMetric R ι) none none =
      (⅟2 : R) • ∑ i, fieldStrength none (some i) ^ 2 +
        (⅟2 * ⅟2 : R) • ∑ i, ∑ j, fieldStrength (some i) (some j) ^ 2 := by
  have h (a : Option ι) :
      raisedFieldStrength (β := β) (maxwellMinkowskiMetric R ι) none a * fieldStrength none a =
        fieldStrength none a * raisedFieldStrength (maxwellMinkowskiMetric R ι) none a :=
    mul_comm _ _
  rw [maxwellStress_apply, ite_eq_left rfl, maxwellLagrangian_def,
    Finset.sum_congr rfl (fun a _ ↦ h a), maxwell_minkowski_time_contraction, neg_neg,
    Fintype.sum_option, maxwell_minkowski_time_contraction]
  simp only [maxwell_minkowski_space_contraction, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  exact maxwell_energy_arithmetic _ _

/-- For the time-positive flat metric, lowering the time index does not change the energy.
In particular the sum of squares for the improved current is the Hilbert energy density. -/
theorem maxwellHilbertStress_maxwellMinkowskiMetric_none_none :
    maxwellHilbertStress (β := β) (maxwellMinkowskiMetric R ι) none none =
      maxwellStress (maxwellMinkowskiMetric R ι) none none := by
  rw [← sum_smul_maxwellHilbertStress isSymm_maxwellMinkowskiMetric
    isUnit_det_maxwellMinkowskiMetric]
  simp [maxwellMinkowskiMetric, Matrix.diagonal_apply, ite_smul]

/-- Pointwise nonnegativity holds for the improved energy at every real jet. -/
theorem aeval_maxwellStress_maxwellMinkowskiMetric_none_none_nonneg
    (z : Option ι ⊕ (Option ι ⊕ β) × (Option ι →₀ ℕ) → ℝ) :
    0 ≤ aeval z (maxwellStress (maxwellMinkowskiMetric ℝ ι) none none) := by
  rw [maxwellStress_maxwellMinkowskiMetric_none_none]
  simp only [map_add, map_smul, map_sum, map_pow, smul_eq_mul, invOf_eq_inv]
  positivity

/-- **Energy improvement on a spatial slice.** Match the electric field and the gradient
of the scalar potential at a single point. The difference includes the explicit charge
term `-Φ div E` and reduces to a spatial divergence under the free Gauss law. -/
theorem aeval_maxwellTranslationCurrent_eq_add_divergence
    {g : Matrix (Option ι) (Option ι) ℝ} {z : Option ι ⊕ (Option ι ⊕ β) × (Option ι →₀ ℕ) → ℝ}
    {Φ : (ι → ℝ) → ℝ} {E : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hE : DifferentiableAt ℝ E x)
    (hdΦ : ∀ i, fderiv ℝ Φ x (Pi.single i 1) =
      z (Sum.inr (Sum.inl none, Finsupp.single (some i) 1)))
    (hEz : ∀ i, E x i = aeval z (raisedFieldStrength g (some i) none)) :
    aeval z (maxwellTranslationCurrent g none none) = aeval z (maxwellStress g none none) +
      ((∑ i, fderiv ℝ (Φ • E) x (Pi.single i 1) i) -
        Φ x * ∑ i, fderiv ℝ E x (Pi.single i 1) i) := by
  have h := (hΦ.hasFDerivAt.smul hE.hasFDerivAt).fderiv
  rw [add_comm (aeval _ _), ← sub_eq_iff_eq_add, ← map_sub,
    maxwellTranslationCurrent_sub_maxwellStress_none_none, h]
  simp only [map_sum, map_mul, aeval_X, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_left, hdΦ, hEz]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

section SpatialSlice

variable {n : ℕ}
  {g : Matrix (Option (Fin n)) (Option (Fin n)) ℝ}
  {z : (Fin n → ℝ) → Option (Fin n) ⊕
    (Option (Fin n) ⊕ β) × (Option (Fin n) →₀ ℕ) → ℝ}
  {Φ : (Fin n → ℝ) → ℝ} {E : (Fin n → ℝ) → (Fin n → ℝ)}

/-- **Equality of integrated Maxwell energies.** Compact support of the product `Φ E`
removes the boundary term. The jet identifications and Gauss law need only hold almost
everywhere. Integrability of the canonical density follows from that of the improved density,
even though the former need not be nonnegative. -/
theorem integral_maxwellTranslationCurrent_eq
    (hΦ : ContDiff ℝ 1 Φ) (hE : ContDiff ℝ 1 E)
    (hdΦ : ∀ᵐ x, ∀ i, fderiv ℝ Φ x (Pi.single i 1) =
      z x (Sum.inr (Sum.inl none, Finsupp.single (some i) 1)))
    (hEz : ∀ᵐ x, ∀ i, E x i = aeval (z x) (raisedFieldStrength g (some i) none))
    (hGauss : ∀ᵐ x, ∑ i, fderiv ℝ E x (Pi.single i 1) i = 0)
    (hc : HasCompactSupport (Φ • E))
    (hint : Integrable (fun x ↦ aeval (z x) (maxwellStress g none none))) :
    Integrable (fun x ↦ aeval (z x) (maxwellTranslationCurrent g none none)) ∧
      (∫ x, aeval (z x) (maxwellTranslationCurrent g none none)) =
        ∫ x, aeval (z x) (maxwellStress g none none) := by
  have hdiv : Integrable (fun x ↦ ∑ i, fderiv ℝ (Φ • E) x (Pi.single i 1) i) ∧
      (∫ x, ∑ i, fderiv ℝ (Φ • E) x (Pi.single i 1) i) = 0 := by
    cases n with
    | zero => simp
    | succ n => exact integral_divergence_eq_zero (hΦ.smul hE) hc
  have heq : (fun x ↦ aeval (z x) (maxwellTranslationCurrent g none none)) =ᵐ[volume]
      fun x ↦ aeval (z x) (maxwellStress g none none) +
        ∑ i, fderiv ℝ (Φ • E) x (Pi.single i 1) i := by
    filter_upwards [hdΦ, hEz, hGauss] with x hφ he hg
    rw [aeval_maxwellTranslationCurrent_eq_add_divergence
      (hΦ.differentiable one_ne_zero x) (hE.differentiable one_ne_zero x) hφ he,
      hg, mul_zero, sub_zero]
  exact ⟨(hint.add hdiv.1).congr heq.symm, by
    rw [integral_congr_ae heq, integral_add hint hdiv.1, hdiv.2, add_zero]⟩

end SpatialSlice

end

end TauCeti.PolynomialJet
