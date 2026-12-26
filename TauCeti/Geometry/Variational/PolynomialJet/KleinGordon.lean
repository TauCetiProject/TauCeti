/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Variational.PolynomialJet.FirstOrder
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.StressForm

/-!
# The Klein–Gordon Lagrangian on polynomial jets

There is one scalar field `φ`. The base directions are `Option ι` with `none` the time direction
and `some i` the spatial directions. In signature `(+, -, …, -)` the density is

`L = (φₜ² - ∑ᵢ φᵢ² - m²φ²)/2`.

Its Euler expression is `-(φₜₜ - ∑ᵢ φᵢᵢ + m²φ)`. The overall minus sign comes from the
convention that the Euler expression pairs with the variation in the first variation formula.
The column of the canonical stress tensor for time translations has time component
`(φₜ² + ∑ᵢ φᵢ² + m²φ²)/2` and spatial components `-φₜ φᵢ`.

## Main results

* `PolynomialJet.euler_kleinGordonLagrangian` computes the field equation.
* `PolynomialJet.evolutionaryDeriv_smul_kleinGordonLagrangian` gives the first variation with
  its boundary terms for a constant multiple of the density.
* `PolynomialJet.fieldEval_euler_kleinGordonLagrangian_eq_zero_iff` characterizes solutions
  in an algebra with commuting derivations.
* `PolynomialJet.totalDivergence_canonicalStress_kleinGordonLagrangian` gives the divergence
  of each column of the canonical stress tensor before imposing the equation.
* `PolynomialJet.canonicalStress_kleinGordonLagrangian_none_none` computes the energy density.
* `PolynomialJet.aeval_canonicalStress_kleinGordonLagrangian_eq_stressForm` identifies this
  density at a real jet with the energy in `TauCeti.stressForm_minkowskiForm_one_zero`,
  whose bilinear form uses the opposite metric signature.

These are local polynomial identities. The nonnegativity statement is pointwise and needs
no boundary condition or equation of motion.

## References

* *Quantum Field Theory - Borcherds* (collection label), handwritten notes (2001), p. 44
  of the 121-page scan, for the scalar density with twice our normalization and its
  first variation. The displayed variation omits the factor `φ` after `m²`.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable (ι : Type*) [Fintype ι] {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The scalar Klein–Gordon density of mass `m` in one time and `ι` spatial directions. -/
def kleinGordonLagrangian (m : R) : PolynomialJet R (Option ι) Unit :=
  (⅟2 : R) • (X (Sum.inr ((), Finsupp.single none 1)) ^ 2 -
    (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 1)) ^ 2) -
    m ^ 2 • X (Sum.inr ((), 0)) ^ 2)

theorem kleinGordonLagrangian_def (m : R) :
    kleinGordonLagrangian ι m =
      (⅟2 : R) • (X (Sum.inr ((), Finsupp.single none 1)) ^ 2 -
        (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 1)) ^ 2) -
        m ^ 2 • X (Sum.inr ((), 0)) ^ 2) :=
  (rfl)

/-- The Klein–Gordon density depends on the value and first derivatives of the field. -/
theorem kleinGordonLagrangian_mem_stage (m : R) :
    kleinGordonLagrangian ι m ∈ stage R (Option ι) Unit 1 := by
  rw [kleinGordonLagrangian_def]
  refine Subalgebra.smul_mem _ (sub_mem (sub_mem (pow_mem ?_ _)
    (Subalgebra.sum_mem _ fun i _ ↦ pow_mem ?_ _)) (Subalgebra.smul_mem _ (pow_mem ?_ _) _)) _
  all_goals exact X_field_mem_stage _ _ _ (by simp)

/-- The undifferentiated field contributes `-m²φ`. -/
@[simp]
theorem pderiv_field_kleinGordonLagrangian (m : R) :
    pderiv (Sum.inr ((), 0)) (kleinGordonLagrangian ι m) =
      -(m ^ 2 • X (Sum.inr ((), 0))) := by
  classical
  simp [kleinGordonLagrangian_def, pow_two, smul_add, -neg_add_rev]

/-- The momentum conjugate to the time derivative is `φₜ`. -/
@[simp]
theorem pderiv_time_kleinGordonLagrangian (m : R) :
    pderiv (Sum.inr ((), Finsupp.single none 1)) (kleinGordonLagrangian ι m) =
      X (Sum.inr ((), Finsupp.single none 1)) := by
  classical
  simp [kleinGordonLagrangian_def, pow_two, Finsupp.single_left_inj one_ne_zero, smul_add]

variable {ι}

/-- The spatial momenta are `-φᵢ`. -/
@[simp]
theorem pderiv_space_kleinGordonLagrangian (m : R) (i : ι) :
    pderiv (Sum.inr ((), Finsupp.single (some i) 1)) (kleinGordonLagrangian ι m) =
      -X (Sum.inr ((), Finsupp.single (some i) 1)) := by
  classical
  simp [kleinGordonLagrangian_def, pow_two, Pi.single_apply,
    Finsupp.single_left_inj one_ne_zero, mul_ite, Finset.sum_add_distrib, smul_add, -neg_add_rev]

/-- The density has no explicit dependence on any base coordinate. -/
@[simp]
theorem pderiv_base_kleinGordonLagrangian (m : R) (j : Option ι) :
    pderiv (Sum.inl j) (kleinGordonLagrangian ι m) = 0 := by
  classical
  simp [kleinGordonLagrangian_def]

variable (ι) in
/-- **The Klein–Gordon equation.** The Euler expression is `-(□φ + m²φ)`, with
`□φ = φₜₜ - ∑ᵢ φᵢᵢ`. -/
theorem euler_kleinGordonLagrangian (m : R) :
    euler () (kleinGordonLagrangian ι m) =
      -(X (Sum.inr ((), Finsupp.single none 2)) -
        (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 2))) +
        m ^ 2 • X (Sum.inr ((), 0))) := by
  rw [euler_of_mem_stage_one _ (kleinGordonLagrangian_mem_stage ι m), Fintype.sum_option]
  simp only [pderiv_field_kleinGordonLagrangian, pderiv_time_kleinGordonLagrangian,
    pderiv_space_kleinGordonLagrangian, map_neg, totalDeriv_X_field, ← Finsupp.single_add,
    one_add_one_eq_two, Finset.sum_neg_distrib]
  abel

/-- **First variation of the scalar density.** For the doubled normalization `c = 2`
in the Borcherds notes (p. 44, see References), the bulk term is `-2 Q (□φ + m²φ)`, retaining `φ`.
The time and space derivatives on the right are the boundary terms. -/
theorem evolutionaryDeriv_smul_kleinGordonLagrangian (c m : R)
    (Q : PolynomialJet R (Option ι) Unit) :
    evolutionaryDeriv (fun _ : Unit ↦ Q) (c • kleinGordonLagrangian ι m) =
      c • (-(Q * (X (Sum.inr ((), Finsupp.single none 2)) -
        (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 2))) +
        m ^ 2 • X (Sum.inr ((), 0)))) +
        (totalDeriv none (Q * X (Sum.inr ((), Finsupp.single none 1))) -
          ∑ i, totalDeriv (some i) (Q * X (Sum.inr ((), Finsupp.single (some i) 1))))) := by
  rw [Derivation.map_smul, evolutionaryDeriv_of_mem_stage_one _
    (kleinGordonLagrangian_mem_stage ι m),
    finsum_unique, PUnit.default_eq_unit, euler_kleinGordonLagrangian,
    mul_neg, totalDivergence_eq_sum, Fintype.sum_option]
  simp only [firstOrderBoundaryTerm_apply, finsum_unique, PUnit.default_eq_unit,
    pderiv_time_kleinGordonLagrangian, pderiv_space_kleinGordonLagrangian, mul_neg, map_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Vanishing of the Euler expression along a field is equivalent to the Klein–Gordon
equation in any algebra with commuting derivations. The coordinates are arbitrary since
the density is independent of the base point. -/
theorem fieldEval_euler_kleinGordonLagrangian_eq_zero_iff {B : Type*} [CommRing B]
    [Algebra R B] (m : R) (δ : Option ι → Derivation R B B)
    (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j)) (x : Option ι → B) (φ : B) :
    fieldEval δ hδ x (fun _ : Unit ↦ φ) (euler () (kleinGordonLagrangian ι m)) = 0 ↔
      δ none (δ none φ) - (∑ i, δ (some i) (δ (some i) φ)) + m ^ 2 • φ = 0 := by
  classical
  rw [euler_kleinGordonLagrangian, map_neg, neg_eq_zero]
  simp [Finsupp.coe_single, sq, mul_apply_eq_comp]

/-- **Energy–momentum balance.** The divergence of column `j` is
`φⱼ (□φ + m²φ)`, which vanishes on solutions. -/
theorem totalDivergence_canonicalStress_kleinGordonLagrangian (m : R) (j : Option ι) :
    totalDivergence R (Option ι) Unit (canonicalStress (kleinGordonLagrangian ι m) j) =
      X (Sum.inr ((), Finsupp.single j 1)) *
        (X (Sum.inr ((), Finsupp.single none 2)) -
          (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 2))) +
          m ^ 2 • X (Sum.inr ((), 0))) := by
  rw [totalDivergence_canonicalStress _ (kleinGordonLagrangian_mem_stage ι m)]
  rw [finsum_unique, euler_kleinGordonLagrangian, pderiv_base_kleinGordonLagrangian,
    sub_zero, mul_neg, neg_neg]

/-- The spatial flux of canonical energy is `-φₜ φᵢ`. -/
@[simp]
theorem canonicalStress_kleinGordonLagrangian_none_some (m : R) (i : ι) :
    canonicalStress (kleinGordonLagrangian ι m) none (some i) =
      -(X (Sum.inr ((), Finsupp.single none 1)) *
        X (Sum.inr ((), Finsupp.single (some i) 1))) := by
  classical
  simp [canonicalStress_apply, finsum_unique]

variable (ι)

/-- **Klein–Gordon energy density.** The time component of the time-translation column
is the sum of the kinetic, spatial gradient and mass energies. -/
theorem canonicalStress_kleinGordonLagrangian_none_none (m : R) :
    canonicalStress (kleinGordonLagrangian ι m) none none =
      (⅟2 : R) • (X (Sum.inr ((), Finsupp.single none 1)) ^ 2 +
        (∑ i : ι, X (Sum.inr ((), Finsupp.single (some i) 1)) ^ 2) +
        m ^ 2 • X (Sum.inr ((), 0)) ^ 2) := by
  classical
  have half (a b c : PolynomialJet R (Option ι) Unit) :
      a - (⅟2 : R) • (a - b - c) = (⅟2 : R) • (a + b + c) := by
    rw [sub_eq_iff_eq_add, ← smul_add, show a + b + c + (a - b - c) = a + a by abel,
      smul_add, invOf_two_smul_add_invOf_two_smul]
  rw [canonicalStress_apply, finsum_unique, ite_eq_left rfl,
    PUnit.default_eq_unit, pderiv_time_kleinGordonLagrangian, ← sq,
    kleinGordonLagrangian_def, half]

variable {ι}

/-- Evaluation of the polynomial energy on a real jet agrees with the Lorentzian bilinear
stress form on the time unit vector. In the `(-, +, …, +)` convention of `minkowskiForm` the
gradient has time component `-φₜ`. -/
theorem aeval_canonicalStress_kleinGordonLagrangian_eq_stressForm (m : ℝ)
    (z : Option ι ⊕ Unit × (Option ι →₀ ℕ) → ℝ) :
    aeval z (canonicalStress (kleinGordonLagrangian ι m) none none) =
      (minkowskiForm (EuclideanSpace ℝ ι)).stressForm
        (-z (Sum.inr ((), Finsupp.single none 1)),
          WithLp.toLp 2 fun i ↦ z (Sum.inr ((), Finsupp.single (some i) 1)))
        (m * z (Sum.inr ((), 0))) (1, 0) (1, 0) := by
  rw [canonicalStress_kleinGordonLagrangian_none_none, stressForm_minkowskiForm_one_zero]
  simp [EuclideanSpace.real_norm_sq_eq, invOf_eq_inv, one_div, mul_pow, mul_add]

/-- The canonical energy density of the real Klein–Gordon field is nonnegative at every jet,
including in the massless case. -/
theorem aeval_canonicalStress_kleinGordonLagrangian_nonneg (m : ℝ)
    (z : Option ι ⊕ Unit × (Option ι →₀ ℕ) → ℝ) :
    0 ≤ aeval z (canonicalStress (kleinGordonLagrangian ι m) none none) := by
  rw [aeval_canonicalStress_kleinGordonLagrangian_eq_stressForm,
    stressForm_minkowskiForm_one_zero]
  positivity

end

end TauCeti.PolynomialJet
