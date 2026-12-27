/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Maxwell.Basic
public import TauCeti.Geometry.Variational.PolynomialJet.Substitution

/-!
# Finite gauge transformations of the Maxwell potential

The substitution `A ↦ A + dε` commutes with all total derivatives. Commutation of
mixed derivatives then makes the added term disappear from the field strength.
The raised field strength and the Maxwell Lagrangian are fixed as well. This
calculation allows a field-dependent jet expression `ε` and does not require a
symmetric coefficient matrix or an inverse for the substitution.

## Main results

* `PolynomialJet.totalDeriv_maxwellGaugeShift` commutes the substitution past a total derivative.
* `PolynomialJet.maxwellGaugeShift_fieldStrength` and
  `PolynomialJet.maxwellGaugeShift_raisedFieldStrength` give invariance with both indices
  lowered and both indices raised, respectively.
* `PolynomialJet.maxwellGaugeShift_maxwellLagrangian` gives finite gauge invariance of the
  Lagrangian when two is invertible.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι β : Type*} [CommRing R] [Fintype ι]

/-- Finite gauge substitution `A ↦ A + dε`, prolonged to every jet. Extra fields
are fixed. The parameter can itself be a differential polynomial. -/
def maxwellGaugeShift (ε : PolynomialJet R ι (ι ⊕ β)) :
    PolynomialJet R ι (ι ⊕ β) →ₐ[R] PolynomialJet R ι (ι ⊕ β) :=
  substitution (fun a ↦ X (Sum.inr (a, 0)) + maxwellGauge ε a)

theorem maxwellGaugeShift_def (ε : PolynomialJet R ι (ι ⊕ β)) :
    maxwellGaugeShift ε = substitution (fun a ↦ X (Sum.inr (a, 0)) + maxwellGauge ε a) :=
  (rfl)

@[simp]
theorem maxwellGaugeShift_X_base (ε : PolynomialJet R ι (ι ⊕ β)) (j : ι) :
    maxwellGaugeShift ε (X (Sum.inl j)) = X (Sum.inl j) :=
  substitution_X_base _ _

@[simp]
theorem maxwellGaugeShift_X_inl (ε : PolynomialJet R ι (ι ⊕ β)) (a : ι) (K : ι →₀ ℕ) :
    maxwellGaugeShift ε (X (Sum.inr (Sum.inl a, K))) =
      X (Sum.inr (Sum.inl a, K)) + iteratedTotalDeriv K (totalDeriv a ε) := by
  rw [maxwellGaugeShift_def, substitution_X_field, map_add, iteratedTotalDeriv_X_field,
    zero_add, maxwellGauge_inl]

@[simp]
theorem maxwellGaugeShift_X_inr (ε : PolynomialJet R ι (ι ⊕ β)) (b : β) (K : ι →₀ ℕ) :
    maxwellGaugeShift ε (X (Sum.inr (Sum.inr b, K))) = X (Sum.inr (Sum.inr b, K)) := by
  rw [maxwellGaugeShift_def, substitution_X_field, maxwellGauge_inr, add_zero,
    iteratedTotalDeriv_X_field, zero_add]

/-- The prolonged gauge substitution commutes with every total derivative. -/
@[simp]
theorem totalDeriv_maxwellGaugeShift (ε : PolynomialJet R ι (ι ⊕ β)) (j : ι)
    (p : PolynomialJet R ι (ι ⊕ β)) :
    totalDeriv j (maxwellGaugeShift ε p) = maxwellGaugeShift ε (totalDeriv j p) :=
  totalDeriv_substitution _ _ _

/-- The finite gauge substitution `A ↦ A + dε` preserves the Maxwell field strength. -/
@[simp]
theorem maxwellGaugeShift_fieldStrength (ε : PolynomialJet R ι (ι ⊕ β)) (μ ν : ι) :
    maxwellGaugeShift ε (fieldStrength μ ν) = fieldStrength μ ν := by
  simp only [fieldStrength_def, map_sub, maxwellGaugeShift_X_inl, iteratedTotalDeriv_single,
    pow_one, Derivation.coeFn_coe]
  rw [totalDeriv_comm μ ν, add_sub_add_right_eq_sub]

/-- Raising both indices with any coefficient matrix preserves gauge invariance. -/
@[simp]
theorem maxwellGaugeShift_raisedFieldStrength (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) (μ ν : ι) :
    maxwellGaugeShift ε (raisedFieldStrength g μ ν) = raisedFieldStrength g μ ν := by
  simp only [raisedFieldStrength_def, map_sum, map_smul, maxwellGaugeShift_fieldStrength]

/-- The Maxwell Lagrangian is invariant under `A ↦ A + dε` for any coefficient matrix `g`. -/
@[simp]
theorem maxwellGaugeShift_maxwellLagrangian [Invertible (2 : R)]
    (ε : PolynomialJet R ι (ι ⊕ β))
    (g : Matrix ι ι R) :
    maxwellGaugeShift ε (maxwellLagrangian g) = maxwellLagrangian g := by
  simp only [maxwellLagrangian_def, map_smul, map_sum, map_mul, maxwellGaugeShift_fieldStrength,
    maxwellGaugeShift_raisedFieldStrength]

end

end TauCeti.PolynomialJet
