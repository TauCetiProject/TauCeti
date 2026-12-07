/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Opposite
public import TauCeti.Algebra.Cluster.ExchangeData.Opposite
public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Opposite seeds and mutation

Passing to the opposite algebra negates both the exchange matrix and the alternating
form, reverses the exchange polynomials, and preserves each exchange element under
`MulOpposite.op`. The two signs in column compatibility cancel, keeping the weights.

The opposite of a mutation target has the correct opposite chart. Over the scalar
coefficient system, its unselected polynomials must also be scaled by inverse degree
powers of their original dilation factors to obtain the actual opposite mutation
target. Endpoint-one polynomials give exact transport without a rescaling.

The mutation conventions are those of Berenstein and Zelevinsky,
*Quantum cluster algebras*, §§3–4, and Nakanishi,
*Structure of seeds in generalized cluster algebras*, §2.
-/

public section

namespace TauCeti.Seed

open MulOpposite

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Take the opposite of the chart, negate the exchange matrix and form, and reverse
the exchange polynomials. -/
noncomputable def op (s : Seed c row u B) : Seed c row u Bᵐᵒᵖ where
  state := s.state.opposite
  isNormalized := s.isNormalized.opposite
  form := -s.form
  isAlt := LinearMap.BilinForm.isAlt_neg.mpr s.isAlt
  weights := s.weights
  compatibility := by
    refine Matrix.isColumnCompatible_iff.mpr fun k i ↦ ?_
    simpa using Matrix.isColumnCompatible_iff.mp s.compatibility k i
  chart := s.chart.op s.isAlt

@[simp]
theorem op_state (s : Seed c row u B) : s.op.state = s.state.opposite := (rfl)

@[simp]
theorem op_form (s : Seed c row u B) : s.op.form = -s.form := (rfl)

@[simp]
theorem op_formMatrix (s : Seed c row u B) : s.op.formMatrix = -s.formMatrix := by
  simp [formMatrix_def]

@[simp]
theorem op_weights (s : Seed c row u B) : s.op.weights = s.weights := (rfl)

@[simp]
theorem op_monomial (s : Seed c row u B) (a : I →₀ ℤ) :
    s.op.chart.monomial a = Units.opEquiv.symm (MulOpposite.op (s.chart.monomial a)) :=
  BasedChart.op_monomial _ _ _

/-- Exchange elements in opposite seeds are the opposites of the original exchange elements. -/
@[simp]
theorem exchangeElement_op (s : Seed c row u B) (k : K) :
    s.op.exchangeElement k = MulOpposite.op (s.exchangeElement k) := by
  rw [exchangeElement_def, exchangeElement_def]
  simp only [op_state, ExchangeData.opposite_polynomial, ExchangePolynomial.degree_reverse,
    op_monomial, Units.coe_opEquiv_symm, unop_op, ← op_smul, ← Finset.op_sum]
  apply MulOpposite.op_injective.eq_iff.mpr
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl : l ≤ (s.state.polynomial k).degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp [ExchangeData.exchangeExponent_opposite _ hl, hl]

/-- Opposite seeds have exactly the same zero-column unit conditions. -/
@[simp]
theorem admissible_op_iff (s : Seed c row u B) : s.op.Admissible ↔ s.Admissible := by
  simp [admissible_iff, MulOpposite.algebraMap_apply]

/-- Passing to the opposite algebra transports the chart with the same frozen inverses. -/
@[simp]
theorem chartAlgebra_op (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row}) :
    s.op.chartAlgebra S = (s.chartAlgebra S).op := by
  have hop (A : Set B) : unop ⁻¹' A = MulOpposite.op '' A :=
    (MulOpposite.opEquiv.image_eq_preimage_symm A).symm
  rw [chartAlgebra_def, chartAlgebra_def, Subalgebra.op_adjoin, hop]
  simp only [Set.image_union, ← Set.range_comp, Set.image_image, Function.comp_def,
    op_monomial, ← map_inv, Units.coe_opEquiv_symm, unop_inv, unop_op]

section Mutation

variable [DecidableEq K] {s t : Seed c row u B} {k : K}

open Matrix in
private theorem IsMutation.op_formMatrix_eq (h : s.IsMutation k t) :
    t.op.formMatrix = formMutation row s.op.state.exchange.matrix s.op.formMatrix k := by
  have hoff (j : I) (hj : j ≠ row k) :
      (s.state.exchange.matrixᵀ * s.formMatrix) k j = 0 := by
    simpa [formMatrix_def, Matrix.mul_apply, Ne.symm hj] using
      Matrix.isColumnCompatible_iff.mp s.compatibility k j
  simp only [op_formMatrix, op_state, ExchangeData.opposite_matrix, formMutation_neg,
    formMutation_neg_left _ _ s.isAlt_formMatrix _ (s.state.exchange.matrix_row_self k) hoff,
    h.formMatrix_eq]

/-- The actual target of mutation of an opposite seed. It has the opposite chart and
form of the original target, with the exchange data mutated in the opposite order. -/
noncomputable def IsMutation.opTarget (h : s.IsMutation k t) : Seed c row u Bᵐᵒᵖ :=
  { t.op with
    state := s.op.state.mutation c k
    isNormalized := s.op.isNormalized.mutation k
    compatibility := by
      have hm : (s.op.state.mutation c k).exchange.matrix = t.op.state.exchange.matrix := by
        simp [h.state_eq]
      rw [hm]
      exact t.op.compatibility }

@[simp]
theorem IsMutation.opTarget_state (h : s.IsMutation k t) :
    h.opTarget.state = s.op.state.mutation c k := (rfl)

@[simp]
theorem IsMutation.opTarget_form (h : s.IsMutation k t) :
    h.opTarget.form = -t.form := (rfl)

@[simp]
theorem IsMutation.opTarget_monomial (h : s.IsMutation k t) (a : I →₀ ℤ) :
    h.opTarget.chart.monomial a = t.op.chart.monomial a := (rfl)

/-- Opposite transport of a mutation, using the actual mutated opposite exchange data. -/
protected theorem IsMutation.op (h : s.IsMutation k t) : s.op.IsMutation k h.opTarget where
  state_eq := h.opTarget_state
  formMatrix_eq := by simpa [formMatrix_def] using h.op_formMatrix_eq
  coordinate_eq := by simpa using congrArg MulOpposite.op h.coordinate_eq
  coordinate_eq_of_ne i hi := by simp [h.coordinate_eq_of_ne i hi]

/-- The transported target has the opposite of the original target's chart algebra. -/
@[simp]
theorem IsMutation.chartAlgebra_opTarget (h : s.IsMutation k t)
    (S : Set {i : I // i ∉ Set.range row}) :
    h.opTarget.chartAlgebra S = (t.chartAlgebra S).op := by
  rw [← chartAlgebra_op]
  simp only [chartAlgebra_def, opTarget_monomial]

end Mutation

section ScalarMutation

variable [DecidableEq K] {s t : Seed (CoefficientSystem.trivial R) row u B} {k : K}

/-- The unscaled opposite target is a mutation exactly when all the unselected
dilation factors have degree power one. -/
theorem IsMutation.op_iff (h : s.IsMutation k t) :
    s.op.IsMutation k t.op ↔
      ∀ j ≠ k, (s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k)) ^
        (s.state.polynomial j).degree = 1 := by
  have hstate : t.op.state = (s.state.mutation (CoefficientSystem.trivial R) k).opposite :=
    congrArg ExchangeData.opposite h.state_eq
  rw [← s.state.mutation_opposite_eq_iff k, ← hstate]
  constructor
  · exact fun h' ↦ h'.state_eq.symm
  · intro hm
    have ht : h.opTarget = t.op := Seed.ext hm rfl h.opTarget_monomial
    exact ht ▸ h.op

/-- If the selected polynomial has endpoints one, the opposite of the original
target already has the correct opposite mutation data. -/
theorem IsMutation.op_of_isEndpointOne (h : s.IsMutation k t)
    (hk : (s.state.polynomial k).IsEndpointOne) : s.op.IsMutation k t.op :=
  h.op_iff.mpr fun j _ ↦ by simp [hk.dilationFactor]

/-- The exchange at an unselected direction after the transported mutation differs from the
original exchange by the inverse degree power of the propagation factor. -/
theorem IsMutation.exchangeElement_opTarget_of_ne (h : s.IsMutation k t) {j : K} (hj : j ≠ k) :
    h.opTarget.exchangeElement j =
      (↑(((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k)) ^
        (s.state.polynomial j).degree)⁻¹ : Rˣ) : R) • MulOpposite.op (t.exchangeElement j) := by
  let e : Rˣ := ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k)) ^
    (s.state.polynomial j).degree)⁻¹
  have hp : h.opTarget.state.polynomial j = (t.op.state.polynomial j).scale e := by
    simpa only [e, opTarget_state, op_state, h.state_eq] using
      s.state.mutation_opposite_polynomial_of_ne hj
  have hm : h.opTarget.state.exchange.matrix = t.op.state.exchange.matrix := by
    simp [h.state_eq]
  have hdeg : (h.opTarget.state.polynomial j).degree = (t.op.state.polynomial j).degree := by
    rw [hp, ExchangePolynomial.degree_scale]
  have hexp (l : ℕ) :
      h.opTarget.state.exchangeExponent j l = t.op.state.exchangeExponent j l := by
    ext i
    simp only [ExchangeData.exchangeExponent_apply, ExchangeData.dividedColumn_def, hm, hdeg]
  rw [← exchangeElement_op, exchangeElement_def, exchangeElement_def, hp,
    ExchangePolynomial.degree_scale, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [hexp, opTarget_monomial]
    simp only [CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply,
      ExchangePolynomial.coeff_scale, mul_smul, e]

/-- Every second mutation in a different direction can also be performed in the opposite
algebra. Its new coordinate is scaled by the coefficient unit from reversal of the first
dilation, and its other coordinates are the opposites of the original ones. -/
theorem IsMutation.exists_op_second {v : Seed (CoefficientSystem.trivial R) row u B}
    (h : s.IsMutation k t) {j : K} (hj : j ≠ k) (h' : t.IsMutation j v) :
    ∃ v' : Seed (CoefficientSystem.trivial R) row u Bᵐᵒᵖ,
      h.opTarget.IsMutation j v' ∧
      (v'.chart.monomial (Finsupp.single (row j) 1) : Bᵐᵒᵖ) =
        (↑(((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k)) ^
          (s.state.polynomial j).degree)⁻¹ : Rˣ) : R) •
          (v.op.chart.monomial (Finsupp.single (row j) 1) : Bᵐᵒᵖ) ∧
      ∀ i ≠ row j, v'.chart.monomial (Finsupp.single i 1) =
        v.op.chart.monomial (Finsupp.single i 1) := by
  have hunit : IsUnit (h.opTarget.exchangeElement j) := by
    rw [h.exchangeElement_opTarget_of_ne hj, Algebra.smul_def]
    exact (Units.isUnit _ |>.map (algebraMap R Bᵐᵒᵖ)).mul h'.isUnit_exchangeElement.op
  let v' := h.opTarget.mutation j hunit
  have hv := h.opTarget.isMutation_mutation j hunit
  refine ⟨v', hv, ?_, ?_⟩
  · rw [hv.coordinate_eq, h.exchangeElement_opTarget_of_ne hj]
    simp [h'.coordinate_eq]
  · intro i hi
    rw [hv.coordinate_eq_of_ne i hi, h.opTarget_monomial]
    simp [h'.coordinate_eq_of_ne i hi]

/-- Two distinct mutations can be transported to the opposite algebra with the same chart
algebras, since the scalar correction to the second coordinate is a unit. -/
theorem IsMutation.exists_op_second_chartAlgebra
    {v : Seed (CoefficientSystem.trivial R) row u B}
    (h : s.IsMutation k t) {j : K} (hj : j ≠ k) (h' : t.IsMutation j v) :
    ∃ v' : Seed (CoefficientSystem.trivial R) row u Bᵐᵒᵖ,
      h.opTarget.IsMutation j v' ∧
        ∀ S : Set {i : I // i ∉ Set.range row}, v'.chartAlgebra S = (v.chartAlgebra S).op := by
  obtain ⟨v', hv, hnew, hfixed⟩ := h.exists_op_second hj h'
  refine ⟨v', hv, fun S ↦ ?_⟩
  rw [← chartAlgebra_op]
  apply chartAlgebra_eq_of_coordinate_eq_unit_mul
  intro i
  obtain rfl | hi := eq_or_ne i (row j)
  · let e := ((s.state.polynomial k).dilationFactor (s.state.dividedColumn j (row k)) ^
      (s.state.polynomial j).degree)⁻¹
    refine ⟨e, Units.ext ?_⟩
    rw [hnew, Algebra.smul_def]
    rfl
  · exact ⟨1, by simp [hfixed i hi]⟩

end ScalarMutation

end TauCeti.Seed
