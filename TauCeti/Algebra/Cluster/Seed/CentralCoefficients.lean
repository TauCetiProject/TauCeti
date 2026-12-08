/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.CentralCoefficients
public import TauCeti.Algebra.Cluster.BasedChart.CentralCoefficients
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import Mathlib.Data.Fintype.Sum

/-!
# Realizing central frozen coordinates as coefficients

A faithful chart with a frozen summand in the radical of its form can be read over the
Laurent ring in those frozen coordinates whenever that ring acts centrally on the ambient
algebra through the chart. The retained monomials remain independent over the enlarged
coefficient ring. Absorbing the corresponding rows of the exchange data preserves the
exchange element in the common ambient algebra.
-/

public section

namespace TauCeti

open AddMonoidAlgebra

variable {R I J B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [Algebra (LaurentRing R J) B] [IsScalarTower R (LaurentRing R J) B]

local notation "Rz" => LaurentRing R J
local notation "inLeft" => Finsupp.lmapDomain ℤ ℤ (Sum.inl : I → I ⊕ J)

namespace Seed

variable {K : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {row : K ↪ I} {u : Rˣ}
  (s : Seed (CoefficientSystem.trivial R) (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u B)
  (hΛ : ∀ a b, s.form (Finsupp.sumElim 0 b) a = 0)
  (hscalar : ∀ b : J →₀ ℤ,
    algebraMap (LaurentRing R J) B (single b (1 : R)) =
      (s.chart.monomial (Finsupp.sumElim 0 b) : B))

omit [Algebra Rz B] [IsScalarTower R Rz B] in
include hΛ in
private theorem isColumnCompatible_absorbFrozen :
    s.state.absorbFrozen.exchange.matrix.IsColumnCompatible row
      ((s.form.comp inLeft inLeft).toMatrix Finsupp.basisSingleOne) s.weights := by
  refine Matrix.isColumnCompatible_iff.mpr fun k i ↦ ?_
  have h := Matrix.isColumnCompatible_iff.mp s.compatibility k (Sum.inl i)
  rw [← s.formMatrix_def, Fintype.sum_sum_type] at h
  have hz (j : J) : s.formMatrix (Sum.inr j) (Sum.inl i) = 0 := by
    rw [formMatrix_apply, ← Finsupp.sumElim_zero_single]
    exact hΛ _ _
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, Sum.inl.injEq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ExchangeData.absorbFrozen_exchange, ExchangeMatrix.submatrix_matrix, Matrix.submatrix_apply,
    id_eq, LinearMap.BilinForm.toMatrix_apply, Finsupp.coe_basisSingleOne,
    LinearMap.BilinForm.comp_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, formMatrix_apply]

include hΛ hscalar in
/-- Absorb central frozen coordinates into the scalars of a polynomial seed. This retains the
left rows, the original compatibility weights, and the normalized monomials on the left. -/
noncomputable def absorbFrozen :
    Seed (CoefficientSystem.trivial Rz) row (Units.map (algebraMap R Rz).toMonoidHom u) B where
  state := s.state.absorbFrozen
  isNormalized := s.state.absorbFrozen.isNormalized_trivial
  form := s.form.comp inLeft inLeft
  isAlt a := s.isAlt.self_eq_zero (inLeft a)
  weights := s.weights
  compatibility := s.isColumnCompatible_absorbFrozen hΛ
  chart := s.chart.absorbFrozen hΛ hscalar

@[simp]
theorem absorbFrozen_state : (s.absorbFrozen hΛ hscalar).state = s.state.absorbFrozen := (rfl)

@[simp]
theorem absorbFrozen_weights : (s.absorbFrozen hΛ hscalar).weights = s.weights := (rfl)

@[simp]
theorem absorbFrozen_chart_monomial (a : I →₀ ℤ) :
    (s.absorbFrozen hΛ hscalar).chart.monomial a = s.chart.monomial (a.sumElim 0) :=
  s.chart.absorbFrozen_monomial hΛ hscalar a

@[simp]
theorem absorbFrozen_form (a b : I →₀ ℤ) :
    (s.absorbFrozen hΛ hscalar).form a b = s.form (a.sumElim 0) (b.sumElim 0) := by
  simp [absorbFrozen, LinearMap.BilinForm.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.sumElim_eq_add]

/-- Reading a central frozen monomial as a coefficient leaves the ambient exchange element
unchanged. In particular the same directions admit exchange. -/
@[simp]
theorem exchangeElement_absorbFrozen (k : K) :
    (s.absorbFrozen hΛ hscalar).exchangeElement k = s.exchangeElement k := by
  simp only [exchangeElement_def, absorbFrozen_state, absorbFrozen_chart_monomial,
    ExchangeData.degree_absorbFrozen_polynomial, CoefficientSystem.trivial_toScalar,
    MonoidWithZeroHom.id_apply]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [s.state.coeff_absorbFrozen_polynomial k (by simpa using hl),
    s.state.exchangeExponent_eq_sumElim_absorbFrozen k l]
  exact s.chart.single_smul_monomial_sumElim_zero hΛ hscalar _ _ _

/-- Mutation after absorbing central coefficients has the same normalized monomials on the
retained exponent lattice as the original mutation. -/
theorem mutation_absorbFrozen_monomial [DecidableEq K] (k : K)
    (hE : IsUnit (s.exchangeElement k)) (a : I →₀ ℤ) :
    ((s.absorbFrozen hΛ hscalar).mutation k
      (by simpa only [exchangeElement_absorbFrozen] using hE)).chart.monomial a =
      (s.mutation k hE).chart.monomial (a.sumElim 0) := by
  have he : (a.sumElim (0 : J →₀ ℤ)).erase (Sum.inl (row k)) = (a.erase (row k)).sumElim 0 := by
    ext i
    cases i <;> simp [Finsupp.erase_apply]
  have hform :
      s.form (s.state.exchangeExponent k 0) ((a.erase (row k)).sumElim 0) =
        (s.absorbFrozen hΛ hscalar).form
          (s.state.absorbFrozen.exchangeExponent k 0) (a.erase (row k)) := by
    rw [s.state.exchangeExponent_eq_sumElim_absorbFrozen k 0, Finsupp.sumElim_eq_add,
      map_add, LinearMap.add_apply]
    have hz (b : J →₀ ℤ) :
        s.form (Finsupp.mapDomain Sum.inr b) ((a.erase (row k)).sumElim 0) = 0 := by
      simpa [Finsupp.sumElim_eq_add] using hΛ ((a.erase (row k)).sumElim 0) b
    rw [hz, add_zero]
    simp [Finsupp.sumElim_eq_add]
  have hu (z : ℤ) :
      Units.map (algebraMap Rz B).toMonoidHom ((Units.map (algebraMap R Rz).toMonoidHom u) ^ z) =
        Units.map (algebraMap R B).toMonoidHom (u ^ z) := by
    rw [← map_zpow]
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply R Rz B (↑(u ^ z) : R)).symm
  have hex : ∀ h : IsUnit ((s.absorbFrozen hΛ hscalar).exchangeElement k), h.unit = hE.unit := by
    intro h
    apply Units.ext
    rw [IsUnit.unit_spec, IsUnit.unit_spec, exchangeElement_absorbFrozen]
  rw [mutation_chart_monomial, mutation_chart_monomial, absorbFrozen_state,
    Function.Embedding.trans_apply, Function.Embedding.inl_apply, Finsupp.sumElim_inl,
    he, hform, absorbFrozen_chart_monomial, hex]
  exact congrArg (fun w : Bˣ ↦
    w * hE.unit ^ a (row k) * s.chart.monomial ((a.erase (row k)).sumElim 0)) (hu _)

end Seed

end TauCeti
