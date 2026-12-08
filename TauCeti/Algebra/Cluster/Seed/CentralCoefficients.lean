/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeData.CentralCoefficients
public import TauCeti.Algebra.Cluster.BasedChart.CentralCoefficients
public import TauCeti.Algebra.Cluster.Seed.Exchange

/-!
# Absorbing central frozen coordinates into a seed

`Seed.absorbFrozen` combines the reduced exchange data, restricted form and absorbed
chart from `BasedChart.absorbFrozen` into a seed over the Laurent ring of the frozen
coordinates. The exchange element is unchanged in the common ambient algebra
(`Seed.exchangeElement_absorbFrozen`). After one mutation the normalized chart monomials
and the forms agree on the retained exponent lattice (`Seed.mutation_absorbFrozen_chart_monomial`
and `Seed.mutation_absorbFrozen_form`).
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
  {row : K ↪ I} {u : Rˣ} {C : Type*} [CommMonoidWithZero C] {c : CoefficientSystem C R}
  (s : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u B)

section Mutation

variable [DecidableEq K]

omit [Algebra Rz B] [IsScalarTower R Rz B] in
/-- A frozen exponent in the radical of the seed form remains there after mutation. -/
theorem mutation_form_zero_sumElim_eq_zero
    (k : K) (hE : IsUnit (s.exchangeElement k)) (b : J →₀ ℤ)
    (hΛ : ∀ a, s.form (Finsupp.sumElim 0 b) a = 0) (a : I ⊕ J →₀ ℤ) :
    (s.mutation k hE).form (Finsupp.sumElim 0 b) a = 0 :=
  s.mutation_form_eq_zero_of_radical k hE (by simp) hΛ a

omit [IsScalarTower R Rz B] in
/-- The same Laurent scalar action realizes the frozen monomials after mutation. -/
theorem algebraMap_single_eq_mutation_chart_monomial
    (k : K) (hE : IsUnit (s.exchangeElement k)) (b : J →₀ ℤ)
    (hscalar : algebraMap Rz B (single b (1 : R)) =
      (s.chart.monomial (Finsupp.sumElim 0 b) : B)) :
    algebraMap Rz B (single b (1 : R)) =
      ((s.mutation k hE).chart.monomial (Finsupp.sumElim 0 b) : B) := by
  rw [s.mutation_chart_monomial_of_apply_eq_zero k hE (by simp), hscalar]

end Mutation

variable
  (hΛ : ∀ a b, s.form (Finsupp.sumElim 0 b) a = 0)
  (hscalar : ∀ b : J →₀ ℤ,
    algebraMap (LaurentRing R J) B (single b (1 : R)) =
      (s.chart.monomial (Finsupp.sumElim 0 b) : B))

omit [Algebra Rz B] [IsScalarTower R Rz B] in
include hΛ in
private theorem form_sumElim (a b : I →₀ ℤ) (x y : J →₀ ℤ) :
    s.form (a.sumElim x) (b.sumElim y) = s.form (a.sumElim 0) (b.sumElim 0) := by
  have hleft (v : I ⊕ J →₀ ℤ) (z : J →₀ ℤ) :
      s.form (Finsupp.mapDomain Sum.inr z) v = 0 := by
    simpa [Finsupp.sumElim_eq_add] using hΛ v z
  have hright (v : I ⊕ J →₀ ℤ) (z : J →₀ ℤ) :
      s.form v (Finsupp.mapDomain Sum.inr z) = 0 := by
    rw [← s.isAlt.neg_eq, hleft, neg_zero]
  simp [Finsupp.sumElim_eq_add, map_add, hleft, hright]

omit [Algebra Rz B] [IsScalarTower R Rz B] in
include hΛ in
private theorem isColumnCompatible_absorbFrozen :
    (s.state.map c.toScalar).absorbFrozen.exchange.matrix.IsColumnCompatible row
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
  simp [formMatrix_apply, LinearMap.BilinForm.toMatrix_apply, Finsupp.coe_basisSingleOne,
    LinearMap.BilinForm.comp_apply]

include hΛ hscalar in
/-- Map the exchange coefficients to scalars and absorb central frozen coordinates into the
Laurent coefficient ring. This retains the left rows, the compatibility weights, and the
normalized monomials on the left. -/
noncomputable def absorbFrozen :
    Seed (CoefficientSystem.trivial Rz) row (Units.map (algebraMap R Rz).toMonoidHom u) B where
  state := (s.state.map c.toScalar).absorbFrozen
  isNormalized := ((s.state.map c.toScalar).absorbFrozen).isNormalized_trivial
  form := s.form.comp inLeft inLeft
  isAlt a := s.isAlt.self_eq_zero (inLeft a)
  weights := s.weights
  compatibility := s.isColumnCompatible_absorbFrozen hΛ
  chart := s.chart.absorbFrozen hΛ hscalar

@[simp]
theorem absorbFrozen_state :
    (s.absorbFrozen hΛ hscalar).state = (s.state.map c.toScalar).absorbFrozen := (rfl)

@[simp]
theorem absorbFrozen_weights : (s.absorbFrozen hΛ hscalar).weights = s.weights := (rfl)

@[simp]
theorem absorbFrozen_chart_monomial (a : I →₀ ℤ) :
    (s.absorbFrozen hΛ hscalar).chart.monomial a = s.chart.monomial (a.sumElim 0) :=
  s.chart.absorbFrozen_monomial hΛ hscalar a

@[simp]
theorem absorbFrozen_form (a b : I →₀ ℤ) :
    (s.absorbFrozen hΛ hscalar).form a b = s.form (a.sumElim 0) (b.sumElim 0) := by
  simp [absorbFrozen, LinearMap.BilinForm.comp_apply, Finsupp.sumElim_eq_add]

/-- Reading a central frozen monomial as a coefficient leaves the ambient exchange element
unchanged. In particular the same directions admit exchange. -/
@[simp]
theorem exchangeElement_absorbFrozen (k : K) :
    (s.absorbFrozen hΛ hscalar).exchangeElement k = s.exchangeElement k := by
  simp only [exchangeElement_def, absorbFrozen_state, absorbFrozen_chart_monomial,
    ExchangeData.degree_absorbFrozen_polynomial, ExchangeData.map_polynomial,
    ExchangePolynomial.degree_map, CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(s.state.map c.toScalar).coeff_absorbFrozen_polynomial k l,
    ← s.state.exchangeExponent_map c.toScalar k l,
    (s.state.map c.toScalar).exchangeExponent_eq_sumElim_absorbFrozen k l]
  simpa using s.chart.single_smul_monomial_sumElim_zero _ _ _ (hΛ _ _) (hscalar _)

/-- Restricting the mutated form to retained exponents gives the form of the mutation after
absorbing the frozen coordinates. -/
theorem mutation_absorbFrozen_form [DecidableEq K] (k : K)
    (hE : IsUnit (s.exchangeElement k)) (a b : I →₀ ℤ) :
    ((s.absorbFrozen hΛ hscalar).mutation k
      (by simpa only [exchangeElement_absorbFrozen] using hE)).form a b =
      (s.mutation k hE).form (a.sumElim 0) (b.sumElim 0) := by
  let d := s.state.map c.toScalar
  have hexp : s.state.exchangeExponent k 0 = (d.absorbFrozen.exchangeExponent k 0).sumElim
      ((d.polynomial k).degree • (d.frozenDividedColumn k)⁻) := by
    simpa [d] using d.exchangeExponent_eq_sumElim_absorbFrozen k 0
  have h (x : I →₀ ℤ) :
      (x.sumElim (0 : J →₀ ℤ)).erase (Sum.inl (row k)) +
          x (row k) • s.state.exchangeExponent k 0 =
        (x.erase (row k) + x (row k) • d.absorbFrozen.exchangeExponent k 0).sumElim
          (x (row k) • ((d.polynomial k).degree • (d.frozenDividedColumn k)⁻)) := by
    ext i
    cases i <;> simp [hexp, Finsupp.erase_apply]
  rw [mutation_form_apply, mutation_form_apply]
  simp only [Function.Embedding.trans_apply, Function.Embedding.inl_apply, Finsupp.sumElim_inl]
  rw [h, h, s.form_sumElim hΛ, absorbFrozen_form, absorbFrozen_state]

/-- Mutation after absorbing central coefficients has the same normalized monomials on the
retained exponent lattice as the original mutation. -/
theorem mutation_absorbFrozen_chart_monomial [DecidableEq K] (k : K)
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
          ((s.state.map c.toScalar).absorbFrozen.exchangeExponent k 0) (a.erase (row k)) := by
    rw [← s.state.exchangeExponent_map c.toScalar k 0,
      (s.state.map c.toScalar).exchangeExponent_eq_sumElim_absorbFrozen k 0,
      s.form_sumElim hΛ, absorbFrozen_form]
  have hex : ∀ h : IsUnit ((s.absorbFrozen hΛ hscalar).exchangeElement k), h.unit = hE.unit := by
    intro h
    apply Units.ext
    rw [IsUnit.unit_spec, IsUnit.unit_spec, exchangeElement_absorbFrozen]
  rw [mutation_chart_monomial, mutation_chart_monomial, absorbFrozen_state,
    Function.Embedding.trans_apply, Function.Embedding.inl_apply, Finsupp.sumElim_inl,
    he, hform, absorbFrozen_chart_monomial, hex]
  congr 2
  refine Units.ext ?_
  simp only [← map_zpow, Units.coe_map]
  exact (IsScalarTower.algebraMap_apply R Rz B _).symm

end Seed

end TauCeti
