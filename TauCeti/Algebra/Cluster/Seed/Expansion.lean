/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Expansion
public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange

/-!
# Laurent expansions in seed charts

Elements of a seed chart with selected frozen inverses have unique finite representatives in
its based quantum torus. The coefficient support detects exactly which frozen coordinates
must be inverted. The representative of a one-step replacement is the exchange sum.
For an element supported away from a mutation direction, the old and new representatives
have the same normalized monomial coefficients.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I K B C : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- The Laurent representative of an element of a seed chart with selected frozen inverses. -/
noncomputable def laurentExpansion (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.chartAlgebra S →ₐ[R] QuantumTorus R (I →₀ ℤ) u s.form :=
  s.chart.laurentExpansion.toAlgHom.comp (Subalgebra.inclusion (s.chartAlgebra_le_range S))

/-- Evaluating a Laurent expansion gives back the underlying chart element. -/
@[simp]
theorem eval_laurentExpansion (s : Seed c row u B)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    s.chart.eval (s.laurentExpansion S x) = (x : B) :=
  s.chart.eval_laurentExpansion (Subalgebra.inclusion (s.chartAlgebra_le_range S) x)

/-- A polynomial is the Laurent representative of a chart element exactly when it
evaluates to that element. -/
theorem laurentExpansion_eq_iff (s : Seed c row u B)
    {S : Set {i : I // i ∉ Set.range row}} {x : s.chartAlgebra S}
    {p : QuantumTorus R (I →₀ ℤ) u s.form} :
    s.laurentExpansion S x = p ↔ s.chart.eval p = (x : B) := by
  rw [← s.chart.eval_inj, s.eval_laurentExpansion, eq_comm]

/-- Evaluation lands in the chosen seed chart exactly when every supported exponent is
nonnegative at the frozen coordinates kept polynomial. -/
theorem eval_mem_chartAlgebra_iff (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (p : QuantumTorus R (I →₀ ℤ) u s.form) :
    s.chart.eval p ∈ s.chartAlgebra S ↔
      ↑((QuantumTorus.basis u s.form).repr p).support ⊆
        (chartExponents row S : Set (I →₀ ℤ)) := by
  rw [s.chartAlgebra_eq_subalgebra, s.chart.eval_mem_subalgebra_iff]

/-- The coefficient families obtained from the chosen seed chart are exactly those with
allowed exponents. -/
theorem mem_range_laurentExpansion_iff (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {p : QuantumTorus R (I →₀ ℤ) u s.form} :
    p ∈ (s.laurentExpansion S).range ↔
      ↑((QuantumTorus.basis u s.form).repr p).support ⊆
        (chartExponents row S : Set (I →₀ ℤ)) := by
  rw [← s.eval_mem_chartAlgebra_iff, AlgHom.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ (s.laurentExpansion_eq_iff.mp h).symm ▸ x.property,
    fun hp ↦ ⟨⟨s.chart.eval p, hp⟩, s.laurentExpansion_eq_iff.mpr rfl⟩⟩

/-- Expansion commutes with the inclusion for a larger set of inverted frozen coordinates. -/
@[simp]
theorem laurentExpansion_inclusion (s : Seed c row u B)
    {S T : Set {i : I // i ∉ Set.range row}} (hST : S ⊆ T) (x : s.chartAlgebra S) :
    s.laurentExpansion T (Subalgebra.inclusion (s.chartAlgebra_mono hST) x) =
      s.laurentExpansion S x :=
  s.laurentExpansion_eq_iff.mpr (s.eval_laurentExpansion x)

/-- An injective ambient algebra map preserves each coefficient of the Laurent expansion. -/
@[simp]
theorem repr_laurentExpansion_map (s : Seed c row u B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (QuantumTorus.basis u (s.map f hf).form).repr
        ((s.map f hf).laurentExpansion S ⟨f x, by
          rw [s.chartAlgebra_map S f hf]
          exact ⟨x, x.property, rfl⟩⟩) =
      (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x) := by
  let p := (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x)
  apply (QuantumTorus.basis u (s.map f hf).form).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, (s.map f hf).laurentExpansion_eq_iff]
  calc
    (s.map f hf).chart.eval ((QuantumTorus.basis u (s.map f hf).form).repr.symm p) =
        f (s.chart.eval ((QuantumTorus.basis u s.form).repr.symm p)) := by
      simp only [BasedChart.eval_repr_symm, ← Finsupp.linearCombination_apply,
        s.map_monomial, Units.coe_map, AlgHom.coe_toMonoidHom]
      exact (Finsupp.apply_linearCombination R f.toLinearMap _ _).symm
    _ = f x := by simp only [p, LinearEquiv.symm_apply_apply, s.eval_laurentExpansion]

/-- In its own chart, a normalized monomial is represented by the same formal monomial. -/
@[simp]
theorem laurentExpansion_monomial (s : Seed c row u B)
    {S : Set {i : I // i ∉ Set.range row}} (a : I →₀ ℤ)
    (ha : (s.chart.monomial a : B) ∈ s.chartAlgebra S) :
    s.laurentExpansion S ⟨s.chart.monomial a, ha⟩ = QuantumTorus.monomial u s.form a :=
  s.laurentExpansion_eq_iff.mpr (s.chart.eval_monomial a)

/-- The finite Laurent representative of an exchange element is its polynomial exchange sum. -/
theorem laurentExpansion_exchangeElement (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (k : K) :
    s.laurentExpansion S ⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra S k⟩ =
      ∑ l ∈ Finset.range ((s.state.polynomial k).degree + 1),
        c.toScalar ((s.state.polynomial k).coeff l) •
          QuantumTorus.monomial u s.form (s.state.exchangeExponent k l) :=
  s.laurentExpansion_eq_iff.mpr (s.exchangeElement_eq_eval k).symm

variable [DecidableEq K] {s t : Seed c row u B} {k : K}

/-- A Laurent expansion supported off the mutated coordinate is valid in the adjacent chart
with the same coefficients and the same selection of frozen inverses. -/
theorem IsMutation.exists_repr_laurentExpansion_eq_of_support (h : s.IsMutation k t)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S)
    (hoff : ∀ a ∈ ((QuantumTorus.basis u s.form).repr (s.laurentExpansion S x)).support,
      a (row k) = 0) :
    ∃ hx : (x : B) ∈ t.chartAlgebra S,
      (QuantumTorus.basis u t.form).repr (t.laurentExpansion S ⟨x, hx⟩) =
        (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x) := by
  let p := (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x)
  let q := (QuantumTorus.basis u t.form).repr.symm p
  have he : t.chart.eval q = (x : B) := by
    have hc := s.chart.eval_repr_symm_eq_of_eqOn t.chart p
      (fun a ha ↦ (h.monomial_eq_of_apply_eq_zero (hoff a ha)).symm)
    simpa only [p, q, LinearEquiv.symm_apply_apply, s.eval_laurentExpansion] using hc.symm
  have hx : (x : B) ∈ t.chartAlgebra S := by
    rw [← he, t.eval_mem_chartAlgebra_iff]
    simpa only [q, LinearEquiv.apply_symm_apply, p, ← s.eval_mem_chartAlgebra_iff,
      s.eval_laurentExpansion] using x.property
  refine ⟨hx, ?_⟩
  have hq : t.laurentExpansion S ⟨x, hx⟩ = q := t.laurentExpansion_eq_iff.mpr he
  rw [hq]
  exact (QuantumTorus.basis u t.form).repr.apply_symm_apply p

end TauCeti.Seed
