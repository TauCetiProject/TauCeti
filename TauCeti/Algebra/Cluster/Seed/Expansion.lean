/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Expansion
public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra

/-!
# Laurent expansions in seed charts

Elements of a seed chart with selected frozen inverses have unique finite representatives in
its based quantum torus. The coefficient support detects exactly which frozen coordinates
must be inverted. The representative of a one-step replacement is the exchange sum.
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
    s.chart.eval (s.laurentExpansion S x) = (x : B) := by
  rw [laurentExpansion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    s.chart.eval_laurentExpansion, Subalgebra.coe_inclusion]

/-- A polynomial is the Laurent representative of a chart element exactly when it
evaluates to that element. -/
theorem laurentExpansion_eq_iff (s : Seed c row u B)
    {S : Set {i : I // i ∉ Set.range row}} {x : s.chartAlgebra S}
    {p : QuantumTorus R (I →₀ ℤ) u s.form} :
    s.laurentExpansion S x = p ↔ s.chart.eval p = (x : B) := by
  simpa only [laurentExpansion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    Subalgebra.coe_inclusion] using
    s.chart.laurentExpansion_eq_iff (x := Subalgebra.inclusion (s.chartAlgebra_le_range S) x)

/-- Expanding the evaluation of a polynomial in the selected chart recovers the polynomial. -/
@[simp]
theorem laurentExpansion_eval (s : Seed c row u B)
    {S : Set {i : I // i ∉ Set.range row}} (p : QuantumTorus R (I →₀ ℤ) u s.form)
    (hp : s.chart.eval p ∈ s.chartAlgebra S) :
    s.laurentExpansion S ⟨s.chart.eval p, hp⟩ = p :=
  s.laurentExpansion_eq_iff.mpr rfl

/-- The coefficient families obtained from the chosen seed chart are exactly those with
allowed exponents. -/
theorem mem_range_laurentExpansion_iff (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {p : QuantumTorus R (I →₀ ℤ) u s.form} :
    p ∈ (s.laurentExpansion S).range ↔
      ↑((QuantumTorus.basis u s.form).repr p).support ⊆
        (chartExponents row S : Set (I →₀ ℤ)) := by
  rw [← s.eval_mem_chartAlgebra_iff, AlgHom.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ (s.laurentExpansion_eq_iff.mp h).symm ▸ x.property,
    fun hp ↦ ⟨⟨s.chart.eval p, hp⟩, s.laurentExpansion_eval p hp⟩⟩

/-- Expansion commutes with the inclusion for a larger set of inverted frozen coordinates. -/
@[simp]
theorem laurentExpansion_inclusion (s : Seed c row u B)
    {S T : Set {i : I // i ∉ Set.range row}} (hST : S ⊆ T) (x : s.chartAlgebra S) :
    s.laurentExpansion T (Subalgebra.inclusion (s.chartAlgebra_mono hST) x) =
      s.laurentExpansion S x := by
  rw [s.laurentExpansion_eq_iff, Subalgebra.coe_inclusion, s.eval_laurentExpansion]

/-- An injective ambient algebra map preserves the Laurent polynomial after identifying the
quantum tori by the equality of the seed forms. -/
@[simp]
theorem laurentExpansion_map (s : Seed c row u B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (s.map_form f hf ▸ (s.map f hf).laurentExpansion S ⟨f x, by
      rw [s.chartAlgebra_map S f hf]
      exact ⟨x, x.property, rfl⟩⟩ : QuantumTorus R (I →₀ ℤ) u s.form) =
      s.laurentExpansion S x := by
  have transport {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (M : BasedChart u Λ C)
      (hΛ : Λ = s.form) (hM : HEq M (s.chart.map f hf)) (y : M.eval.range) (hy : (y : C) = f x) :
      (hΛ ▸ M.laurentExpansion y : QuantumTorus R (I →₀ ℤ) u s.form) =
        s.laurentExpansion S x := by
    subst Λ
    have hchart := eq_of_heq hM
    subst M
    rw [laurentExpansion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    exact (congrArg (s.chart.map f hf).laurentExpansion (Subtype.ext hy)).trans
      (s.chart.laurentExpansion_map f hf (Subalgebra.inclusion (s.chartAlgebra_le_range S) x))
  rw [laurentExpansion, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact transport _ (s.map_form f hf) (s.map_chart f hf) _ (Subalgebra.coe_inclusion _ _)

/-- An injective ambient algebra map preserves each coefficient of the Laurent expansion. -/
@[simp]
theorem repr_laurentExpansion_map (s : Seed c row u B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (QuantumTorus.basis u (s.map f hf).form).repr
        ((s.map f hf).laurentExpansion S ⟨f x, by
          rw [s.chartAlgebra_map S f hf]
          exact ⟨x, x.property, rfl⟩⟩) =
      (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x) := by
  have repr_transport {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (hΛ : Λ = s.form)
      (p : QuantumTorus R (I →₀ ℤ) u Λ) :
      (QuantumTorus.basis u Λ).repr p =
        (QuantumTorus.basis u s.form).repr (hΛ ▸ p) := by
    subst Λ
    rfl
  rw [repr_transport (s.map_form f hf), s.laurentExpansion_map]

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

end TauCeti.Seed
