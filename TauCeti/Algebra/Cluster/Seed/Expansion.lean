/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Expansion
public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Laurent.Chart
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial

/-!
# Laurent expansions in seed charts

Elements of a seed chart with selected frozen inverses have unique finite representatives in
its based quantum torus. The coefficient support detects exactly which frozen coordinates
must be inverted. The representative of a one-step replacement is the exchange sum.

At parameter one, `laurentChartExpansion` takes values in the ordinary Laurent ring.
A Laurent polynomial evaluates into the chart exactly when every supported monomial has
nonnegative exponents outside the mutable variables and the selected frozen variables.
`specializeChart` transports elements of a chart algebra along a coefficient ring homomorphism,
compatibly with composition of coefficient maps.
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

/-- The Laurent representative determines the chart element. -/
theorem laurentExpansion_injective (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    Function.Injective (s.laurentExpansion S) := by
  rw [laurentExpansion, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
  exact s.chart.laurentExpansion.injective.comp
    (Subalgebra.inclusion_injective (s.chartAlgebra_le_range S))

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
theorem laurentExpansion_map (s : Seed c row u B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (s.map f hf).laurentExpansion S ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      (s.map_form f hf).symm ▸ s.laurentExpansion S x := by
  rw [laurentExpansion_eq_iff, s.eval_map, s.eval_laurentExpansion]

/-- An injective ambient algebra map preserves each coefficient of the Laurent expansion. -/
@[simp]
theorem repr_laurentExpansion_map (s : Seed c row u B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (QuantumTorus.basis u (s.map f hf).form).repr
        ((s.map f hf).laurentExpansion S ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩) =
      (QuantumTorus.basis u s.form).repr (s.laurentExpansion S x) := by
  rw [s.laurentExpansion_map]
  have repr_transport {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} (hΛ : s.form = Λ)
      (p : QuantumTorus R (I →₀ ℤ) u s.form) :
      (QuantumTorus.basis u Λ).repr (hΛ ▸ p) = (QuantumTorus.basis u s.form).repr p := by
    cases hΛ
    rfl
  exact repr_transport (s.map_form f hf).symm _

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

section Classical

open LaurentRing

variable (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})

/-- The unique finite Laurent expansion in a chart at parameter one. -/
noncomputable def laurentChartExpansion : s.chartAlgebra S →ₐ[R] LaurentRing R I :=
  (QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _)).toAlgHom.comp
    (s.laurentExpansion S)

/-- Evaluating the Laurent expansion recovers the original chart element. -/
@[simp]
theorem laurentChart_laurentChartExpansion (x : s.chartAlgebra S) :
    s.laurentChart (s.laurentChartExpansion S x) = (x : B) := by
  rw [s.laurentChart_eq_eval_comp]
  simp [laurentChartExpansion]

/-- The classical expansion is characterized by its value in the chart. -/
theorem laurentChartExpansion_eq_iff {x : s.chartAlgebra S} {p : LaurentRing R I} :
    s.laurentChartExpansion S x = p ↔ s.laurentChart p = (x : B) := by
  rw [← s.laurentChart_laurentChartExpansion S x, s.laurentChart_injective.eq_iff, eq_comm]

/-- The Laurent chart expansion map is injective. -/
theorem laurentChartExpansion_injective : Function.Injective (s.laurentChartExpansion S) :=
  (QuantumTorus.untwistedEquiv (1 : Rˣ) s.form (fun _ _ ↦ one_zpow _)).injective.comp
    (s.laurentExpansion_injective S)

/-- Expanding the evaluation of a Laurent polynomial recovers that polynomial. -/
@[simp]
theorem laurentChartExpansion_laurentChart {p : LaurentRing R I}
    (hp : s.laurentChart p ∈ s.chartAlgebra S) :
    s.laurentChartExpansion S ⟨s.laurentChart p, hp⟩ = p :=
  (s.laurentChartExpansion_eq_iff S).2 rfl

/-- Evaluation lands in the selected chart exactly when every supported exponent is allowed. -/
theorem laurentChart_mem_chartAlgebra_iff_support (p : LaurentRing R I) :
    s.laurentChart p ∈ s.chartAlgebra S ↔
      ↑p.coeff.support ⊆ (chartExponents row S : Set (I →₀ ℤ)) := by
  rw [s.laurentChart_eq_eval_comp, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, s.eval_mem_chartAlgebra_iff]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    ← QuantumTorus.coeff_untwistedEquiv (u := (1 : Rˣ)) (Λ := s.form) (fun _ _ ↦ one_zpow _),
    AlgEquiv.apply_symm_apply]

/-- The range of classical chart expansion consists of the Laurent polynomials supported on the
allowed chart exponents. -/
theorem mem_range_laurentChartExpansion_iff {p : LaurentRing R I} :
    p ∈ (s.laurentChartExpansion S).range ↔
      ↑p.coeff.support ⊆ (chartExponents row S : Set (I →₀ ℤ)) := by
  rw [← s.laurentChart_mem_chartAlgebra_iff_support S, AlgHom.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ((s.laurentChartExpansion_eq_iff S).1 h).symm ▸ x.property,
    fun hp ↦ ⟨⟨s.laurentChart p, hp⟩, s.laurentChartExpansion_laurentChart S hp⟩⟩

/-- Classical chart membership permits negative exponents at mutable coordinates and at
the selected frozen coordinates. -/
theorem laurentChart_mem_chartAlgebra_iff (p : LaurentRing R I) :
    s.laurentChart p ∈ s.chartAlgebra S ↔
      p ∈ partiallyLaurent R (Set.range row ∪ Subtype.val '' S) := by
  rw [s.laurentChart_mem_chartAlgebra_iff_support S, mem_partiallyLaurent_iff]
  refine forall₂_congr fun m _ ↦ (mem_chartExponents S (a := m)).trans ?_
  constructor
  · intro h j hj
    exact h j (fun hr ↦ hj (Or.inl hr)) fun hjS ↦ hj (Or.inr ⟨_, hjS, rfl⟩)
  · intro h j hj hjS
    apply h j
    rintro (hr | ⟨j', hj', rfl⟩)
    · exact hj hr
    · exact hjS hj'

/-- The classical expansion belongs to the partial Laurent ring of the selected chart. -/
theorem laurentChartExpansion_mem_partiallyLaurent (x : s.chartAlgebra S) :
    s.laurentChartExpansion S x ∈ partiallyLaurent R (Set.range row ∪ Subtype.val '' S) :=
  (s.laurentChart_mem_chartAlgebra_iff S _).mp
    (s.laurentChart_laurentChartExpansion S x ▸ x.property)

/-- The classical expansion of a chart-admitted based monomial is the corresponding
Laurent basis monomial. -/
@[simp]
theorem laurentChartExpansion_monomial (a : I →₀ ℤ)
    (ha : (s.chart.monomial a : B) ∈ s.chartAlgebra S) :
    s.laurentChartExpansion S ⟨_, ha⟩ = AddMonoidAlgebra.single a 1 :=
  (s.laurentChartExpansion_eq_iff S).2 (by simp)

/-- The classical expansion of an initial coordinate is the corresponding Laurent variable. -/
@[simp high]
theorem laurentChartExpansion_coordinate (i : I) :
    s.laurentChartExpansion S
      ⟨(s.chart.monomial (Finsupp.single i 1) : B), s.coordinate_mem_chartAlgebra S i⟩ =
      LaurentRing.X i := by
  rw [LaurentRing.X_def, laurentChartExpansion_monomial]

/-- Expansion sends an admitted inverse coordinate to the inverse Laurent variable. -/
@[simp]
theorem laurentChartExpansion_inv_coordinate (i : I)
    (hi : (↑((s.chart.monomial (Finsupp.single i 1))⁻¹) : B) ∈ s.chartAlgebra S) :
    s.laurentChartExpansion S ⟨_, hi⟩ = (↑((unitX (R := R) i)⁻¹) : LaurentRing R I) :=
  (s.laurentChartExpansion_eq_iff S).2 (s.laurentChart_inv_unitX i)

/-- Expansion commutes with the inclusion for a larger set of inverted frozen coordinates. -/
@[simp]
theorem laurentChartExpansion_inclusion {T : Set {i : I // i ∉ Set.range row}}
    (hST : S ⊆ T) (x : s.chartAlgebra S) :
    s.laurentChartExpansion T (Subalgebra.inclusion (s.chartAlgebra_mono hST) x) =
      s.laurentChartExpansion S x :=
  (s.laurentChartExpansion_eq_iff T).2 (s.laurentChart_laurentChartExpansion S x)

/-- Injective ambient transport preserves the classical Laurent representative. -/
theorem laurentChartExpansion_map (f : B →ₐ[R] C) (hf : Function.Injective f)
    {S : Set {i : I // i ∉ Set.range row}} (x : s.chartAlgebra S) :
    (s.map f hf).laurentChartExpansion S ⟨f x, s.map_mem_chartAlgebra f hf x.property⟩ =
      s.laurentChartExpansion S x := by
  have hchart : (s.map f hf).laurentChart = f.comp s.laurentChart :=
    LaurentRing.algHom_ext fun i ↦ by
      rw [laurentChart_X, AlgHom.comp_apply, laurentChart_X, map_monomial, Units.coe_map,
        AlgHom.coe_toMonoidHom]
  rw [laurentChartExpansion_eq_iff, hchart, AlgHom.comp_apply, laurentChart_laurentChartExpansion]

/-- An exchange element expands to the formal exchange numerator divided by the old variable. -/
theorem laurentChartExpansion_exchangeElement (k : K) :
    s.laurentChartExpansion S ⟨s.exchangeElement k, s.exchangeElement_mem_chartAlgebra S k⟩ =
      rename Subtype.val (s.state.exchangeNumerator c k) * ↑((unitX (R := R) (row k))⁻¹) :=
  (s.laurentChartExpansion_eq_iff S).2 (s.exchangeElement_eq_laurentChart k).symm

end Classical

section SpecializeChart

open LaurentRing

variable {𝕂' R' D : Type*} [CommMonoidWithZero 𝕂'] [CommSemiring R'] [Semiring D] [Algebra R' D]
  {c' : CoefficientSystem 𝕂' R'}

/-- Specialize elements of `s.chartAlgebra S` along a coefficient ring homomorphism `ψ : R →+* R'`
by expanding in the initial Laurent chart of `s`, mapping coefficients along `ψ`, and evaluating in
the initial Laurent chart of `t`. -/
noncomputable def specializeChart (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) : s.chartAlgebra S →+* D :=
  (t.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
    (s.laurentChartExpansion S).toRingHom

/-- Unfolding `specializeChart`. -/
theorem specializeChart_apply (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) (x : s.chartAlgebra S) :
    specializeChart ψ s t S x =
      t.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (s.laurentChartExpansion S x)) :=
  (rfl)

/-- `specializeChart` acts on ground scalars via `ψ`. -/
@[simp]
theorem specializeChart_algebraMap (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) (r : R) :
    specializeChart ψ s t S (algebraMap R (s.chartAlgebra S) r) = algebraMap R' D (ψ r) := by
  rw [specializeChart_apply, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]

/-- `specializeChart` sends an initial coordinate of `s` to the corresponding initial coordinate
of `t`. -/
@[simp]
theorem specializeChart_coordinate (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) (i : I) :
    specializeChart ψ s t S
        ⟨(s.chart.monomial (Finsupp.single i 1) : B), s.coordinate_mem_chartAlgebra S i⟩ =
      (t.chart.monomial (Finsupp.single i 1) : D) := by
  rw [specializeChart_apply, laurentChartExpansion_coordinate, mapRingHom_X, laurentChart_X]

/-- `specializeChart` sends an admitted inverse initial coordinate of `s` to the inverse of the
corresponding initial coordinate of `t`. -/
@[simp]
theorem specializeChart_inv_coordinate (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) (i : I)
    (hi : (↑((s.chart.monomial (Finsupp.single i 1))⁻¹) : B) ∈ s.chartAlgebra S) :
    specializeChart ψ s t S ⟨_, hi⟩ =
      (((t.chart.monomial (Finsupp.single i 1))⁻¹ : Dˣ) : D) := by
  rw [specializeChart_apply, laurentChartExpansion_inv_coordinate]
  simpa only [LaurentRing.val_inv_unitX, AddMonoidAlgebra.mapRingHom_single, map_one] using
    t.laurentChart_inv_unitX i

/-- `specializeChart` maps `s.chartAlgebra S` into `t.chartAlgebra S`. -/
theorem specializeChart_mem_chartAlgebra (ψ : R →+* R') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (S : Set {i : I // i ∉ Set.range row}) (x : s.chartAlgebra S) :
    specializeChart ψ s t S x ∈ t.chartAlgebra S := by
  rw [specializeChart_apply, t.laurentChart_mem_chartAlgebra_iff S]
  exact mapRingHom_mem_partiallyLaurent ψ (s.laurentChartExpansion_mem_partiallyLaurent S x)

/-- Expanding the image under `specializeChart` in the chart of `t` commutes with applying
`AddMonoidAlgebra.mapRingHom ψ`. -/
@[simp]
theorem laurentChartExpansion_specializeChart (ψ : R →+* R') (s : Seed c row 1 B)
    (t : Seed c' row 1 D) (S : Set {i : I // i ∉ Set.range row}) (x : s.chartAlgebra S) :
    t.laurentChartExpansion S
        ⟨specializeChart ψ s t S x, specializeChart_mem_chartAlgebra ψ s t S x⟩ =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (s.laurentChartExpansion S x) :=
  (t.laurentChartExpansion_eq_iff S).2 (specializeChart_apply ψ s t S x).symm

/-- Specializing along `ψ` and then along `χ` is specializing along `χ.comp ψ`. -/
theorem specializeChart_specializeChart {𝕂'' R'' D' : Type*} [CommMonoidWithZero 𝕂'']
    [CommSemiring R''] [Semiring D'] [Algebra R'' D'] {c'' : CoefficientSystem 𝕂'' R''}
    (ψ : R →+* R') (χ : R' →+* R'') (s : Seed c row 1 B) (t : Seed c' row 1 D)
    (u : Seed c'' row 1 D') (S : Set {i : I // i ∉ Set.range row}) (x : s.chartAlgebra S) :
    specializeChart χ t u S
        ⟨specializeChart ψ s t S x, specializeChart_mem_chartAlgebra ψ s t S x⟩ =
      specializeChart (χ.comp ψ) s u S x := by
  rw [specializeChart_apply, laurentChartExpansion_specializeChart, specializeChart_apply,
    AddMonoidAlgebra.mapRingHom_comp, RingHom.comp_apply]

end SpecializeChart

end TauCeti.Seed
