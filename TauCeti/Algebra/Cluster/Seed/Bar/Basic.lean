/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
public import TauCeti.Algebra.Cluster.BasedChart.Bar.Basic
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.OneExchange

/-!
# Bar involutions on quantum cluster seeds and upper cluster algebras

For an automorphism `σ : R ≃+* R` (or endomorphism `σ : R →+* R`) satisfying the bar
compatibility condition `σ ↑(u ^ s.form a b) = ↑(u ^ s.form b a)` on a quantum cluster seed `s`,
seed mutation preserves this compatibility condition. When the realized exchange polynomial
coefficients of every reachable seed are fixed by `σ` (in particular for binary seeds), the chart
bars agree on adjacent chart overlaps and descend to a canonical bar on
`s.upperClusterAlgebra S`, preserving `s.clusterAlgebra S` whenever Laurentness holds.
The bar is involutive when `σ` is involutive.

Without assuming fixed coefficients, an injective `σ`-semilinear anti-homomorphism transports a
seed `s` to `s.barSeed` with exchange coefficients mapped by `ψ` in the coefficient system.
When `ψ` is compatible with `σ`, their scalar images are transformed by `σ`.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §6, especially (6.2) and Proposition 6.2.
-/

public section

namespace TauCeti.Seed

section BarCondition

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- One-step seed mutation preserves the bar compatibility condition on the alternating form. -/
theorem IsMutation.barCondition {s t : Seed c row u B} {k : K} (h : s.IsMutation k t)
    {σ : R → R} (hσu : QuantumTorus.BarCondition σ u s.form) :
    QuantumTorus.BarCondition σ u t.form := by
  rw [h.form_eq_comp_latticeMutation]
  exact fun a b ↦ hσu _ _

/-- Reachability along admitted mutations preserves the bar compatibility condition. -/
theorem Reachable.barCondition {s t : Seed c row u B} (h : s.Reachable t) {σ : R → R}
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    QuantumTorus.BarCondition σ u t.form :=
  h.induction_on hσu fun _ _ _ _ hab ih ↦ hab.barCondition ih

end BarCondition

section HasBarFixedScalarCoefficients

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- A seed has `σ`-fixed exchange coefficients if `σ` fixes the scalar image of every
coefficient of every exchange polynomial of `s`. -/
def HasBarFixedScalarCoefficients (s : Seed c row u B) (σ : R →+* R) : Prop :=
  ∀ k l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
    c.toScalar ((s.state.polynomial k).coeff l)

@[simp]
theorem hasBarFixedScalarCoefficients_iff (s : Seed c row u B) (σ : R →+* R) :
    s.HasBarFixedScalarCoefficients σ ↔ ∀ k l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l) :=
  (Iff.rfl)

/-- A scalar automorphism and its inverse fix the same realized exchange coefficients. -/
theorem HasBarFixedScalarCoefficients.symm {s : Seed c row u B} {σ : R ≃+* R}
    (h : s.HasBarFixedScalarCoefficients σ.toRingHom) :
    s.HasBarFixedScalarCoefficients σ.symm.toRingHom :=
  fun k l ↦ σ.symm_apply_eq.mpr ((h k l).symm)

/-- Every binary seed has `σ`-fixed exchange coefficients for every ring endomorphism `σ`. -/
theorem HasBarFixedScalarCoefficients.of_isBinary {s : Seed c row u B}
    (hb : s.state.IsBinary) (σ : R →+* R) :
    s.HasBarFixedScalarCoefficients σ := by
  intro k l
  rw [hb.apply k]
  rcases l with _ | _ | l <;> simp

private theorem barFixed_coeff_reverse {σ : R →+* R} (H : ExchangePolynomial 𝕂)
    (hH : ∀ l, σ (c.toScalar (H.coeff l)) = c.toScalar (H.coeff l)) (l : ℕ) :
    σ (c.toScalar (H.reverse.coeff l)) = c.toScalar (H.reverse.coeff l) := by
  rw [ExchangePolynomial.coeff_reverse]
  split_ifs
  · exact hH _
  · simp

/-- In the trivial coefficient system, fixed scalar coefficients mean the exchange data is fixed
by `s.state.map σ`. -/
theorem hasBarFixedScalarCoefficients_trivial_iff {s : Seed (CoefficientSystem.trivial R) row u B}
    (σ : R →+* R) :
    s.HasBarFixedScalarCoefficients σ ↔ s.state.map σ.toMonoidWithZeroHom = s.state := by
  constructor
  · intro h
    refine ExchangeData.ext (by simp) (funext fun k ↦ ?_)
    exact ExchangePolynomial.ext (by simp) fun l _ ↦ by simpa using h k l
  · intro h k l
    have hcoeff := congrArg (fun d : ExchangeData R row ↦ (d.polynomial k).coeff l) h
    simpa using hcoeff

/-- In the trivial coefficient system, mutation preserves `σ`-fixed exchange coefficients. -/
theorem IsMutation.hasBarFixedScalarCoefficients_trivial [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial R) row u B} {k : K} (h : s.IsMutation k t)
    {σ : R →+* R} (hs : s.HasBarFixedScalarCoefficients σ) : t.HasBarFixedScalarCoefficients σ := by
  rw [hasBarFixedScalarCoefficients_trivial_iff] at hs ⊢
  rw [h.state_eq, ExchangeData.map_mutation_trivial s.state σ.toMonoidWithZeroHom k, hs]

/-- In the trivial coefficient system, reachability preserves `σ`-fixed exchange coefficients. -/
theorem Reachable.hasBarFixedScalarCoefficients_trivial [DecidableEq K]
    {s t : Seed (CoefficientSystem.trivial R) row u B} (h : s.Reachable t) {σ : R →+* R}
    (hs : s.HasBarFixedScalarCoefficients σ) : t.HasBarFixedScalarCoefficients σ :=
  h.induction_on hs fun _ _ _ _ hab ih ↦ hab.hasBarFixedScalarCoefficients_trivial ih

/-- When `σ` fixes the scalar coefficients of the `k`-th exchange polynomial, the chart bar
fixes the `k`-th exchange element. -/
theorem val_bar_exchangeElement (s : Seed c row u B) {k : K} {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l)) :
    ((s.chart.bar σ hσu ⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ :
        s.chart.eval.range) : B) = s.exchangeElement k := by
  have hsum : ∀ (t : Finset ℕ) (f : ℕ → s.chart.eval.range),
      ((∑ i ∈ t, f i : s.chart.eval.range) : B) = ∑ i ∈ t, (f i : B) := fun t f ↦
    map_sum s.chart.eval.range.val f t
  have heq : (⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ : s.chart.eval.range) =
      ∑ l ∈ Finset.range ((s.state.polynomial k).degree + 1),
        c.toScalar ((s.state.polynomial k).coeff l) •
          ⟨(s.chart.monomial (s.state.exchangeExponent k l) : B),
            s.chart.monomial_mem_range _⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hsum, s.exchangeElement_def k]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [heq, ← BasedChart.unop_barHom, map_sum (s.chart.barHom σ hσu), Finset.unop_sum,
    hsum, s.exchangeElement_def k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [s.chart.unop_barHom, s.chart.bar_smul, Subalgebra.coe_smul, hfix l,
    s.chart.val_bar_monomial]

end HasBarFixedScalarCoefficients

section ChartAndUpperBar

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

section ChartBar

variable (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})

/-- The `σ`-semilinear bar anti-homomorphism on `s.chartAlgebra S`. -/
noncomputable def chartBarHom (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.chartAlgebra S →+* (s.chartAlgebra S)ᵐᵒᵖ :=
  let e := (s.chartAlgebra S).equivOfEq _ (s.chartAlgebra_eq_subalgebra S)
  (RingEquiv.op e.symm.toRingEquiv).toRingHom.comp
    ((s.chart.subalgebraBarHom (chartExponents row S) σ hσu).comp e.toRingEquiv.toRingHom)

/-- The unopped `σ`-semilinear bar map on `s.chartAlgebra S`. -/
noncomputable def chartBar (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chartAlgebra S) : s.chartAlgebra S :=
  MulOpposite.unop (s.chartBarHom S σ hσu x)

theorem chartBar_def {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chartAlgebra S) :
    s.chartBar S σ hσu x = MulOpposite.unop (s.chartBarHom S σ hσu x) :=
  (rfl)

/-- The seed chart bar is the Laurent-range bar restricted to the seed chart algebra. -/
@[simp]
theorem val_chartBar {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (x : s.chartAlgebra S) :
    ((s.chartBar S σ hσu x : s.chartAlgebra S) : B) =
      (s.chart.bar σ hσu ⟨x.val, s.chartAlgebra_le_range S x.property⟩ : B) := by
  simp only [chartBar_def, chartBarHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.op_apply_apply, MulOpposite.unop_op,
    AlgEquiv.coe_toRingEquiv, Subalgebra.equivOfEq_symm, ← BasedChart.subalgebraBar_def,
    Subalgebra.equivOfEq_apply, BasedChart.val_subalgebraBar]

@[simp]
theorem chartBar_algebraMap {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form) (r : R) :
    s.chartBar S σ hσu (algebraMap R (s.chartAlgebra S) r) =
      algebraMap R (s.chartAlgebra S) (σ r) := by
  apply Subtype.ext
  rw [val_chartBar]
  exact congrArg Subtype.val (s.chart.bar_algebraMap hσu r)

/-- The bundled chart bar applies `σ` to scalars. -/
@[simp]
theorem chartBarHom_algebraMap {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form) (r : R) :
    s.chartBarHom S σ hσu (algebraMap R (s.chartAlgebra S) r) =
      algebraMap R (s.chartAlgebra S)ᵐᵒᵖ (σ r) := by
  apply MulOpposite.unop_injective
  rw [← chartBar_def, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  exact s.chartBar_algebraMap S hσu r

@[simp]
theorem chartBar_zero {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.chartBar S σ hσu 0 = 0 :=
  congrArg MulOpposite.unop (s.chartBarHom S σ hσu).map_zero

@[simp]
theorem chartBar_one {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.chartBar S σ hσu 1 = 1 :=
  congrArg MulOpposite.unop (s.chartBarHom S σ hσu).map_one

@[simp]
theorem chartBar_add
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form) (x y : s.chartAlgebra S) :
    s.chartBar S σ hσu (x + y) = s.chartBar S σ hσu x + s.chartBar S σ hσu y :=
  congrArg MulOpposite.unop ((s.chartBarHom S σ hσu).map_add x y)

@[simp]
theorem chartBar_mul
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form) (x y : s.chartAlgebra S) :
    s.chartBar S σ hσu (x * y) = s.chartBar S σ hσu y * s.chartBar S σ hσu x := by
  simp only [chartBar_def, map_mul, MulOpposite.unop_mul]

@[simp]
theorem chartBar_smul
    {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form) (r : R) (x : s.chartAlgebra S) :
    s.chartBar S σ hσu (r • x) = σ r • s.chartBar S σ hσu x := by
  rw [Algebra.smul_def, chartBar_mul, chartBar_algebraMap,
    ← Algebra.commutes, ← Algebra.smul_def]

private theorem chartBar_chartBar_of_comp
    {σ τ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hτu : QuantumTorus.BarCondition τ u s.form) (hcomp : ∀ r, τ (σ r) = r) (x : s.chartAlgebra S) :
    s.chartBar S τ hτu (s.chartBar S σ hσu x) = x := by
  have hx : (⟨(s.chartBar S σ hσu x : B), s.chartAlgebra_le_range S
        (s.chartBar S σ hσu x).property⟩ : s.chart.eval.range) =
      s.chart.bar σ hσu ⟨x.val, s.chartAlgebra_le_range S x.property⟩ :=
    Subtype.ext (s.val_chartBar S hσu x)
  apply Subtype.ext
  rw [val_chartBar, hx, s.chart.bar_bar_of_comp hσu hτu hcomp]

/-- The chart bar is involutive when the scalar map is involutive. -/
@[simp]
theorem chartBar_chartBar {σ : R →+* R} (hσu : QuantumTorus.BarCondition σ u s.form)
    (hσ : Function.Involutive σ) (x : s.chartAlgebra S) :
    s.chartBar S σ hσu (s.chartBar S σ hσu x) = x :=
  chartBar_chartBar_of_comp s S hσu hσu hσ x

end ChartBar

private noncomputable def infBarEqualizer (s t : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row})
    {σ : R →+* R} (hs : QuantumTorus.BarCondition σ u s.form)
    (ht : QuantumTorus.BarCondition σ u t.form) :
    Subalgebra R B :=
  let U := s.chartAlgebra S ⊓ t.chartAlgebra S
  let hi : U ≤ s.chartAlgebra S := inf_le_left
  let hj : U ≤ t.chartAlgebra S := inf_le_right
  let i := Subalgebra.inclusion hi
  let j := Subalgebra.inclusion hj
  let f := (s.chartAlgebra S).val.toRingHom.op.comp ((s.chartBarHom S σ hs).comp i.toRingHom)
  let g := (t.chartAlgebra S).val.toRingHom.op.comp ((t.chartBarHom S σ ht).comp j.toRingHom)
  (f.eqLocusSubalgebra g (fun r ↦ by
    apply MulOpposite.unop_injective
    simp only [f, g, RingHom.comp_apply, RingHom.op_apply_apply, MulOpposite.unop_op,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← chartBar_def, AlgHom.commutes,
      chartBar_algebraMap])).map U.val

private theorem mem_infBarEqualizer (s t : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hs : QuantumTorus.BarCondition σ u s.form) (ht : QuantumTorus.BarCondition σ u t.form)
    {x : B} :
    x ∈ infBarEqualizer s t S hs ht ↔ ∃ hx : x ∈ s.chartAlgebra S ⊓ t.chartAlgebra S,
      (s.chartBar S σ hs ⟨x, hx.1⟩ : B) = (t.chartBar S σ ht ⟨x, hx.2⟩ : B) := by
  rw [infBarEqualizer, Subalgebra.mem_map]
  exact ⟨fun ⟨⟨_, hx⟩, h, rfl⟩ ↦ ⟨hx, congrArg MulOpposite.unop
      ((RingHom.mem_eqLocusSubalgebra ..).mp h)⟩,
    fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, (RingHom.mem_eqLocusSubalgebra ..).mpr
      (MulOpposite.unop_injective h), rfl⟩⟩

private theorem exchangeCoefficientAlgebra_le_infBarEqualizer [DecidableEq K]
    {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form) :
    s.exchangeCoefficientAlgebra S k ≤ infBarEqualizer s t S hσu (h.barCondition hσu) := by
  rw [s.exchangeCoefficientAlgebra_def, BasedChart.subalgebra_eq_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨haS, ha0⟩ := (mem_exchangeCoefficientExponents S k).mp ha
  rw [mem_chartExponents] at haS
  have hms : (s.chart.monomial a : B) ∈ s.chartAlgebra S :=
    s.monomial_mem_chartAlgebra S fun i hi hlt ↦ by_contra fun hS ↦ not_lt.mpr (haS i hi hS) hlt
  have hmt : (s.chart.monomial a : B) ∈ t.chartAlgebra S := by
    rw [← h.monomial_eq_of_apply_eq_zero ha0]
    exact t.monomial_mem_chartAlgebra S fun i hi hlt ↦
      by_contra fun hS ↦ not_lt.mpr (haS i hi hS) hlt
  refine (mem_infBarEqualizer ..).2 ⟨⟨hms, hmt⟩, ?_⟩
  have hmeq : (⟨(s.chart.monomial a : B), hmt⟩ : t.chartAlgebra S) =
      ⟨(t.chart.monomial a : B), h.monomial_eq_of_apply_eq_zero ha0 ▸ hmt⟩ :=
    Subtype.ext (congrArg Units.val (h.monomial_eq_of_apply_eq_zero ha0).symm)
  rw [hmeq, val_chartBar, val_chartBar, BasedChart.val_bar_monomial,
    BasedChart.val_bar_monomial, h.monomial_eq_of_apply_eq_zero ha0]

private theorem mem_infBarEqualizer_coordinate [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hs : QuantumTorus.BarCondition σ u s.form)
    (ht : QuantumTorus.BarCondition σ u t.form)
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l)) :
    (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈ infBarEqualizer s t S hs ht := by
  have hmem : (t.chart.monomial (Finsupp.single (row k) 1) : B) ∈
      s.chartAlgebra S ⊓ t.chartAlgebra S :=
    ⟨by rw [h.coordinate_eq]; exact s.exchangeElement_mem_chartAlgebra S k,
      t.coordinate_mem_chartAlgebra S (row k)⟩
  have hcoord : (⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        s.chartAlgebra_le_range S hmem.1⟩ : s.chart.eval.range) =
      ⟨s.exchangeElement k, s.exchangeElement_mem_range k⟩ := Subtype.ext h.coordinate_eq
  refine (mem_infBarEqualizer ..).2 ⟨hmem, ?_⟩
  rw [val_chartBar, val_chartBar, hcoord, s.val_bar_exchangeElement hs hfix,
    BasedChart.val_bar_monomial, h.coordinate_eq]

/-- Adjacent chart bars agree on the overlap `s.chartAlgebra S ⊓ t.chartAlgebra S` whenever `σ`
fixes the scalar coefficients of the exchanged polynomial. -/
theorem IsMutation.chartBar_eq_of_mem_inf [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ l, σ (c.toScalar ((s.state.polynomial k).coeff l)) =
      c.toScalar ((s.state.polynomial k).coeff l))
    {x : B} (hx : x ∈ s.chartAlgebra S ⊓ t.chartAlgebra S) :
    (s.chartBar S σ hσu ⟨x, hx.1⟩ : B) =
      (t.chartBar S σ (h.barCondition hσu) ⟨x, hx.2⟩ : B) := by
  have hle : s.chartAlgebra S ⊓ t.chartAlgebra S ≤
      infBarEqualizer s t S hσu (h.barCondition hσu) := by
    rw [h.chartAlgebra_inf_chartAlgebra S]
    refine sup_le (exchangeCoefficientAlgebra_le_infBarEqualizer h S hσu) (Algebra.adjoin_le ?_)
    rintro y (rfl | rfl)
    · have htfix : ∀ l, σ (c.toScalar ((t.state.polynomial k).coeff l)) =
          c.toScalar ((t.state.polynomial k).coeff l) := fun l ↦ by
        rw [h.state_eq, ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self]
        exact barFixed_coeff_reverse (s.state.polynomial k) hfix l
      obtain ⟨hmem, heq⟩ := (mem_infBarEqualizer ..).1
        (mem_infBarEqualizer_coordinate h.symm S (h.barCondition hσu) hσu htfix)
      exact (mem_infBarEqualizer ..).2 ⟨⟨hmem.2, hmem.1⟩, heq.symm⟩
    · exact mem_infBarEqualizer_coordinate h S hσu (h.barCondition hσu) hfix
  obtain ⟨_, h⟩ := (mem_infBarEqualizer ..).1 (hle hx)
  exact h

/-- Along any mutation path from `s` with `σ`-fixed exchange coefficients, the transported chart
bar at a reachable seed `t` agrees with the initial chart bar on `s.upperClusterAlgebra S`. -/
theorem Reachable.chartBar_eq_of_mem_upperClusterAlgebra [DecidableEq K] {s t : Seed c row u B}
    (h : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t', s.Reachable t' → t'.HasBarFixedScalarCoefficients σ)
    {x : B} (hx : x ∈ s.upperClusterAlgebra S) :
    (t.chartBar S σ (h.barCondition hσu) ⟨x, s.upperClusterAlgebra_le_chartAlgebra h S hx⟩ : B) =
      (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B) := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      (t'.chartBar S σ (ht'.barCondition hσu)
          ⟨x, s.upperClusterAlgebra_le_chartAlgebra ht' S hx⟩ : B) =
        (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B))
    (fun _ ↦ rfl) (fun a b k hsa hab ih hsb ↦ ?_) h
  have hxa : x ∈ a.chartAlgebra S := s.upperClusterAlgebra_le_chartAlgebra hsa S hx
  have hxb : x ∈ b.chartAlgebra S := s.upperClusterAlgebra_le_chartAlgebra hsb S hx
  have hinf := hab.chartBar_eq_of_mem_inf S (hsa.barCondition hσu) ((hfix a hsa) k) ⟨hxa, hxb⟩
  exact hinf.symm.trans (ih hsa)

/-- When every reachable seed has `σ`-fixed exchange coefficients, the chart bar preserves
`s.upperClusterAlgebra S`. -/
theorem chartBar_mem_upperClusterAlgebra [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    {x : B} (hx : x ∈ s.upperClusterAlgebra S) :
    (s.chartBar S σ hσu ⟨x, s.upperClusterAlgebra_le_chartAlgebra_self S hx⟩ : B) ∈
      s.upperClusterAlgebra S := by
  rw [mem_upperClusterAlgebra]
  intro t ht
  rw [← ht.chartBar_eq_of_mem_upperClusterAlgebra S hσu hfix hx]
  exact (t.chartBar S σ (ht.barCondition hσu)
    ⟨x, s.upperClusterAlgebra_le_chartAlgebra ht S hx⟩).property

section UpperClusterAlgebraBar

variable [DecidableEq K] (s : Seed c row u B) (S : Set {i : I // i ∉ Set.range row})

/-- The canonical `σ`-semilinear bar anti-homomorphism on `s.upperClusterAlgebra S`. -/
noncomputable def upperClusterAlgebraBarHom (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ) :
    s.upperClusterAlgebra S →+* (s.upperClusterAlgebra S)ᵐᵒᵖ :=
  Subalgebra.restrictOpHom (s.upperClusterAlgebra S) (s.upperClusterAlgebra_le_chartAlgebra_self S)
    (s.chartBarHom S σ hσu) (fun x ↦ s.chartBar_mem_upperClusterAlgebra S hσu hfix x.property)

/-- The unopped canonical bar map on `s.upperClusterAlgebra S`. -/
noncomputable def upperClusterAlgebraBar (σ : R →+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (x : s.upperClusterAlgebra S) : s.upperClusterAlgebra S :=
  MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix x)

theorem upperClusterAlgebraBar_def {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix x =
      MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix x) :=
  (rfl)

/-- The upper cluster bar is the restriction of the initial chart bar. -/
@[simp]
theorem val_upperClusterAlgebraBar {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (x : s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix x : s.upperClusterAlgebra S) : B) =
      (s.chartBar S σ hσu
        ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra_self S x.property⟩ : B) :=
  Subalgebra.val_unop_restrictOpHom (s.upperClusterAlgebra S)
    (s.upperClusterAlgebra_le_chartAlgebra_self S) (s.chartBarHom S σ hσu)
    (fun y ↦ s.chartBar_mem_upperClusterAlgebra S hσu hfix y.property) x

@[simp]
theorem upperClusterAlgebraBar_one {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ) :
    s.upperClusterAlgebraBar S σ hσu hfix 1 = 1 :=
  congrArg MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix).map_one

@[simp]
theorem upperClusterAlgebraBar_zero {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ) :
    s.upperClusterAlgebraBar S σ hσu hfix 0 = 0 :=
  congrArg MulOpposite.unop (s.upperClusterAlgebraBarHom S σ hσu hfix).map_zero

@[simp]
theorem upperClusterAlgebraBar_mul {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (x y : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (x * y) =
      s.upperClusterAlgebraBar S σ hσu hfix y * s.upperClusterAlgebraBar S σ hσu hfix x := by
  simp only [upperClusterAlgebraBar_def, map_mul, MulOpposite.unop_mul]

@[simp]
theorem upperClusterAlgebraBar_add {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (x y : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (x + y) =
      s.upperClusterAlgebraBar S σ hσu hfix x + s.upperClusterAlgebraBar S σ hσu hfix y :=
  congrArg MulOpposite.unop ((s.upperClusterAlgebraBarHom S σ hσu hfix).map_add x y)

@[simp]
theorem upperClusterAlgebraBar_algebraMap {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ) (r : R) :
    s.upperClusterAlgebraBar S σ hσu hfix (algebraMap R (s.upperClusterAlgebra S) r) =
      algebraMap R (s.upperClusterAlgebra S) (σ r) := by
  apply Subtype.ext
  have hr : (⟨(algebraMap R (s.upperClusterAlgebra S) r : B),
      s.upperClusterAlgebra_le_chartAlgebra_self S
        (algebraMap R (s.upperClusterAlgebra S) r).property⟩ : s.chartAlgebra S) =
      algebraMap R (s.chartAlgebra S) r := by
    apply Subtype.ext
    simp only [Subalgebra.coe_algebraMap]
  rw [val_upperClusterAlgebraBar, hr, s.chartBar_algebraMap S hσu]
  simp only [Subalgebra.coe_algebraMap]

/-- The bundled upper cluster bar applies `σ` to scalars. -/
@[simp]
theorem upperClusterAlgebraBarHom_algebraMap {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ) (r : R) :
    s.upperClusterAlgebraBarHom S σ hσu hfix (algebraMap R (s.upperClusterAlgebra S) r) =
      algebraMap R (s.upperClusterAlgebra S)ᵐᵒᵖ (σ r) := by
  apply MulOpposite.unop_injective
  rw [← upperClusterAlgebraBar_def, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  exact s.upperClusterAlgebraBar_algebraMap S hσu hfix r

private theorem upperClusterAlgebraBar_bar_of_comp {σ τ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hτu : QuantumTorus.BarCondition τ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (hfix' : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients τ)
    (hcomp : ∀ r, τ (σ r) = r) (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S τ hτu hfix' (s.upperClusterAlgebraBar S σ hσu hfix x) = x :=
  Subalgebra.restrictOpHom_leftInverse (s.upperClusterAlgebra S)
    (s.upperClusterAlgebra_le_chartAlgebra_self S) (s.chartBarHom S σ hσu) (s.chartBarHom S τ hτu)
    (fun y ↦ s.chartBar_mem_upperClusterAlgebra S hσu hfix y.property)
    (fun y ↦ s.chartBar_mem_upperClusterAlgebra S hτu hfix' y.property)
    (chartBar_chartBar_of_comp s S hσu hτu hcomp) x

/-- The upper cluster bar is involutive when the scalar map is involutive. -/
@[simp]
theorem upperClusterAlgebraBar_upperClusterAlgebraBar {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (hσ : Function.Involutive σ) (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (s.upperClusterAlgebraBar S σ hσu hfix x) = x :=
  upperClusterAlgebraBar_bar_of_comp s S hσu hσu hfix hfix hσ x

@[simp]
theorem upperClusterAlgebraBar_smul {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (r : R) (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBar S σ hσu hfix (r • x) =
      σ r • s.upperClusterAlgebraBar S σ hσu hfix x := by
  rw [Algebra.smul_def, upperClusterAlgebraBar_mul, upperClusterAlgebraBar_algebraMap,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- The bar for a compatible scalar automorphism is an anti-automorphism of the upper cluster
algebra when every reachable seed has fixed exchange coefficients. -/
noncomputable def upperClusterAlgebraBarRingEquiv (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom) :
    s.upperClusterAlgebra S ≃+* (s.upperClusterAlgebra S)ᵐᵒᵖ :=
  let hτu := QuantumTorus.barCondition_symm hσu
  let hfix' : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.symm.toRingHom :=
    fun t ht ↦ (hfix t ht).symm
  Subalgebra.restrictOpEquiv (s.upperClusterAlgebra S)
    (s.upperClusterAlgebra_le_chartAlgebra_self S)
    (s.chartBarHom S σ.toRingHom hσu) (s.chartBarHom S σ.symm.toRingHom hτu)
    (fun x ↦ s.chartBar_mem_upperClusterAlgebra S hσu hfix x.property)
    (fun x ↦ s.chartBar_mem_upperClusterAlgebra S hτu hfix' x.property)
    (chartBar_chartBar_of_comp s S hσu hτu σ.symm_apply_apply)
    (chartBar_chartBar_of_comp s S hτu hσu σ.apply_symm_apply)

@[simp]
theorem upperClusterAlgebraBarRingEquiv_apply (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (x : s.upperClusterAlgebra S) :
    s.upperClusterAlgebraBarRingEquiv S σ hσu hfix x =
      MulOpposite.op (s.upperClusterAlgebraBar S σ.toRingHom hσu hfix x) :=
  (Subalgebra.restrictOpEquiv_apply ..).trans (MulOpposite.op_unop _).symm

/-- The inverse upper cluster bar uses the inverse scalar automorphism. -/
@[simp]
theorem upperClusterAlgebraBarRingEquiv_symm_apply (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (x : (s.upperClusterAlgebra S)ᵐᵒᵖ) :
    (s.upperClusterAlgebraBarRingEquiv S σ hσu hfix).symm x =
      s.upperClusterAlgebraBar S σ.symm.toRingHom (QuantumTorus.barCondition_symm hσu)
        (fun t ht ↦ (hfix t ht).symm) (MulOpposite.unop x) :=
  Subalgebra.restrictOpEquiv_symm_apply ..

end UpperClusterAlgebraBar

/-- The upper cluster bar agrees with the chart bar of every reachable seed. -/
theorem val_upperClusterAlgebraBar_eq_chartBar [DecidableEq K] {s t : Seed c row u B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t', s.Reachable t' → t'.HasBarFixedScalarCoefficients σ)
    (x : s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix x : s.upperClusterAlgebra S) : B) =
      (t.chartBar S σ (ht.barCondition hσu)
        ⟨x.val, s.upperClusterAlgebra_le_chartAlgebra ht S x.property⟩ : B) :=
  (s.val_upperClusterAlgebraBar S hσu hfix x).trans
    (ht.chartBar_eq_of_mem_upperClusterAlgebra S hσu hfix x.property).symm

/-- The upper cluster bar fixes every reachable normalized monomial in its domain. -/
theorem val_upperClusterAlgebraBar_monomial [DecidableEq K] {s t : Seed c row u B}
    (ht : s.Reachable t) (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t', s.Reachable t' → t'.HasBarFixedScalarCoefficients σ) {a : I →₀ ℤ}
    (ha : (t.chart.monomial a : B) ∈ s.upperClusterAlgebra S) :
    ((s.upperClusterAlgebraBar S σ hσu hfix ⟨t.chart.monomial a, ha⟩ :
        s.upperClusterAlgebra S) : B) = t.chart.monomial a := by
  rw [val_upperClusterAlgebraBar_eq_chartBar ht S hσu hfix]
  simp only [val_chartBar, BasedChart.val_bar_monomial]

/-- An anti-homomorphism of an enclosing subalgebra preserves the cluster algebra if it
sends scalars, reachable mutable coordinates, frozen coordinates and selected frozen inverses
into the cluster algebra. -/
theorem unop_apply_mem_clusterAlgebra_of_generators [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {U : Subalgebra R B}
    (hcluster : s.clusterAlgebra S ≤ U) (f : U →+* Uᵐᵒᵖ)
    (hscalar : ∀ r : R, (MulOpposite.unop (f (algebraMap R U r))).val ∈ s.clusterAlgebra S)
    (hmut : ∀ t (ht : s.Reachable t) k,
      (MulOpposite.unop (f ⟨t.chart.monomial (Finsupp.single (row k) 1),
        hcluster (s.mutable_coordinate_mem_clusterAlgebra ht S k)⟩)).val ∈ s.clusterAlgebra S)
    (hfr : ∀ i : {i : I // i ∉ Set.range row},
      (MulOpposite.unop (f ⟨s.chart.monomial (Finsupp.single i.val 1),
        hcluster (s.frozen_coordinate_mem_clusterAlgebra S i)⟩)).val ∈ s.clusterAlgebra S)
    (hinv : ∀ i (hi : i ∈ S),
      (MulOpposite.unop (f ⟨↑((s.chart.monomial (Finsupp.single i.val 1))⁻¹ : Bˣ),
        hcluster (s.inv_frozen_mem_clusterAlgebra S hi)⟩)).val ∈ s.clusterAlgebra S)
    {x : B} (hx : x ∈ s.clusterAlgebra S) :
    (MulOpposite.unop (f ⟨x, hcluster hx⟩)).val ∈ s.clusterAlgebra S := by
  let g := U.val.toRingHom.op.comp f
  let V := (s.clusterAlgebra S).comapOp g hscalar
  have hmem {y : B} (hy : y ∈ s.clusterAlgebra S)
      (hf : (MulOpposite.unop (f ⟨y, hcluster hy⟩)).val ∈ s.clusterAlgebra S) :
      y ∈ V.map U.val :=
    Subalgebra.mem_map.mpr ⟨⟨y, hcluster hy⟩, (Subalgebra.mem_comapOp ..).mpr hf, rfl⟩
  have hle : s.clusterAlgebra S ≤ V.map U.val := by
    exact (s.clusterAlgebra_le_iff S _).mpr
      ⟨fun t ht k ↦ hmem (s.mutable_coordinate_mem_clusterAlgebra ht S k) (hmut t ht k),
        fun i ↦ hmem (s.frozen_coordinate_mem_clusterAlgebra S i) (hfr i),
        fun i hi ↦ hmem (s.inv_frozen_mem_clusterAlgebra S hi) (hinv i hi)⟩
  obtain ⟨⟨_, _⟩, hm, rfl⟩ := Subalgebra.mem_map.mp (hle hx)
  exact (Subalgebra.mem_comapOp ..).mp hm

/-- An anti-homomorphism of an enclosing subalgebra preserves the cluster algebra if it
sends scalars into the cluster algebra and fixes the reachable normalized monomials in its
domain. -/
theorem unop_apply_mem_clusterAlgebra_of_fixes_monomials [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {U : Subalgebra R B}
    (hcluster : s.clusterAlgebra S ≤ U) (f : U →+* Uᵐᵒᵖ)
    (hscalar : ∀ r : R, (MulOpposite.unop (f (algebraMap R U r))).val ∈ s.clusterAlgebra S)
    (hmon : ∀ t, s.Reachable t → ∀ (a : I →₀ ℤ) (ha : (t.chart.monomial a : B) ∈ U),
      (MulOpposite.unop (f ⟨t.chart.monomial a, ha⟩)).val = t.chart.monomial a)
    {x : B} (hx : x ∈ s.clusterAlgebra S) :
    (MulOpposite.unop (f ⟨x, hcluster hx⟩)).val ∈ s.clusterAlgebra S := by
  refine s.unop_apply_mem_clusterAlgebra_of_generators S hcluster f hscalar ?_ ?_ ?_ hx
  · intro t ht k
    have h := s.mutable_coordinate_mem_clusterAlgebra ht S k
    exact (hmon t ht _ (hcluster h)).symm ▸ h
  · intro i
    have h := s.frozen_coordinate_mem_clusterAlgebra S i
    exact (hmon s (.refl s) _ (hcluster h)).symm ▸ h
  · intro i hi
    have h := s.inv_frozen_mem_clusterAlgebra S hi
    have hinv := congrArg Units.val (s.chart.monomial_inv s.isAlt (Finsupp.single i.val 1))
    have heq : (⟨_, hcluster h⟩ : U) = ⟨_, hinv ▸ hcluster h⟩ := Subtype.ext hinv
    rw [heq, hmon s (.refl s), ← hinv]
    exact h

/-- Whenever Laurentness holds (`s.clusterAlgebra S ≤ s.upperClusterAlgebra S`), the canonical
upper cluster bar preserves `s.clusterAlgebra S`. -/
theorem upperClusterAlgebraBar_mem_clusterAlgebra_of_le_upperClusterAlgebra [DecidableEq K]
    (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) {σ : R →+* R}
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ)
    (hcluster : s.clusterAlgebra S ≤ s.upperClusterAlgebra S)
    {x : B} (hx : x ∈ s.clusterAlgebra S) :
    (s.upperClusterAlgebraBar S σ hσu hfix ⟨x, hcluster hx⟩ : B) ∈ s.clusterAlgebra S := by
  refine s.unop_apply_mem_clusterAlgebra_of_fixes_monomials S hcluster
    (s.upperClusterAlgebraBarHom S σ hσu hfix) (fun r ↦ ?_) (fun t ht a ha ↦ ?_) hx
  · rw [← upperClusterAlgebraBar_def, upperClusterAlgebraBar_algebraMap,
      Subalgebra.coe_algebraMap]
    exact algebraMap_mem _ _
  · exact val_upperClusterAlgebraBar_monomial ht S hσu hfix ha

/-- When Laurentness holds, the upper cluster bar restricts to an anti-automorphism
of the cluster algebra. -/
noncomputable def clusterAlgebraBarRingEquivOfLaurent [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ.toRingHom u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (hcluster : s.clusterAlgebra S ≤ s.upperClusterAlgebra S) :
    s.clusterAlgebra S ≃+* (s.clusterAlgebra S)ᵐᵒᵖ :=
  let hτu := QuantumTorus.barCondition_symm hσu
  let hfix' := fun t ht ↦ (hfix t ht).symm
  Subalgebra.restrictOpEquiv (s.clusterAlgebra S) hcluster
    (s.upperClusterAlgebraBarHom S σ.toRingHom hσu hfix)
    (s.upperClusterAlgebraBarHom S σ.symm.toRingHom hτu hfix')
    (fun x ↦ s.upperClusterAlgebraBar_mem_clusterAlgebra_of_le_upperClusterAlgebra S hσu hfix
      hcluster x.property)
    (fun x ↦ s.upperClusterAlgebraBar_mem_clusterAlgebra_of_le_upperClusterAlgebra S hτu hfix'
      hcluster x.property)
    (upperClusterAlgebraBar_bar_of_comp s S hσu hτu hfix hfix' σ.symm_apply_apply)
    (upperClusterAlgebraBar_bar_of_comp s S hτu hσu hfix' hfix σ.apply_symm_apply)

/-- The inclusion into the upper cluster algebra intertwines the two bars under Laurentness. -/
theorem inclusion_unop_clusterAlgebraBarRingEquivOfLaurent [DecidableEq K] (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ.toRingHom u s.form)
    (hfix : ∀ t, s.Reachable t → t.HasBarFixedScalarCoefficients σ.toRingHom)
    (hcluster : s.clusterAlgebra S ≤ s.upperClusterAlgebra S) (x : s.clusterAlgebra S) :
    Subalgebra.inclusion hcluster
        (MulOpposite.unop (s.clusterAlgebraBarRingEquivOfLaurent S σ hσu hfix hcluster x)) =
      s.upperClusterAlgebraBar S σ.toRingHom hσu hfix (Subalgebra.inclusion hcluster x) := by
  apply Subtype.ext
  rw [Subalgebra.coe_inclusion]
  refine Eq.trans ?_ (Subalgebra.val_unop_restrictOpHom (s.clusterAlgebra S) hcluster
    (s.upperClusterAlgebraBarHom S σ.toRingHom hσu hfix)
    (fun y ↦ s.upperClusterAlgebraBar_mem_clusterAlgebra_of_le_upperClusterAlgebra S hσu hfix
      hcluster y.property) x)
  exact congrArg (fun y : (s.clusterAlgebra S)ᵐᵒᵖ ↦ (MulOpposite.unop y).val)
    (Subalgebra.restrictOpEquiv_apply ..)

end ChartAndUpperBar

section BarSeed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Without assuming fixed exchange coefficients, transport a seed `s` along an injective
`σ`-semilinear anti-homomorphism `j : B →+* Bᵐᵒᵖ` and a compatible coefficient map `ψ`,
yielding a seed with `ψ`-mapped exchange polynomials on the same `(c, row, u)`. -/
noncomputable def barSeed (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    Seed c row u B where
  state := s.state.map ψ
  isNormalized := ExchangeData.isNormalized_iff.mpr fun k ↦ by
    have hnorm : c.normalize ((s.state.polynomial k).map ψ) = (s.state.polynomial k).map ψ := by
      rw [← hψ_norm, (s.isNormalized.apply k).normalize_eq]
    rw [ExchangeData.map_polynomial]
    exact c.normalize_eq_self_iff.mp hnorm
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := by simpa only [ExchangeData.map_exchange] using s.compatibility
  chart := s.chart.mapBar σ hσu j hj_inj hj_alg

@[simp]
theorem barSeed_state (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).state = s.state.map ψ := (rfl)

@[simp]
theorem barSeed_form (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).form = s.form := (rfl)

@[simp]
theorem barSeed_formMatrix (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).formMatrix = s.formMatrix := by
  simp [formMatrix_def]

/-- Each transported monomial is the unopped image of the original monomial under `j`. -/
@[simp]
theorem val_barSeed_monomial (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form) (ψ : 𝕂 →*₀ 𝕂)
    (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ)) (j : B →+* Bᵐᵒᵖ)
    (hj_inj : Function.Injective j) (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (a : I →₀ ℤ) :
    ((s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).chart.monomial a : B) =
      MulOpposite.unop (j (s.chart.monomial a)) :=
  s.chart.val_mapBar_monomial σ hσu j hj_inj hj_alg a

/-- Every exchange element of `s.barSeed` is the image under `MulOpposite.unop ∘ j` of the
corresponding exchange element of `s`, provided `ψ` intertwines `c.toScalar` with `σ`. -/
@[simp]
theorem exchangeElement_barSeed (s : Seed c row u B) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) (k : K) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).exchangeElement k =
      MulOpposite.unop (j (s.exchangeElement k)) := by
  rw [exchangeElement_def, exchangeElement_def, map_sum j, Finset.unop_sum]
  simp only [barSeed_state, ExchangeData.map_polynomial, ExchangeData.exchangeExponent_map,
    ExchangePolynomial.degree_map, ExchangePolynomial.coeff_map, hψ_scalar]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj_alg, MulOpposite.algebraMap_apply,
    MulOpposite.unop_mul, MulOpposite.unop_op, val_barSeed_monomial, Algebra.commutes]

/-- Bar transport to the `ψ`-mapped exchange pattern preserves one-step mutations when `ψ`
commutes with normalization and induces `σ` on realized coefficients. -/
theorem IsMutation.barSeed [DecidableEq K] {s t : Seed c row u B} {k : K}
    (h : s.IsMutation k t) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).IsMutation k
      (t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg) where
  state_eq := by
    rw [barSeed_state, barSeed_state, h.state_eq]
    exact ExchangeData.map_mutation_of_normalize ψ hψ_norm s.state k
  formMatrix_eq := by
    rw [barSeed_formMatrix, barSeed_formMatrix, barSeed_state, ExchangeData.map_exchange]
    exact h.formMatrix_eq
  coordinate_eq := by
    rw [val_barSeed_monomial t σ (h.barCondition hσu),
      exchangeElement_barSeed s σ hσu ψ hψ_norm hψ_scalar j hj_inj hj_alg k, h.coordinate_eq]
  coordinate_eq_of_ne i hi := by
    apply Units.ext
    rw [val_barSeed_monomial t σ (h.barCondition hσu),
      val_barSeed_monomial s σ hσu, h.coordinate_eq_of_ne i hi]

/-- Bar transport to the `ψ`-mapped exchange pattern preserves reachability when `ψ` commutes
with normalization and induces `σ` on realized coefficients. -/
theorem Reachable.barSeed [DecidableEq K] {s t : Seed c row u B} (h : s.Reachable t)
    (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r)) :
    (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).Reachable
      (t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg) := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      (s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg).Reachable
        (t'.barSeed σ (ht'.barCondition hσu) ψ hψ_norm j hj_inj hj_alg))
    (fun _ ↦ Reachable.refl _) (fun a b k hsa hab ih _hsb ↦ ?_) h
  exact (ih hsa).trans (hab.barSeed σ (hsa.barCondition hσu) ψ hψ_norm
    hψ_scalar j hj_inj hj_alg).step.reachable

/-- If bar transport fixes `s`, it fixes every reachable seed `t`, provided the
normalization-compatible `ψ` induces `σ` on realized coefficients. -/
theorem Reachable.barSeed_eq_self [DecidableEq K] {s t : Seed c row u B} (h : s.Reachable t)
    (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hs : s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg = s) :
    t.barSeed σ (h.barCondition hσu) ψ hψ_norm j hj_inj hj_alg = t := by
  refine h.induction_on (motive := fun t' ↦ ∀ ht' : s.Reachable t',
      t'.barSeed σ (ht'.barCondition hσu) ψ hψ_norm j hj_inj hj_alg = t')
    (fun _ ↦ hs) (fun a b k hsa hab ih _hsb ↦ ?_) h
  have hm := hab.barSeed σ (hsa.barCondition hσu) ψ hψ_norm hψ_scalar j hj_inj hj_alg
  rw [ih hsa] at hm
  exact hm.eq hab

/-- If `ψ` fixes the initial exchange data and the unopped `j` fixes the initial normalized
monomials, then it fixes the normalized monomials of every reachable seed. Here `ψ` commutes
with normalization and induces `σ` on realized coefficients. -/
theorem Reachable.unop_apply_monomial_eq_self [DecidableEq K] {s t : Seed c row u B}
    (h : s.Reachable t) (σ : R ≃+* R)
    (hσu : QuantumTorus.BarCondition σ u s.form)
    (ψ : 𝕂 →*₀ 𝕂) (hψ_norm : ∀ H, (c.normalize H).map ψ = c.normalize (H.map ψ))
    (hψ_scalar : ∀ a, c.toScalar (ψ a) = σ (c.toScalar a))
    (j : B →+* Bᵐᵒᵖ) (hj_inj : Function.Injective j)
    (hj_alg : ∀ r, j (algebraMap R B r) = algebraMap R Bᵐᵒᵖ (σ r))
    (hs_state : s.state.map ψ = s.state)
    (hs_mono : ∀ a : I →₀ ℤ, MulOpposite.unop (j (s.chart.monomial a)) = s.chart.monomial a)
    (a : I →₀ ℤ) :
    MulOpposite.unop (j (t.chart.monomial a)) = t.chart.monomial a := by
  have hs : s.barSeed σ hσu ψ hψ_norm j hj_inj hj_alg = s := Seed.ext hs_state rfl fun b ↦
    Units.ext ((s.val_barSeed_monomial σ hσu ψ hψ_norm j hj_inj hj_alg b).trans (hs_mono b))
  have ht := congrArg (fun x : Seed c row u B ↦ (x.chart.monomial a : B))
    (h.barSeed_eq_self σ hσu ψ hψ_norm hψ_scalar j hj_inj hj_alg hs)
  rw [val_barSeed_monomial] at ht
  exact ht

end BarSeed

end TauCeti.Seed
