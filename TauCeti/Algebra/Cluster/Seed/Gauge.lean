/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange

import TauCeti.Algebra.Group.FreeAbelianCharacter
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauge equivalence of polynomial cluster seeds

A scalar character on the exponent lattice rescales every normalized monomial by the product
of the coordinate scalars raised to its exponents. The exchange
polynomials transform by the inverse character of their divided columns and by independent
unit multiples. This compares seeds in the same ambient algebra even when their coefficient
systems use different normalizers.

Gauge-equivalent seeds match reachable seeds step by step along mutation paths
(`GaugeEquivalent.exists_reachable`), and therefore have the same one-step upper bound, frozen
algebra, cluster algebra, and upper cluster algebra. In particular, realizing coefficients in the
common scalar semiring (`toScalarSeed`) preserves all four algebras (`*_toScalarSeed`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, Definition 2.1, for
  propagation of binomial exchange coefficients up to normalization.
* L. Chekhov and M. Shapiro, *Teichmüller spaces of Riemann surfaces with orbifold points
  of arbitrary order and cluster variables*, equation (2.5), for polynomial propagation.
-/

public section

open Multiplicative

namespace TauCeti.Seed

variable {𝕂 𝕂' 𝕂'' R I K B : Type*}
  [CommMonoidWithZero 𝕂] [CommMonoidWithZero 𝕂'] [CommMonoidWithZero 𝕂'']
  [CommSemiring R] [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {c' : CoefficientSystem 𝕂' R} {c'' : CoefficientSystem 𝕂'' R}
  {row : K ↪ I} {u : Rˣ}

variable {s : Seed c row u B} {t : Seed c' row u B} {v : Seed c'' row u B}

/-- Seeds are gauge equivalent when their matrices and forms agree and a scalar character
rescales their charts. After realization over the common scalar semiring, each exchange
polynomial is dilated by the inverse character of its divided column and scaled by a unit. -/
structure GaugeEquivalent (s : Seed c row u B) (t : Seed c' row u B) : Prop where
  /-- The extended exchange matrices agree. -/
  matrix_eq : t.state.exchange.matrix = s.state.exchange.matrix
  /-- The two alternating forms agree. -/
  form_eq : t.form = s.form
  /-- The character rescales chart monomials and determines the dilations of the polynomials. -/
  exists_rescaling : ∃ (χ : Multiplicative (I →₀ ℤ) →* Rˣ) (e : K → Rˣ),
    (∀ a, t.chart.monomial a = Units.map (algebraMap R B) (χ (ofAdd a)) * s.chart.monomial a) ∧
    ∀ k, ((t.state.polynomial k).map c'.toScalar) =
      (((s.state.polynomial k).map c.toScalar).dilate
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))))⁻¹).scale (e k)

private theorem degree_eq_of_rescaling
    {χ : Multiplicative (I →₀ ℤ) →* Rˣ} {e : Rˣ} {k : K}
    (h : ((t.state.polynomial k).map c'.toScalar) =
      (((s.state.polynomial k).map c.toScalar).dilate
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))))⁻¹).scale e) :
    (t.state.polynomial k).degree = (s.state.polynomial k).degree := by
  simpa only [ExchangePolynomial.degree_map, ExchangePolynomial.degree_scale,
    ExchangePolynomial.degree_dilate] using congrArg ExchangePolynomial.degree h

/-- Gauge-equivalent seeds have exchange polynomials of the same degree in each direction. -/
theorem GaugeEquivalent.degree_eq (h : GaugeEquivalent s t) (k : K) :
    (t.state.polynomial k).degree = (s.state.polynomial k).degree := by
  obtain ⟨_, _, _, hH⟩ := h.exists_rescaling
  exact degree_eq_of_rescaling (hH k)

/-- Gauge-equivalent seeds have the same divided columns. -/
theorem GaugeEquivalent.dividedColumn_eq (h : GaugeEquivalent s t) (k : K) :
    t.state.dividedColumn k = s.state.dividedColumn k :=
  t.state.dividedColumn_congr h.matrix_eq (h.degree_eq k)

/-- Every seed is gauge equivalent to itself. -/
@[refl]
theorem GaugeEquivalent.refl (s : Seed c row u B) : GaugeEquivalent s s :=
  ⟨rfl, rfl, 1, fun _ ↦ 1, by simp⟩

/-- Gauge equivalence is symmetric, with the inverse character and polynomial scalars. -/
@[symm]
theorem GaugeEquivalent.symm (h : GaugeEquivalent s t) : GaugeEquivalent t s := by
  obtain ⟨χ, e, hM, hH⟩ := h.exists_rescaling
  refine ⟨h.matrix_eq.symm, h.form_eq.symm, χ⁻¹, fun k ↦ (e k)⁻¹, ?_, ?_⟩
  · intro a
    rw [hM a]
    simp
  · intro k
    rw [h.dividedColumn_eq k, hH k]
    simp

/-- Gauge equivalence is transitive, by multiplying characters and polynomial scalars. -/
@[trans]
theorem GaugeEquivalent.trans (h : GaugeEquivalent s t) (h' : GaugeEquivalent t v) :
    GaugeEquivalent s v := by
  obtain ⟨χ, e, hM, hH⟩ := h.exists_rescaling
  obtain ⟨ψ, f, hM', hH'⟩ := h'.exists_rescaling
  refine ⟨h'.matrix_eq.trans h.matrix_eq, h'.form_eq.trans h.form_eq,
    ψ * χ, fun k ↦ f k * e k, ?_, ?_⟩
  · intro a
    rw [hM' a, hM a]
    simp [mul_assoc]
  · intro k
    rw [hH' k, h.dividedColumn_eq k, hH k]
    simp [mul_comm]

/-- Realize the exchange coefficients in the scalar semiring, retaining the chart and form. -/
def toScalarSeed (s : Seed c row u B) : Seed (CoefficientSystem.trivial R) row u B where
  state := s.state.map c.toScalar
  isNormalized := ExchangeData.isNormalized_trivial _
  form := s.form
  isAlt := s.isAlt
  weights := s.weights
  compatibility := by simpa only [ExchangeData.map_exchange] using s.compatibility
  chart := s.chart

@[simp]
theorem toScalarSeed_state (s : Seed c row u B) :
    s.toScalarSeed.state = s.state.map c.toScalar := (rfl)

@[simp]
theorem toScalarSeed_form (s : Seed c row u B) : s.toScalarSeed.form = s.form := (rfl)

@[simp]
theorem toScalarSeed_weights (s : Seed c row u B) : s.toScalarSeed.weights = s.weights := (rfl)

@[simp]
theorem toScalarSeed_monomial (s : Seed c row u B) (a : I →₀ ℤ) :
    s.toScalarSeed.chart.monomial a = s.chart.monomial a := (rfl)

/-- Realizing the coefficients in the scalar system preserves the evaluated exchange element. -/
@[simp]
theorem exchangeElement_toScalarSeed (s : Seed c row u B) (k : K) :
    s.toScalarSeed.exchangeElement k = s.exchangeElement k := by
  simp only [exchangeElement_def, toScalarSeed_state, ExchangeData.map_polynomial,
    ExchangePolynomial.degree_map, CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply,
    ExchangePolynomial.coeff_map, ExchangeData.exchangeExponent_map, toScalarSeed_monomial]

/-- Realizing a seed in the scalar system is invariant under coefficient transport. -/
@[simp]
theorem toScalarSeed_mapCoefficients (s : Seed c row u B) (f : c.Hom c') :
    (s.mapCoefficients f).toScalarSeed = s.toScalarSeed := by
  refine Seed.ext ?_ ?_ fun a ↦ ?_
  · simp only [toScalarSeed_state, mapCoefficients_state, ExchangeData.map_map, f.toScalar_comp]
  · simp only [toScalarSeed_form, mapCoefficients_form]
  · simp only [toScalarSeed_monomial, mapCoefficients_monomial]

/-- Realizing the coefficients in the scalar system uses the trivial gauge. -/
theorem gaugeEquivalent_toScalarSeed (s : Seed c row u B) : GaugeEquivalent s s.toScalarSeed := by
  refine ⟨by simp, by simp, 1, fun _ ↦ 1, ?_, ?_⟩
  · simp
  · simp

private theorem character_exchangeExponent (χ : Multiplicative (I →₀ ℤ) →* Rˣ)
    (k : K) {l : ℕ} (hl : l ≤ (s.state.polynomial k).degree) :
    χ (ofAdd (s.state.exchangeExponent k l)) =
      χ (ofAdd (s.state.exchangeExponent k 0)) *
        χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))) ^ l := by
  have ha : s.state.exchangeExponent k l =
      s.state.exchangeExponent k 0 +
        (l : ℕ) • Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k) := by
    ext i
    by_cases hi : i = row k
    · simp [hi, Finsupp.coe_equivFunOnFinite_symm]
    · simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm,
        ExchangeData.exchangeExponent_apply_of_ne _ _ _ hi, Nat.cast_sub hl, Nat.sub_zero,
        Nat.cast_zero, zero_mul, zero_add, nsmul_eq_mul]
      have h := posPart_sub_negPart (s.state.dividedColumn k i)
      linear_combination (l : ℤ) * h
  rw [ha, ofAdd_add, map_mul, ofAdd_nsmul, map_pow]

/-- If the charts differ by the character `χ` and the realized exchange polynomials by
the matching dilation and unit multiple `e`, the exchange element is scaled by
`e` times the character of the exponent of the constant term. -/
theorem exchangeElement_eq_smul_of_rescaling
    (hm : t.state.exchange.matrix = s.state.exchange.matrix)
    {χ : Multiplicative (I →₀ ℤ) →* Rˣ} {e : Rˣ}
    (hM : ∀ a, t.chart.monomial a =
      Units.map (algebraMap R B) (χ (ofAdd a)) * s.chart.monomial a)
    (k : K)
    (hH : ((t.state.polynomial k).map c'.toScalar) =
      (((s.state.polynomial k).map c.toScalar).dilate
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))))⁻¹).scale e) :
    t.exchangeElement k =
      ((e * χ (ofAdd (s.state.exchangeExponent k 0)) : Rˣ) : R) • s.exchangeElement k := by
  have hd := degree_eq_of_rescaling hH
  rw [t.exchangeElement_def, s.exchangeElement_def, hd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hc := congrArg (fun H ↦ ExchangePolynomial.coeff H l) hH
  simp only [ExchangePolynomial.coeff_map, ExchangePolynomial.coeff_scale,
    ExchangePolynomial.coeff_dilate] at hc
  rw [t.state.exchangeExponent_congr hm hd, hM, character_exchangeExponent χ k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), hc]
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def,
    smul_smul, ← Units.val_pow_eq_pow_val, inv_pow]
  congr 1
  set p := χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))) ^ l
  calc
    _ = (↑(e) * ↑(χ (ofAdd (s.state.exchangeExponent k 0))) *
        c.toScalar ((s.state.polynomial k).coeff l)) * (↑p⁻¹ * ↑p) := by ring
    _ = _ := by
      rw [Units.inv_mul, mul_one]

/-- Gauge equivalence rescales each exchange element by a scalar unit. -/
theorem GaugeEquivalent.exists_exchangeElement_eq_smul (h : GaugeEquivalent s t) (k : K) :
    ∃ d : Rˣ, t.exchangeElement k = (d : R) • s.exchangeElement k := by
  obtain ⟨χ, e, hM, hH⟩ := h.exists_rescaling
  exact ⟨_, exchangeElement_eq_smul_of_rescaling h.matrix_eq hM k (hH k)⟩

/-- Both seeds admit precisely the same directions of mutation. -/
theorem GaugeEquivalent.isUnit_exchangeElement_iff (h : GaugeEquivalent s t) (k : K) :
    IsUnit (t.exchangeElement k) ↔ IsUnit (s.exchangeElement k) := by
  obtain ⟨d, hd⟩ := h.exists_exchangeElement_eq_smul k
  rw [hd, Algebra.smul_def]
  exact ((d.isUnit.map (algebraMap R B)).mul_left_iff)

/-- The zero-column admissibility condition is invariant under gauge equivalence. -/
theorem GaugeEquivalent.admissible_iff (h : GaugeEquivalent s t) :
    t.Admissible ↔ s.Admissible := by
  simp only [Seed.admissible_iff, h.matrix_eq]
  refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  have ht : ∀ i, t.state.exchange.matrix i k = 0 := by simpa only [h.matrix_eq] using hk
  rw [← t.isUnit_exchangeElement_iff_of_column_eq_zero ht,
    ← s.isUnit_exchangeElement_iff_of_column_eq_zero hk]
  exact h.isUnit_exchangeElement_iff k

/-- Scalar realization preserves the zero-column admissibility condition. -/
@[simp]
theorem admissible_toScalarSeed (s : Seed c row u B) :
    s.toScalarSeed.Admissible ↔ s.Admissible :=
  (gaugeEquivalent_toScalarSeed s).admissible_iff

/-- Every normalized monomial of a gauge-equivalent seed is a unit scalar multiple of the
corresponding monomial of the original seed. -/
theorem GaugeEquivalent.exists_monomial_eq_smul (h : GaugeEquivalent s t) (a : I →₀ ℤ) :
    ∃ r : Rˣ, (t.chart.monomial a : B) = (r : R) • (s.chart.monomial a : B) := by
  obtain ⟨χ, _, hM, _⟩ := h.exists_rescaling
  refine ⟨χ (ofAdd a), ?_⟩
  rw [hM, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def]

/-- A subalgebra containing a monomial of `s` contains the corresponding monomial of any
gauge-equivalent seed. -/
theorem GaugeEquivalent.monomial_mem_of_mem (h : GaugeEquivalent s t) {A : Subalgebra R B}
    {a : I →₀ ℤ} (ha : (s.chart.monomial a : B) ∈ A) :
    (t.chart.monomial a : B) ∈ A := by
  obtain ⟨r, hr⟩ := h.exists_monomial_eq_smul a
  rw [hr]
  exact A.smul_mem ha _

/-- A subalgebra containing the inverse of a monomial of `s` contains the inverse of the
corresponding monomial of any gauge-equivalent seed. -/
theorem GaugeEquivalent.inv_monomial_mem_of_mem (h : GaugeEquivalent s t) {A : Subalgebra R B}
    {a : I →₀ ℤ} (ha : (((s.chart.monomial a)⁻¹ : Bˣ) : B) ∈ A) :
    (((t.chart.monomial a)⁻¹ : Bˣ) : B) ∈ A := by
  rw [t.chart.monomial_inv t.isAlt]
  rw [s.chart.monomial_inv s.isAlt] at ha
  exact h.monomial_mem_of_mem ha

private theorem GaugeEquivalent.subalgebra_le (h : GaugeEquivalent s t)
    {S : Type*} [SetLike S (I →₀ ℤ)] (N : S) :
    t.chart.subalgebra N ≤ s.chart.subalgebra N := by
  rw [t.chart.subalgebra_eq_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h.monomial_mem_of_mem (s.chart.monomial_mem_subalgebra ha)

/-- Gauge-equivalent seeds generate the same chart subalgebra on any set of exponents. -/
theorem GaugeEquivalent.subalgebra_eq (h : GaugeEquivalent s t) {S : Type*}
    [SetLike S (I →₀ ℤ)] (N : S) : t.chart.subalgebra N = s.chart.subalgebra N :=
  le_antisymm (h.subalgebra_le N) (h.symm.subalgebra_le N)

/-- Gauge-equivalent charts generate the same algebra for any choice of frozen inverses. -/
theorem GaugeEquivalent.chartAlgebra_eq (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) : t.chartAlgebra S = s.chartAlgebra S := by
  rw [t.chartAlgebra_eq_subalgebra, s.chartAlgebra_eq_subalgebra, h.subalgebra_eq]

/-- Scalar realization preserves the chart algebra with any choice of frozen inverses. -/
@[simp]
theorem chartAlgebra_toScalarSeed (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSeed.chartAlgebra S = s.chartAlgebra S :=
  (gaugeEquivalent_toScalarSeed s).chartAlgebra_eq S

section Mutation

variable [DecidableEq K]

/-- For two mutation steps with matching exchange matrices and the indicated gauge rescaling,
the new coordinate at `row k` is scaled by `e` times the character of the constant-term
exponent in direction `k`. -/
theorem mutation_coordinate_eq_of_rescaling
    (hm : t.state.exchange.matrix = s.state.exchange.matrix)
    {χ : Multiplicative (I →₀ ℤ) →* Rˣ} {e : Rˣ}
    (hM : ∀ a, t.chart.monomial a =
      Units.map (algebraMap R B) (χ (ofAdd a)) * s.chart.monomial a)
    (k : K)
    (hH : ((t.state.polynomial k).map c'.toScalar) =
      (((s.state.polynomial k).map c.toScalar).dilate
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))))⁻¹).scale e)
    {s' : Seed c row u B} {t' : Seed c' row u B}
    (hs : s.IsMutation k s') (ht : t.IsMutation k t') :
    (↑(t'.chart.monomial (Finsupp.single (row k) 1)) : B) =
      ((e * χ (ofAdd (s.state.exchangeExponent k 0)) : Rˣ) : R) •
        (↑(s'.chart.monomial (Finsupp.single (row k) 1)) : B) := by
  rw [ht.coordinate_eq, hs.coordinate_eq]
  exact exchangeElement_eq_smul_of_rescaling hm hM k hH

private theorem mutation_monomial_eq_of_rescaling
    (hm : t.state.exchange.matrix = s.state.exchange.matrix) (hf : t.form = s.form)
    {χ : Multiplicative (I →₀ ℤ) →* Rˣ}
    (hM : ∀ a, t.chart.monomial a =
      Units.map (algebraMap R B) (χ (ofAdd a)) * s.chart.monomial a)
    (k : K) (hd : (t.state.polynomial k).degree = (s.state.polynomial k).degree)
    {d : Rˣ} (he : t.exchangeElement k = (d : R) • s.exchangeElement k)
    (hs : IsUnit (s.exchangeElement k)) (ht : IsUnit (t.exchangeElement k))
    (a : I →₀ ℤ) :
    (t.mutation k ht).chart.monomial a =
      Units.map (algebraMap R B) (χ.updateFinsuppGenerator (row k) d (ofAdd a)) *
        (s.mutation k hs).chart.monomial a := by
  have hunit : ht.unit = Units.map (algebraMap R B) d * hs.unit := by
    apply Units.ext
    simpa [Algebra.smul_def] using he
  have hcomm : Commute (Units.map (algebraMap R B) d) hs.unit :=
    (commute_map_iff (f := Units.coeHom B) Units.val_injective).mp
      (Algebra.commute_algebraMap_left (d : R) (hs.unit : B))
  have hform : t.form (t.state.exchangeExponent k 0) (a.erase (row k)) =
      s.form (s.state.exchangeExponent k 0) (a.erase (row k)) := by
    rw [hf, t.state.exchangeExponent_congr hm hd]
  rw [mutation_chart_monomial, mutation_chart_monomial, hform, hunit, hM,
    hcomm.mul_zpow, MonoidHom.updateFinsuppGenerator_apply, map_mul, ← map_zpow]
  -- Collect the central factors into a single scalar acting on the ordered monomial product.
  apply Units.ext
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def,
    Algebra.mul_smul_comm, smul_smul, mul_assoc, mul_left_comm, mul_comm]

private theorem mutationCharacter_dividedColumn_self (s : Seed c row u B)
    (χ : Multiplicative (I →₀ ℤ) →* Rˣ) (k : K) (d : Rˣ) :
    χ.updateFinsuppGenerator (row k) d
      (ofAdd (Finsupp.equivFunOnFinite.symm ((s.state.mutation c k).dividedColumn k))) =
      (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))))⁻¹ := by
  have hcol : Finsupp.equivFunOnFinite.symm ((s.state.mutation c k).dividedColumn k) =
      -Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k) := by
    ext i
    simp [Finsupp.coe_equivFunOnFinite_symm]
  rw [MonoidHom.updateFinsuppGenerator_apply, hcol, Finsupp.erase_of_notMem_support (by simp)]
  simp [ofAdd_neg]

private theorem mutationCharacter_dividedColumn_of_ne (s : Seed c row u B)
    (χ : Multiplicative (I →₀ ℤ) →* Rˣ) (e : Rˣ) {k j : K} (hj : j ≠ k) :
    let b := s.state.dividedColumn j (row k)
    let d := e * χ (ofAdd (s.state.exchangeExponent k 0))
    χ.updateFinsuppGenerator (row k) d
      (ofAdd (Finsupp.equivFunOnFinite.symm ((s.state.mutation c k).dividedColumn j))) =
      χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn j))) *
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn k))) ^
          (s.state.polynomial k).degree) ^ b⁺ *
        (e ^ b)⁻¹ := by
  dsimp only
  rw [MonoidHom.updateFinsuppGenerator_apply, s.state.dividedColumn_mutation_erase c hj]
  simp only [ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, Finsupp.coe_equivFunOnFinite_symm,
    ExchangeData.dividedColumn_mutation_row, zpow_neg, mul_zpow, mul_inv_rev, zpow_mul,
    zpow_natCast, map_pow]
  group
  simp [zpow_neg, mul_assoc, mul_left_comm, mul_comm]

private theorem exists_mutation_polynomial_rescaling
    (hm : t.state.exchange.matrix = s.state.exchange.matrix)
    {χ : Multiplicative (I →₀ ℤ) →* Rˣ} {e : K → Rˣ}
    (hH : ∀ j, ((t.state.polynomial j).map c'.toScalar) =
      (((s.state.polynomial j).map c.toScalar).dilate
        (χ (ofAdd (Finsupp.equivFunOnFinite.symm (s.state.dividedColumn j))))⁻¹).scale (e j))
    (k j : K) :
    let d := e k * χ (ofAdd (s.state.exchangeExponent k 0))
    ∃ f : Rˣ, (((t.state.mutation c' k).polynomial j).map c'.toScalar) =
      ((((s.state.mutation c k).polynomial j).map c.toScalar).dilate
        (χ.updateFinsuppGenerator (row k) d
          (ofAdd (Finsupp.equivFunOnFinite.symm ((s.state.mutation c k).dividedColumn j))))⁻¹).scale
        f := by
  dsimp only
  by_cases hj : j = k
  · subst j
    rw [mutationCharacter_dividedColumn_self]
    simp only [ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_self,
      ExchangePolynomial.map_reverse, inv_inv]
    rw [hH k, ExchangePolynomial.reverse_scale, ExchangePolynomial.reverse_dilate,
      inv_inv, ExchangePolynomial.scale_scale]
    exact ⟨_, rfl⟩
  · -- The character change on the new column compensates for the changed endpoint factors.
    rw [ExchangeData.mutation_polynomial, ExchangeData.mutation_polynomial,
      t.state.map_mutatedPolynomial_of_ne c'.toScalar c' hj,
      s.state.map_mutatedPolynomial_of_ne c.toScalar c hj,
      t.state.dividedColumn_congr hm (degree_eq_of_rescaling (hH j)), hH k, hH j,
      mutationCharacter_dividedColumn_of_ne s χ _ hj]
    simp only [ExchangePolynomial.dilationFactor_scale, ExchangePolynomial.dilationFactor_dilate,
      ExchangePolynomial.dilate_scale, ExchangePolynomial.dilate_dilate,
      ExchangePolynomial.scale_scale, ExchangePolynomial.degree_map]
    set m := Units.map c'.toScalar.toMonoidHom _
    set n := Units.map c.toScalar.toMonoidHom _
    refine ⟨m * e j * n⁻¹, ?_⟩
    congr 1
    · congr 1
      simp only [inv_pow, inv_zpow]
      group
      simp only [mul_assoc, mul_left_comm, mul_comm]
    · group

/-- Admitted mutation in the same direction preserves gauge equivalence, including when
the two coefficient systems use different normalizers. -/
theorem GaugeEquivalent.mutation (h : GaugeEquivalent s t) (k : K)
    (hs : IsUnit (s.exchangeElement k)) (ht : IsUnit (t.exchangeElement k)) :
    GaugeEquivalent (s.mutation k hs) (t.mutation k ht) := by
  obtain ⟨χ, e, hM, hH⟩ := h.exists_rescaling
  let d := e k * χ (ofAdd (s.state.exchangeExponent k 0))
  have he : t.exchangeElement k = (d : R) • s.exchangeElement k :=
    exchangeElement_eq_smul_of_rescaling h.matrix_eq hM k (hH k)
  refine ⟨?_, ?_, χ.updateFinsuppGenerator (row k) d, ?_⟩
  · simp only [mutation_state, ExchangeData.mutation_exchange,
      ExchangeMatrix.mutation_matrix, h.matrix_eq]
  · apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
    simp only [← formMatrix_def, formMatrix_mutation, h.matrix_eq]
    rw [formMatrix_def t, h.form_eq, ← formMatrix_def s]
  · choose f hf using exists_mutation_polynomial_rescaling h.matrix_eq hH k
    exact ⟨f, mutation_monomial_eq_of_rescaling h.matrix_eq h.form_eq hM k
      (degree_eq_of_rescaling (hH k)) he hs ht,
      by simpa only [mutation_state] using hf⟩

/-- A mutation step for either seed can be matched by a mutation step for a gauge-equivalent
seed, with gauge-equivalent outputs. -/
theorem GaugeEquivalent.exists_isMutation (h : GaugeEquivalent s t) {k : K}
    {s' : Seed c row u B} (hs : s.IsMutation k s') :
    ∃ t', t.IsMutation k t' ∧ GaugeEquivalent s' t' := by
  have ht := (h.isUnit_exchangeElement_iff k).mpr hs.isUnit_exchangeElement
  exact ⟨_, t.isMutation_mutation k ht, hs.eq_mutation ▸ h.mutation k _ ht⟩

end Mutation

section ClusterAlgebra

variable [DecidableEq K] {s' : Seed c row u B}

/-- Gauge equivalence matches every reachable seed along the same mutation path. -/
theorem GaugeEquivalent.exists_reachable (h : GaugeEquivalent s t)
    (hs : s.Reachable s') :
    ∃ t', t.Reachable t' ∧ GaugeEquivalent s' t' :=
  hs.exists_of_lift_isMutation GaugeEquivalent h fun _ _ _ _ ha hstep ↦
    let ⟨b, hab, hb⟩ := ha.exists_isMutation hstep
    ⟨b, hab.step, hb⟩

private theorem GaugeEquivalent.upperBound_le (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.upperBound S ≤ s.upperBound S := by
  refine le_upperBound_iff.mpr ⟨?_, fun k s' hs' ↦ ?_⟩
  · rw [← h.chartAlgebra_eq S]
    exact t.upperBound_le_chartAlgebra S
  · obtain ⟨t', ht', hs't'⟩ := h.exists_isMutation hs'
    rw [← hs't'.chartAlgebra_eq S]
    exact ht'.upperBound_le_chartAlgebra S

/-- Gauge-equivalent seeds have the same one-step upper bound. -/
theorem GaugeEquivalent.upperBound_eq (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.upperBound S = s.upperBound S :=
  le_antisymm (h.upperBound_le S) (h.symm.upperBound_le S)

omit [DecidableEq K] in
private theorem GaugeEquivalent.frozenAlgebra_le (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.frozenAlgebra S ≤ s.frozenAlgebra S :=
  (t.frozenAlgebra_le_iff S _).mpr
    ⟨fun j ↦ h.monomial_mem_of_mem (s.frozen_coordinate_mem_frozenAlgebra S j),
     fun _ hj ↦ h.inv_monomial_mem_of_mem (s.inv_frozen_mem_frozenAlgebra S hj)⟩

omit [DecidableEq K] in
/-- Gauge-equivalent seeds have the same frozen algebra. -/
theorem GaugeEquivalent.frozenAlgebra_eq (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.frozenAlgebra S = s.frozenAlgebra S :=
  le_antisymm (h.frozenAlgebra_le S) (h.symm.frozenAlgebra_le S)

private theorem GaugeEquivalent.clusterAlgebra_le (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.clusterAlgebra S ≤ s.clusterAlgebra S := by
  refine (t.clusterAlgebra_le_iff S _).mpr ⟨fun t' ht' k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨s', hs', hs't'⟩ := h.symm.exists_reachable ht'
    exact hs't'.symm.monomial_mem_of_mem (mutable_coordinate_mem_clusterAlgebra hs' S k)
  · exact s.frozenAlgebra_le_clusterAlgebra S
      (h.frozenAlgebra_eq S ▸ t.frozen_coordinate_mem_frozenAlgebra S j)
  · exact s.frozenAlgebra_le_clusterAlgebra S
      (h.frozenAlgebra_eq S ▸ t.inv_frozen_mem_frozenAlgebra S hj)

/-- Gauge-equivalent seeds generate the same cluster algebra over the common scalar semiring. -/
theorem GaugeEquivalent.clusterAlgebra_eq (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.clusterAlgebra S = s.clusterAlgebra S :=
  le_antisymm (h.clusterAlgebra_le S) (h.symm.clusterAlgebra_le S)

private theorem GaugeEquivalent.upperClusterAlgebra_le (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.upperClusterAlgebra S ≤ s.upperClusterAlgebra S := by
  refine le_upperClusterAlgebra_iff.mpr fun s' hs' ↦ ?_
  obtain ⟨t', ht', hs't'⟩ := h.exists_reachable hs'
  rw [← hs't'.chartAlgebra_eq S]
  exact t.upperClusterAlgebra_le_chartAlgebra ht' S

/-- Gauge-equivalent seeds have the same upper cluster algebra over the common scalar
semiring. -/
theorem GaugeEquivalent.upperClusterAlgebra_eq (h : GaugeEquivalent s t)
    (S : Set {i : I // i ∉ Set.range row}) :
    t.upperClusterAlgebra S = s.upperClusterAlgebra S :=
  le_antisymm (h.upperClusterAlgebra_le S) (h.symm.upperClusterAlgebra_le S)

/-- Scalar realization preserves the one-step upper bound. -/
@[simp]
theorem upperBound_toScalarSeed (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSeed.upperBound S = s.upperBound S :=
  (gaugeEquivalent_toScalarSeed s).upperBound_eq S

omit [DecidableEq K] in
/-- Scalar realization preserves the frozen algebra. -/
@[simp]
theorem frozenAlgebra_toScalarSeed (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSeed.frozenAlgebra S = s.frozenAlgebra S :=
  (gaugeEquivalent_toScalarSeed s).frozenAlgebra_eq S

/-- Scalar realization preserves the cluster algebra. -/
@[simp]
theorem clusterAlgebra_toScalarSeed (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSeed.clusterAlgebra S = s.clusterAlgebra S :=
  (gaugeEquivalent_toScalarSeed s).clusterAlgebra_eq S

/-- Scalar realization preserves the upper cluster algebra. -/
@[simp]
theorem upperClusterAlgebra_toScalarSeed (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.toScalarSeed.upperClusterAlgebra S = s.upperClusterAlgebra S :=
  (gaugeEquivalent_toScalarSeed s).upperClusterAlgebra_eq S

end ClusterAlgebra

end TauCeti.Seed
