/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange

import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Cluster.BasedChart.Subalgebra
import TauCeti.Algebra.Cluster.Replacement

/-!
# Replacement in interacting polynomial seed exchanges

For two directions with a positive interaction, the summand at the leading endpoint of the
first exchange is its unique term of degree zero in the second coordinate. Substituting
that summand for the first mutated coordinate in the second exchange matches the original
exchange in the second direction up to a common Laurent monomial and scalar. The scalar
includes the dilation of the second exchange polynomial. The difference between the actual
exchange powers and the powers of the leading term is divisible on the left by the second
coordinate after clearing the first coordinate's denominator.

The resulting membership theorem is
`Seed.IsMutation.exchangeElement_mem_of_matrix_row_pos`.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Lemma 5.8, for binary
  exchange. The coefficient propagation for polynomial exchanges follows
  T. Nakanishi, *Structure of seeds in generalized cluster algebras*, §2.
-/

public section

open scoped Int

namespace TauCeti

namespace ExchangeData

variable {R I K : Type*} [CommSemiring R] [Finite I] [DecidableEq I] [DecidableEq K]
  {row : K ↪ I} {d : ExchangeData R row} {k j : K}

omit [DecidableEq K] in
/-- Substitution of the leading monomial for the selected coordinate, on exponents. -/
private noncomputable def replaceExponent (d : ExchangeData R row) (k : K) (a : I →₀ ℤ) :
    I →₀ ℤ :=
  a.erase (row k) + a (row k) • d.exchangeExponent k (d.polynomial k).degree

omit [DecidableEq I] [DecidableEq K] in
private theorem replaceExponent_apply_row (d : ExchangeData R row) (k : K) (a : I →₀ ℤ) :
    replaceExponent d k a (row k) = -a (row k) := by
  simp [replaceExponent]

omit [DecidableEq I] [DecidableEq K] in
private theorem replaceExponent_apply_of_ne (d : ExchangeData R row) (k : K) (a : I →₀ ℤ)
    {i : I} (hi : i ≠ row k) :
    replaceExponent d k a i = a i + a (row k) * (d.exchange.matrix i k)⁺ := by
  simp [replaceExponent, Finsupp.erase_ne hi, hi]

private theorem replacement_shift (c : CoefficientSystem R R) (hj : j ≠ k)
    (h : 0 < d.dividedColumn j (row k)) {l : ℕ} (hl : l ≤ (d.polynomial j).degree) :
    replaceExponent d k ((d.mutation c k).exchangeExponent j l) - d.exchangeExponent j l =
      replaceExponent d k ((d.mutation c k).exchangeExponent j 0) - d.exchangeExponent j 0 := by
  have hl' : l ≤ ((d.mutation c k).polynomial j).degree := by simpa using hl
  -- Substitution changes the exponent in the selected row to the negative of its new value.
  -- In each other row its added term cancels the slope change from matrix mutation.
  ext i
  simp only [Finsupp.sub_apply]
  by_cases hi : i = row k
  · subst i
    simp only [replaceExponent_apply_row, exchangeExponent_apply_eq_zero_add _ _ hl,
      exchangeExponent_apply_eq_zero_add _ _ hl', dividedColumn_mutation_row]
    ring
  · have hcol : (d.mutation c k).dividedColumn j i = d.dividedColumn j i +
        (d.polynomial k).degree * (d.dividedColumn k i)⁺ * d.dividedColumn j (row k) := by
      simp [dividedColumn_mutation, hi, hj, posPart_eq_self.mpr h.le, negPart_eq_zero.mpr h.le]
    have hpos :
        ((d.polynomial k).degree : ℤ) * (d.dividedColumn k i)⁺ = (d.exchange.matrix i k)⁺ := by
      rw [← d.exchangeExponent_degree_apply_of_ne k hi, d.exchangeExponent_apply_of_ne k _ hi,
        Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    simp only [replaceExponent_apply_of_ne _ _ _ hi,
      exchangeExponent_apply_eq_zero_add _ _ hl, exchangeExponent_apply_eq_zero_add _ _ hl',
      dividedColumn_mutation_row, hcol, hpos]
    ring

private theorem replacement_shift_apply_second (c : CoefficientSystem R R) (hj : j ≠ k)
    (h : 0 < d.dividedColumn j (row k)) :
    (replaceExponent d k ((d.mutation c k).exchangeExponent j 0) -
      d.exchangeExponent j 0) (row j) = 0 := by
  have hz : (d.exchange.matrix (row j) k)⁺ = 0 := by
    rw [← d.mul_dividedColumn k (row j)]
    exact posPart_eq_zero.mpr
      (mul_nonpos_of_nonneg_of_nonpos (d.degree_pos_int k).le
        ((d.dividedColumn_row_pos_iff j k).mp h).le)
  simp [replaceExponent_apply_of_ne _ _ _ (row.injective.ne hj), hz]

end ExchangeData

namespace Seed

section Semiring

variable {R I K B : Type*} [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K]
  [Semiring B] [Algebra R B] {row : K ↪ I} {u : Rˣ}
  {s t : Seed (CoefficientSystem.trivial R) row u B} {k j : K}

private noncomputable abbrev exchangeTerm (s : Seed (CoefficientSystem.trivial R) row u B)
    (j : K) (l : ℕ) : B :=
  (s.state.polynomial j).coeff l • (s.chart.monomial (s.state.exchangeExponent j l) : B)

/-- The leading summand of the polynomial exchange, before adding the lower terms. -/
private noncomputable abbrev leadingExchangeTerm (s : Seed (CoefficientSystem.trivial R) row u B)
    (k : K) : B :=
  exchangeTerm s k (s.state.polynomial k).degree

private noncomputable def replacementCoeff (s : Seed (CoefficientSystem.trivial R) row u B)
    (k : K) (a : I →₀ ℤ) : B :=
  ((u ^ (-(a (row k) * s.form (s.state.exchangeExponent k (s.state.polynomial k).degree)
      (a.erase (row k)))) : Rˣ) : R) • (s.chart.monomial (a.erase (row k)) : B)

private theorem exchangeElement_pow_mul_replacementCoeff (h : s.IsMutation k t)
    {a : I →₀ ℤ} {m : ℕ} (hm : a (row k) = m) :
    s.exchangeElement k ^ m * replacementCoeff s k a = (t.chart.monomial a : B) := by
  have hform := s.form_exchangeExponent_eq_of_apply_eq_zero k
    (Nat.zero_le (s.state.polynomial k).degree) le_rfl (a := a.erase (row k)) Finsupp.erase_same
  rw [h.eq_mutation, s.mutation_chart_monomial k h.isUnit_exchangeElement a, hform, hm]
  simp only [replacementCoeff, hm, zpow_natCast, IsUnit.unit_spec,
    Algebra.smul_def, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    Units.val_pow_eq_pow_val, mul_assoc]
  rw [← mul_assoc, ← Algebra.commutes, mul_assoc]

omit [DecidableEq K] in
private theorem leadingExchangeTerm_pow_mul_replacementCoeff
    (s : Seed (CoefficientSystem.trivial R) row u B) (k : K)
    {a : I →₀ ℤ} {m : ℕ} (hm : a (row k) = m) :
    s.leadingExchangeTerm k ^ m * replacementCoeff s k a =
      (s.state.polynomial k).coeff (s.state.polynomial k).degree ^ m •
        (s.chart.monomial (s.state.replaceExponent k a) : B) := by
  classical
  have hpair (b : I →₀ ℤ) :
      s.form (m • s.state.exchangeExponent k (s.state.polynomial k).degree) b =
        (m : ℤ) * s.form (s.state.exchangeExponent k (s.state.polynomial k).degree) b := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hexp :
      m • s.state.exchangeExponent k (s.state.polynomial k).degree + a.erase (row k) =
        s.state.replaceExponent k a := by
    rw [ExchangeData.replaceExponent, hm, Nat.cast_smul_eq_nsmul, add_comm]
  simp only [leadingExchangeTerm, exchangeTerm, smul_pow, s.chart.val_monomial_pow s.isAlt,
    replacementCoeff, smul_mul_assoc, mul_smul_comm, s.chart.val_monomial_mul, hm, hpair, hexp]
  rw [smul_comm ((u ^ (-(↑m * s.form _ _)) : Rˣ) : R)]
  simp only [← Units.smul_def, zpow_neg, inv_smul_smul]

private theorem replacement_exponents (h : s.IsMutation k t) (hj : j ≠ k)
    (hp : 0 < s.state.dividedColumn j (row k)) {l : ℕ}
    (hl : l ≤ (s.state.polynomial j).degree) :
    let b := (s.state.dividedColumn j (row k)).toNat
    s.state.exchangeExponent j l (row k) = (l * b : ℕ) ∧
      t.state.exchangeExponent j l (row k) = ((s.state.polynomial j).degree * b - l * b : ℕ) := by
  dsimp only
  have hr := row.injective.ne hj.symm
  have hb := Int.toNat_of_nonneg hp.le
  constructor
  · simp [s.state.exchangeExponent_apply_of_ne j l hr, posPart_eq_self.mpr hp.le,
      negPart_eq_zero.mpr hp.le, hb]
  · have hn := Nat.mul_le_mul_right (s.state.dividedColumn j (row k)).toNat hl
    simp only [h.state_eq, ExchangeData.exchangeExponent_apply_of_ne _ _ _ hr,
      ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial,
      ExchangeData.dividedColumn_mutation_row, posPart_eq_zero.mpr (neg_nonpos.mpr hp.le),
      negPart_neg, posPart_eq_self.mpr hp.le, mul_zero, zero_add, Nat.cast_sub hn, Nat.cast_mul,
      hb, Nat.cast_sub hl]
    ring

private theorem coeff_mutation_eq_leading_pow (h : s.IsMutation k t) (hj : j ≠ k)
    (hp : 0 < s.state.dividedColumn j (row k)) (l : ℕ) :
    (t.state.polynomial j).coeff l =
      (s.state.polynomial k).coeff (s.state.polynomial k).degree ^
        (l * (s.state.dividedColumn j (row k)).toNat) * (s.state.polynomial j).coeff l := by
  simp only [h.state_eq, ExchangeData.mutation_polynomial,
    ExchangeData.mutatedPolynomial_of_ne _ _ hj, CoefficientSystem.trivial_normalize,
    ExchangePolynomial.coeff_dilate, ExchangePolynomial.dilationFactor_of_nonneg _ hp.le]
  rw [← Int.toNat_of_nonneg hp.le, zpow_natCast, Int.toNat_natCast,
    Units.val_pow_eq_pow_val, ExchangePolynomial.coe_leadingUnit, ← pow_mul, mul_comm _ l]

private theorem leading_substitution (h : s.IsMutation k t) (hj : j ≠ k)
    (hp : 0 < s.state.dividedColumn j (row k)) {l : ℕ}
    (hl : l ≤ (s.state.polynomial j).degree) :
    let b := (s.state.dividedColumn j (row k)).toNat
    let N := (s.state.polynomial j).degree * b
    let a := t.state.exchangeExponent j l
    s.leadingExchangeTerm k ^ (N - l * b) *
        ((t.state.polynomial j).coeff l • replacementCoeff s k a) =
      let δ := s.state.replaceExponent k (t.state.exchangeExponent j 0) -
        s.state.exchangeExponent j 0
      let q := (s.state.polynomial k).coeff (s.state.polynomial k).degree ^ N *
        ((u ^ (-s.form δ (s.state.exchangeExponent j 0)) : Rˣ) : R)
      (q • (s.chart.monomial δ : B)) * exchangeTerm s j l := by
  dsimp only
  set b := (s.state.dividedColumn j (row k)).toNat
  set N := (s.state.polynomial j).degree * b
  set a := t.state.exchangeExponent j l
  set δ := s.state.replaceExponent k (t.state.exchangeExponent j 0) - s.state.exchangeExponent j 0
  have ha := (replacement_exponents h hj hp hl).2
  have hN : l * b ≤ N := Nat.mul_le_mul_right b hl
  have hshift : s.state.replaceExponent k a = δ + s.state.exchangeExponent j l := by
    apply eq_add_of_sub_eq
    simpa only [a, δ, h.state_eq] using
      ExchangeData.replacement_shift (CoefficientSystem.trivial R) hj hp hl
  have hδ : δ (row j) = 0 := by
    simpa only [δ, h.state_eq] using
      ExchangeData.replacement_shift_apply_second (CoefficientSystem.trivial R) hj hp
  -- Since the shift avoids the second row, the twisting phase is the same at every degree.
  have hpair : s.form δ (s.state.exchangeExponent j l) =
      s.form δ (s.state.exchangeExponent j 0) := by
    rw [← neg_inj, s.isAlt.neg_eq, s.isAlt.neg_eq]
    exact s.form_exchangeExponent_eq_of_apply_eq_zero j hl (Nat.zero_le _) hδ
  calc
    s.leadingExchangeTerm k ^ (N - l * b) *
        ((t.state.polynomial j).coeff l • replacementCoeff s k a)
      = (t.state.polynomial j).coeff l •
          (s.leadingExchangeTerm k ^ (N - l * b) * replacementCoeff s k a) := by
          rw [mul_smul_comm]
    _ = ((s.state.polynomial k).coeff (s.state.polynomial k).degree ^ N *
          (s.state.polynomial j).coeff l) •
          (s.chart.monomial (δ + s.state.exchangeExponent j l) : B) := by
          rw [leadingExchangeTerm_pow_mul_replacementCoeff s k ha,
            coeff_mutation_eq_leading_pow h hj hp, smul_smul, mul_right_comm,
            pow_mul_pow_sub _ hN, hshift]
    _ = (((s.state.polynomial k).coeff (s.state.polynomial k).degree ^ N *
          ((u ^ (-s.form δ (s.state.exchangeExponent j 0)) : Rˣ) : R)) •
            (s.chart.monomial δ : B)) * exchangeTerm s j l := by
          simp only [exchangeTerm, smul_mul_assoc, mul_smul_comm, s.chart.val_monomial_mul, hpair,
            ← smul_smul]
          rw [smul_comm ((u ^ (-s.form δ (s.state.exchangeExponent j 0)) : Rˣ) : R)]
          simp only [← Units.smul_def, zpow_neg, smul_inv_smul]
          simp only [smul_smul, mul_comm]

omit [DecidableEq K] in
private theorem monomial_mul_exchangeTerm_mul_monomial_mem
    (s : Seed (CoefficientSystem.trivial R) row u B) {S : Type*} [SetLike S (I →₀ ℤ)]
    {N : S} (j : K) (l : ℕ) {a b : I →₀ ℤ}
    (hmem : a + (s.state.exchangeExponent j l + b) ∈ N) :
    (s.chart.monomial a : B) * (exchangeTerm s j l * s.chart.monomial b) ∈
      s.chart.subalgebra N := by
  simp only [exchangeTerm, smul_mul_assoc, mul_smul_comm, s.chart.val_monomial_mul, smul_smul]
  exact (s.chart.subalgebra N).smul_mem (s.chart.monomial_mem_subalgebra hmem) _

end Semiring

section DivisionRing

variable {R I K D : Type*} [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
  [DivisionRing D] [Algebra R D] {row : K ↪ I} {u : Rˣ}
  {p q : Seed (CoefficientSystem.trivial R) row u D} {k j : K}

/-- Exponents vanishing at both mutable rows `row k` and `row j`. -/
private noncomputable abbrev pairLattice (row : K ↪ I) (k j : K) : AddSubgroup (I →₀ ℤ) :=
  (Finsupp.applyAddHom (row k)).ker ⊓ (Finsupp.applyAddHom (row j)).ker

/-- Exponents vanishing at `row k` and nonnegative at `row j`. -/
private noncomputable abbrev pairHalfspace (row : K ↪ I) (k j : K) : AddSubmonoid (I →₀ ℤ) :=
  (Finsupp.applyAddHom (row k)).ker.toAddSubmonoid ⊓
    (AddSubmonoid.nonneg ℤ).comap (Finsupp.applyAddHom (row j))

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
private theorem mem_pairLattice {a : I →₀ ℤ} :
    a ∈ pairLattice row k j ↔ a (row k) = 0 ∧ a (row j) = 0 := by
  simp [pairLattice]

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
private theorem mem_pairHalfspace {a : I →₀ ℤ} :
    a ∈ pairHalfspace row k j ↔ a (row k) = 0 ∧ 0 ≤ a (row j) := by
  simp [pairHalfspace]

omit [DecidableEq K] in
private theorem pairHalfspace_le_closure (p : Seed (CoefficientSystem.trivial R) row u D) :
    (p.chart.subalgebra (pairHalfspace row k j)).toSubring ≤
      Subring.closure (insert (p.chart.monomial (Finsupp.single (row j) 1) : D)
        (p.chart.subalgebra (pairLattice row k j) : Set D)) := by
  have off_row {a : I →₀ ℤ} (ha : a ∈ pairHalfspace row k j)
      {i : I} (hi : a i ≠ 0) : i ≠ row k := fun heq ↦ hi (heq ▸ (mem_pairHalfspace.mp ha).1)
  exact p.chart.toSubring_subalgebra_le_closure_coordinate p.isAlt (pairHalfspace row k j)
    (pairLattice row k j) (row j) (fun _ ha ↦ (mem_pairHalfspace.mp ha).2)
    (fun _ ha i hij hi ↦ mem_pairLattice.mpr (by simp [off_row ha hi.ne', hij]))
    (fun _ ha i hij hi ↦ mem_pairLattice.mpr (by simp [off_row ha hi.ne, hij]))

omit [DecidableEq K] in
private theorem first_exchange_exponent_support (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (l : ℕ) :
    p.state.exchangeExponent k l (row j) = ((p.state.polynomial k).degree - l : ℕ) *
      (p.state.dividedColumn k (row j))⁻ := by
  have hj := p.state.ne_of_dividedColumn_row_ne_zero hp.ne'
  have hneg := (p.state.dividedColumn_row_pos_iff j k).mp hp
  rw [p.state.exchangeExponent_apply_of_ne k l (row.injective.ne hj),
    posPart_eq_zero.mpr hneg.le, mul_zero, zero_add]

omit [DecidableEq K] in
private theorem exchangeTerm_mul_coordinate_mem (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (l : ℕ) :
    exchangeTerm p k l * p.chart.monomial (Finsupp.single (row k) 1) ∈
      p.chart.subalgebra (pairHalfspace row k j) := by
  have hj := p.state.ne_of_dividedColumn_row_ne_zero hp.ne'
  simpa only [BasedChart.monomial_zero, Units.val_one, one_mul] using
    monomial_mul_exchangeTerm_mul_monomial_mem p k l (a := 0) (b := Finsupp.single (row k) 1)
      (mem_pairHalfspace.mpr (by simp [row.injective.ne hj, first_exchange_exponent_support p hp l,
        mul_nonneg (Int.natCast_nonneg _) (negPart_nonneg (p.state.dividedColumn k (row j)))]))

omit [DecidableEq K] in
private theorem inv_mul_exchangeTerm_mul_coordinate_mem
    (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) {l : ℕ}
    (hl : l < (p.state.polynomial k).degree) :
    (p.chart.monomial (Finsupp.single (row j) 1) : D)⁻¹ *
        (exchangeTerm p k l * p.chart.monomial (Finsupp.single (row k) 1)) ∈
      p.chart.subalgebra (pairHalfspace row k j) := by
  have hj := p.state.ne_of_dividedColumn_row_ne_zero hp.ne'
  rw [p.chart.val_monomial_inv p.isAlt]
  refine monomial_mul_exchangeTerm_mul_monomial_mem p k l ?_
  have hdeg : 0 < ((p.state.polynomial k).degree - l : ℕ) := Nat.sub_pos_of_lt hl
  have hn := (p.state.dividedColumn_row_pos_iff j k).mp hp
  have h1 : (1 : ℤ) ≤ (((p.state.polynomial k).degree - l : ℕ) : ℤ) *
      (p.state.dividedColumn k (row j))⁻ := by
    rw [negPart_eq_neg.mpr hn.le]
    exact Int.add_one_le_of_lt (mul_pos (Int.natCast_pos.mpr hdeg) (neg_pos.mpr hn))
  refine mem_pairHalfspace.mpr ⟨by simp [row.injective.ne hj.symm], ?_⟩
  simpa [row.injective.ne hj, first_exchange_exponent_support p hp l, neg_add_eq_sub, sub_nonneg]
    using h1

omit [DecidableEq K] in
private theorem first_exchange_defect (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) :
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
    let P := p.chart.subalgebra (pairHalfspace row k j)
    p.exchangeElement k * x ∈ P ∧ p.leadingExchangeTerm k * x ∈ P ∧
      z⁻¹ * (p.exchangeElement k * x - p.leadingExchangeTerm k * x) ∈ P := by
  dsimp only
  set x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  constructor
  · simp only [Seed.exchangeElement_def, CoefficientSystem.trivial_toScalar,
      MonoidWithZeroHom.id_apply, Finset.sum_mul]
    exact Subalgebra.sum_mem _ fun l _ ↦ exchangeTerm_mul_coordinate_mem p hp l
  constructor
  · exact exchangeTerm_mul_coordinate_mem p hp _
  · have hsum : p.exchangeElement k * x - p.leadingExchangeTerm k * x =
        ∑ l ∈ Finset.range (p.state.polynomial k).degree, exchangeTerm p k l * x := by
      rw [Seed.exchangeElement_def, Finset.sum_range_succ]
      simp only [CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, add_mul,
        Finset.sum_mul]
      exact add_sub_cancel_right _ _
    rw [hsum, Finset.mul_sum]
    exact Subalgebra.sum_mem _ fun l hl ↦
      inv_mul_exchangeTerm_mul_coordinate_mem p hp (Finset.mem_range.mp hl)

omit [DecidableEq K] in
private theorem inv_mul_power_defect_mem (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (n : ℕ) :
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
    z⁻¹ * (p.exchangeElement k ^ n * x ^ n - p.leadingExchangeTerm k ^ n * x ^ n) ∈
      p.chart.subalgebra (pairHalfspace row k j) := by
  dsimp only
  set x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  set z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
  let P := p.chart.subalgebra (pairHalfspace row k j)
  let y := p.exchangeElement k
  let g := p.leadingExchangeTerm k
  obtain ⟨he, hf, hef⟩ := first_exchange_defect p hp
  have hx : x ≠ 0 := Units.ne_zero _
  have hz : z ≠ 0 := Units.ne_zero _
  have conj_x {v : D} (hv : v ∈ P) : x⁻¹ * v * x ∈ P := by
    simpa only [Units.val_inv_eq_inv_val] using
      p.chart.monomial_inv_mul_mul_mem_subalgebra (Finsupp.single (row k) 1) hv
  have shift (a : D) (m : ℕ) :
      a ^ (m + 1) * x ^ (m + 1) = (a * x) * (x⁻¹ * (a ^ m * x ^ m) * x) := by
    rw [pow_succ' a, pow_succ x]
    simp only [mul_assoc, mul_inv_cancel_left₀ hx]
  have hg (m : ℕ) : g ^ m * x ^ m ∈ P := by
    induction m with
    | zero => simp
    | succ m ih => rw [shift]; exact P.mul_mem hf (conj_x ih)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shift, shift]
    have hn : z⁻¹ * (x⁻¹ * (y ^ n * x ^ n - g ^ n * x ^ n) * x) ∈ P := by
      simpa only [Units.val_inv_eq_inv_val] using p.chart.monomial_inv_mul_conj_mem_subalgebra
        (N := pairHalfspace row k j) (Finsupp.single (row k) 1) (Finsupp.single (row j) 1)
        (v := y ^ n * x ^ n - g ^ n * x ^ n)
        (by simpa only [Units.val_inv_eq_inv_val] using ih)
    have hzE : z⁻¹ * (y * x) * z ∈ P := by
      simpa only [Units.val_inv_eq_inv_val] using
        p.chart.monomial_inv_mul_mul_mem_subalgebra (Finsupp.single (row j) 1) he
    have hstep : z⁻¹ * (y * x * (x⁻¹ * (y ^ n * x ^ n) * x) -
        g * x * (x⁻¹ * (g ^ n * x ^ n) * x)) =
        (z⁻¹ * (y * x) * z) * (z⁻¹ * (x⁻¹ * (y ^ n * x ^ n - g ^ n * x ^ n) * x)) +
          (z⁻¹ * (y * x - g * x)) * (x⁻¹ * (g ^ n * x ^ n) * x) := by
      rw [mul_assoc (z⁻¹ * (y * x)), mul_inv_cancel_left₀ hz]
      noncomm_ring
    rw [hstep]
    exact P.add_mem (P.mul_mem hzE hn) (P.mul_mem hef (conj_x (hg n)))

omit [DecidableEq K] in
private theorem inv_pow_mul_exchangeTerm_mul_mem
    (p : Seed (CoefficientSystem.trivial R) row u D) (hj : j ≠ k) {l n : ℕ}
    (hn : p.state.exchangeExponent j l (row k) = n) :
    (↑(p.chart.monomial (Finsupp.single (row k) 1)) ^ n : D)⁻¹ *
        (exchangeTerm p j l * p.chart.monomial (Finsupp.single (row j) 1)) ∈
      p.chart.subalgebra (pairLattice row k j) := by
  rw [p.chart.val_monomial_pow p.isAlt, p.chart.val_monomial_inv p.isAlt]
  refine monomial_mul_exchangeTerm_mul_monomial_mem p j l (mem_pairLattice.mpr ?_)
  simp [row.injective.ne hj, row.injective.ne hj.symm, ← Nat.cast_smul_eq_nsmul ℤ, hn]

omit [DecidableEq K] in
private theorem inv_leadingExchangeTerm_pow
    (p : Seed (CoefficientSystem.trivial R) row u D) (k : K) (N : ℕ) :
    (p.leadingExchangeTerm k ^ N)⁻¹ =
      ((((p.state.polynomial k).leadingUnit ^ N)⁻¹ : Rˣ) : R) •
        (p.chart.monomial (-(N • p.state.exchangeExponent k (p.state.polynomial k).degree)) :
          D) := by
  have hpow : p.leadingExchangeTerm k ^ N =
      algebraMap R D (((p.state.polynomial k).leadingUnit ^ N : Rˣ) : R) *
        (p.chart.monomial (N • p.state.exchangeExponent k (p.state.polynomial k).degree) : D) := by
    simp only [leadingExchangeTerm, exchangeTerm, smul_pow, p.chart.val_monomial_pow p.isAlt,
      Units.val_pow_eq_pow_val, ExchangePolynomial.coe_leadingUnit]
    rw [Algebra.smul_def]
  have hinv : ((algebraMap R D) (((p.state.polynomial k).leadingUnit ^ N : Rˣ) : R))⁻¹ =
      (algebraMap R D) ((((p.state.polynomial k).leadingUnit ^ N)⁻¹ : Rˣ) : R) := by
    simp
  rw [hpow, mul_inv_rev, p.chart.val_monomial_inv p.isAlt, hinv, ← Algebra.commutes,
    ← Algebra.smul_def]

omit [DecidableEq K] in
private theorem inv_leadingExchangeTerm_pow_mul_smul_monomial_mem
    (p : Seed (CoefficientSystem.trivial R) row u D) (hp : 0 < p.state.dividedColumn j (row k))
    {N : ℕ} {δ : I →₀ ℤ} (hδk : δ (row k) = -(N : ℤ)) (hδj : δ (row j) = 0) (r : R) :
    (p.leadingExchangeTerm k ^ N)⁻¹ * (r • (p.chart.monomial δ : D)) ∈
      p.chart.subalgebra (pairLattice row k j) := by
  have ha : p.state.exchangeExponent k (p.state.polynomial k).degree (row j) = 0 := by
    simp [first_exchange_exponent_support p hp]
  rw [inv_leadingExchangeTerm_pow]
  simp only [smul_mul_assoc, mul_smul_comm, p.chart.val_monomial_mul, smul_smul]
  refine Subalgebra.smul_mem _ (p.chart.monomial_mem_subalgebra (mem_pairLattice.mpr ?_)) _
  simp [nsmul_eq_mul, hδk, hδj, ha]

omit [DecidableEq K] in
private theorem leadingExchangeTerm_isUnit
    (p : Seed (CoefficientSystem.trivial R) row u D) (k : K) :
    IsUnit (p.leadingExchangeTerm k) := by
  rw [leadingExchangeTerm, exchangeTerm, Algebra.smul_def]
  exact ((p.state.polynomial k).isUnit_coeff_degree.map (algebraMap R D)).mul (Units.isUnit _)

private theorem exists_replacementMultiplier (h : p.IsMutation k q) (hj : j ≠ k)
    (hp : 0 < p.state.dividedColumn j (row k)) :
    let b := (p.state.dividedColumn j (row k)).toNat
    let N := (p.state.polynomial j).degree * b
    let g := p.leadingExchangeTerm k
    ∃ φ ∈ p.chart.subalgebra (pairLattice row k j),
      ∀ l ≤ (p.state.polynomial j).degree,
        g ^ (N - l * b) *
          ((q.state.polynomial j).coeff l • replacementCoeff p k (q.state.exchangeExponent j l)) =
        g ^ N * φ * exchangeTerm p j l := by
  dsimp only
  let b := (p.state.dividedColumn j (row k)).toNat
  let N := (p.state.polynomial j).degree * b
  let g := p.leadingExchangeTerm k
  let δ := p.state.replaceExponent k (q.state.exchangeExponent j 0) - p.state.exchangeExponent j 0
  let r := (p.state.polynomial k).coeff (p.state.polynomial k).degree ^ N *
    ((u ^ (-p.form δ (p.state.exchangeExponent j 0)) : Rˣ) : R)
  let φ := (g ^ N)⁻¹ * (r • (p.chart.monomial δ : D))
  have base := replacement_exponents h hj hp (l := 0) (Nat.zero_le _)
  have hδk : δ (row k) = -(N : ℤ) := by
    simp only [δ, Finsupp.sub_apply, ExchangeData.replaceExponent_apply_row, base.1, base.2,
      zero_mul, Nat.cast_zero, Nat.sub_zero, sub_zero, N, b]
  have hδj : δ (row j) = 0 := by
    simpa only [δ, h.state_eq] using
      ExchangeData.replacement_shift_apply_second (CoefficientSystem.trivial R) hj hp
  refine ⟨φ, inv_leadingExchangeTerm_pow_mul_smul_monomial_mem p hp hδk hδj r, fun l hl ↦ ?_⟩
  have hφ : g ^ N * φ = r • (p.chart.monomial δ : D) :=
    mul_inv_cancel_left₀ (pow_ne_zero _ (leadingExchangeTerm_isUnit p k).ne_zero) _
  rw [hφ]
  exact leading_substitution h hj hp hl

/-- The coefficient and divisibility identities needed for polynomial replacement in direction `j`
after mutating at `k`. -/
private structure IsReplacementData
    (p q : Seed (CoefficientSystem.trivial R) row u D) (k j : K) (φ : D) (c d : ℕ → D) :
    Prop where
  φ_mem : φ ∈ p.chart.subalgebra (pairLattice row k j)
  c_mem : ∀ l ≤ (p.state.polynomial j).degree,
    c l ∈ p.chart.subalgebra (pairLattice row k j)
  mul_c : ∀ l ≤ (p.state.polynomial j).degree,
    (p.chart.monomial (Finsupp.single (row k) 1) : D) ^
        (l * (p.state.dividedColumn j (row k)).toNat) * c l =
      exchangeTerm p j l * p.chart.monomial (Finsupp.single (row j) 1)
  mul_d : ∀ l ≤ (p.state.polynomial j).degree,
    p.exchangeElement k ^
        ((p.state.polynomial j).degree * (p.state.dividedColumn j (row k)).toNat -
          l * (p.state.dividedColumn j (row k)).toNat) * d l =
      exchangeTerm q j l * p.chart.monomial (Finsupp.single (row j) 1)
  d_eq : ∀ l ≤ (p.state.polynomial j).degree,
    let n := l * (p.state.dividedColumn j (row k)).toNat
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let g := p.leadingExchangeTerm k
    d l = (g ^ n * x ^ n) * ((x ^ n)⁻¹ * φ * x ^ n) * c l

private theorem exists_replacementCoefficients (h : p.IsMutation k q) (hj : j ≠ k)
    (hp : 0 < p.state.dividedColumn j (row k)) :
    ∃ φ c d, IsReplacementData p q k j φ c d := by
  set x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  set z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
  set g := p.leadingExchangeTerm k
  set b := (p.state.dividedColumn j (row k)).toNat
  set N := (p.state.polynomial j).degree * b
  let c (l : ℕ) := (x ^ (l * b))⁻¹ * (exchangeTerm p j l * z)
  let d (l : ℕ) := (q.state.polynomial j).coeff l •
    replacementCoeff p k (q.state.exchangeExponent j l) * z
  have hx : x ≠ 0 := Units.ne_zero _
  obtain ⟨φ, hφ, hlead⟩ := exists_replacementMultiplier h hj hp
  refine ⟨φ, c, d, hφ, fun l hl ↦ inv_pow_mul_exchangeTerm_mul_mem p hj
    (replacement_exponents h hj hp hl).1, fun l _ ↦ mul_inv_cancel_left₀ (pow_ne_zero _ hx) _,
    fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · dsimp only [d]
    rw [← mul_assoc, mul_smul_comm,
      exchangeElement_pow_mul_replacementCoeff h (replacement_exponents h hj hp hl).2,
      exchangeTerm]
  · set n := l * b with hn
    apply mul_left_cancel₀ (pow_ne_zero (N - n) (leadingExchangeTerm_isUnit p k).ne_zero)
    have hN : n ≤ N := Nat.mul_le_mul_right _ hl
    have hc : x ^ n * c l = exchangeTerm p j l * z :=
      mul_inv_cancel_left₀ (pow_ne_zero _ hx) _
    have hex : x ^ n * ((x ^ n)⁻¹ * φ * x ^ n) = φ * x ^ n := by
      rw [← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ hx)]
    have hlead' :
        g ^ (N - n) *
            ((q.state.polynomial j).coeff l • replacementCoeff p k (q.state.exchangeExponent j l)) =
          g ^ N * φ * exchangeTerm p j l := by
      simpa only [hn] using hlead l hl
    calc
      g ^ (N - n) * d l
        = g ^ (N - n) *
            ((q.state.polynomial j).coeff l • replacementCoeff p k (q.state.exchangeExponent j l)) *
            z := by dsimp only [d]; rw [← mul_assoc]
      _ = g ^ N * φ * (exchangeTerm p j l * z) := by rw [hlead', mul_assoc]
      _ = g ^ N * φ * (x ^ n * c l) := by rw [← hc]
      _ = g ^ (N - n) * ((g ^ n * x ^ n) * ((x ^ n)⁻¹ * φ * x ^ n) * c l) := by
          rw [← pow_sub_mul_pow g hN, mul_assoc (g ^ (N - n)) (g ^ n), mul_assoc (g ^ n), hex]
          simp only [mul_assoc]

/-- When the matrix entry at `(row k, j)` is positive, the exchange in direction `j` after
mutation at `k` belongs to every subalgebra containing `X'_k`, `X'_j`, `X_j` and the normalized
monomials avoiding both mutable rows. Here the primed coordinates are the individual
exchanges of the original seed. -/
theorem IsMutation.exchangeElement_mem_of_matrix_row_pos (h : p.IsMutation k q)
    (hp : 0 < p.state.exchange.matrix (row k) j) (H : Subalgebra R D)
    (hcoeff : ∀ a : I →₀ ℤ, a (row k) = 0 → a (row j) = 0 → (p.chart.monomial a : D) ∈ H)
    (hk : p.exchangeElement k ∈ H) (hj : p.exchangeElement j ∈ H)
    (hzH : (p.chart.monomial (Finsupp.single (row j) 1) : D) ∈ H) :
    q.exchangeElement j ∈ H := by
  have hp := (p.state.dividedColumn_pos_iff j (row k)).mpr hp
  have hjk := p.state.ne_of_dividedColumn_row_ne_zero hp.ne'
  let C := p.chart.subalgebra (pairLattice row k j)
  let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
  let g := p.leadingExchangeTerm k
  let b := (p.state.dividedColumn j (row k)).toNat
  let N := (p.state.polynomial j).degree * b
  let n (l : ℕ) := l * b
  have hz : z ≠ 0 := Units.ne_zero _
  have hC : C ≤ H := by
    dsimp only [C]
    rw [BasedChart.subalgebra_eq_adjoin]
    exact Algebra.adjoin_le (by
      rintro _ ⟨a, ha, rfl⟩
      exact hcoeff a (mem_pairLattice.mp ha).1 (mem_pairLattice.mp ha).2)
  obtain ⟨φ, c, d, hdata⟩ := exists_replacementCoefficients h hjk hp
  -- Use the full coefficient range, so the endpoint term is included in the replacement sum.
  apply ClusterReplacement.mem_of_mul_eq_add_sum (C := C.toSubring) (H := H.toSubring)
    (s := Finset.range ((p.state.polynomial j).degree + 1)) (n := n) (c := c) (d := d)
    (x := x) (z := z) (xs := p.exchangeElement k) (zs := p.exchangeElement j)
    (N := N) (φ := φ) (n₀ := 0) (m₀ := 0) (g := fun l ↦ g ^ n l * x ^ n l)
    hz ?_ ?_ hdata.φ_mem ?_ ?_ (mul_zero _) ?_ ?_ ?_ ?_ hC hk hj hzH
  · intro v hv
    simpa only [Subalgebra.mem_toSubring, Units.val_inv_eq_inv_val] using
      p.chart.monomial_inv_mul_mul_mem_subalgebra (Finsupp.single (row k) 1) hv
  · intro v hv
    simpa only [Subalgebra.mem_toSubring, Units.val_inv_eq_inv_val] using
      p.chart.monomial_mul_mul_inv_mem_subalgebra (Finsupp.single (row j) 1) hv
  · exact fun l hl ↦ hdata.c_mem l (by simpa using hl)
  · exact fun l hl ↦ Nat.mul_le_mul_right b (by simpa using hl)
  · simp only [Seed.exchangeElement_def, CoefficientSystem.trivial_toScalar,
      MonoidWithZeroHom.id_apply, Finset.sum_mul, zero_add]
    exact Finset.sum_congr rfl fun l hl ↦ (hdata.mul_c l (by simpa using hl)).symm
  · conv_lhs => rw [Seed.exchangeElement_def]
    simp only [CoefficientSystem.trivial_toScalar, MonoidWithZeroHom.id_apply, Finset.sum_mul,
      mul_zero, zero_add]
    have hdeg : (q.state.polynomial j).degree = (p.state.polynomial j).degree := by
      simp [h.state_eq]
    exact Finset.sum_congr (by rw [hdeg]) fun l hl ↦
      (hdata.mul_d l (by simpa [hdeg] using hl)).symm
  · exact fun l hl ↦ hdata.d_eq l (by simpa using hl)
  · intro l _
    let v := p.exchangeElement k ^ n l * x ^ n l - g ^ n l * x ^ n l
    exact ⟨z⁻¹ * v, pairHalfspace_le_closure p (inv_mul_power_defect_mem p hp (n l)),
      (mul_inv_cancel_left₀ hz v).symm⟩

end DivisionRing

end Seed

end TauCeti
