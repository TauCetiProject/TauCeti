/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Exchange

import Mathlib.Tactic.LinearCombination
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

omit [Finite I] [DecidableEq I] [DecidableEq K] in
private theorem dividedColumn_pos_iff (d : ExchangeData R row) (j : K) (i : I) :
    0 < d.dividedColumn j i ↔ 0 < d.exchange.matrix i j := by
  rw [← d.mul_dividedColumn j i, mul_pos_iff_of_pos_left (d.degree_pos_int j)]

omit [Finite I] [DecidableEq I] [DecidableEq K] in
private theorem dividedColumn_neg_of_interaction (h : 0 < d.dividedColumn j (row k)) :
    d.dividedColumn k (row j) < 0 := by
  have hpos := (dividedColumn_pos_iff d j (row k)).mp h
  have hneg : d.exchange.matrix (row j) k < 0 :=
    (d.exchange.isSkewSymmetrizer.apply_pos_iff (i := k) (j := j)).mp hpos
  rw [← d.mul_dividedColumn k (row j)] at hneg
  exact (neg_of_mul_neg_right hneg (d.degree_pos_int k).le)

omit [DecidableEq I] [DecidableEq K] in
private theorem exchangeExponent_apply_eq (d : ExchangeData R row) (j : K) {l : ℕ}
    (hl : l ≤ (d.polynomial j).degree) (i : I) :
    d.exchangeExponent j l i =
      d.exchangeExponent j 0 i + (l : ℤ) * d.dividedColumn j i := by
  obtain rfl | hi := eq_or_ne i (row j)
  · simp
  rw [d.exchangeExponent_apply_of_ne j l hi, d.exchangeExponent_apply_of_ne j 0 hi,
    Nat.cast_sub hl, Nat.sub_zero]
  linear_combination (l : ℤ) * posPart_sub_negPart (d.dividedColumn j i)

omit [DecidableEq I] [DecidableEq K] in
private theorem exchangeExponent_degree_apply_of_ne (d : ExchangeData R row) (k : K)
    {i : I} (hi : i ≠ row k) :
    d.exchangeExponent k (d.polynomial k).degree i = (d.exchange.matrix i k)⁺ := by
  rw [d.exchangeExponent_apply_of_ne _ _ hi, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    ← d.mul_dividedColumn, posPart_def, posPart_def, mul_max_of_nonneg _ _
      (d.degree_pos_int k).le, mul_zero]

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
  simp [replaceExponent, Finsupp.erase_ne hi, exchangeExponent_degree_apply_of_ne d k hi]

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
    rw [replaceExponent_apply_row, replaceExponent_apply_row, exchangeExponent_apply_eq _ _ hl,
      exchangeExponent_apply_eq _ _ hl', dividedColumn_mutation_row]
    ring
  · rw [replaceExponent_apply_of_ne _ _ _ hi, replaceExponent_apply_of_ne _ _ _ hi,
      exchangeExponent_apply_eq _ _ hl i, exchangeExponent_apply_eq _ _ hl' i,
      exchangeExponent_apply_eq _ _ hl' (row k), dividedColumn_mutation_row,
      dividedColumn_mutation, ite_eq_right (not_or.mpr ⟨hi, hj⟩),
      posPart_eq_self.mpr h.le, negPart_eq_zero.mpr h.le, mul_zero, sub_zero]
    rw [← exchangeExponent_degree_apply_of_ne d k hi,
      exchangeExponent_apply_of_ne _ _ _ hi, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    ring

private theorem replacement_shift_apply_second (c : CoefficientSystem R R) (hj : j ≠ k)
    (h : 0 < d.dividedColumn j (row k)) :
    (replaceExponent d k ((d.mutation c k).exchangeExponent j 0) -
      d.exchangeExponent j 0) (row j) = 0 := by
  have hz : (d.exchange.matrix (row j) k)⁺ = 0 := by
    rw [← d.mul_dividedColumn k (row j)]
    exact posPart_eq_zero.mpr
      (mul_nonpos_of_nonneg_of_nonpos (d.degree_pos_int k).le
        (dividedColumn_neg_of_interaction h).le)
  simp [replaceExponent_apply_of_ne _ _ _ (row.injective.ne hj), hz]

end ExchangeData

namespace Seed

section Semiring

variable {R I K B : Type*} [CommSemiring R] [Fintype I] [DecidableEq I] [DecidableEq K]
  [Semiring B] [Algebra R B] {row : K ↪ I} {u : Rˣ}
  {s t : Seed (CoefficientSystem.trivial R) row u B} {k j : K}

private noncomputable def exchangeTerm (s : Seed (CoefficientSystem.trivial R) row u B)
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
  rw [leadingExchangeTerm, exchangeTerm, smul_pow, s.chart.val_monomial_pow s.isAlt,
    replacementCoeff,
    smul_mul_assoc, mul_smul_comm, s.chart.val_monomial_mul, hm, hpair, smul_smul,
    smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, mul_one,
    ExchangeData.replaceExponent, hm, Nat.cast_smul_eq_nsmul, add_comm]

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
  · rw [s.state.exchangeExponent_apply_of_ne j l hr, posPart_eq_self.mpr hp.le,
      negPart_eq_zero.mpr hp.le, mul_zero, add_zero, Nat.cast_mul, hb]
  · have hn := Nat.mul_le_mul_right (s.state.dividedColumn j (row k)).toNat hl
    rw [h.state_eq, ExchangeData.exchangeExponent_apply_of_ne _ _ _ hr,
      ExchangeData.mutation_polynomial, ExchangeData.degree_mutatedPolynomial,
      ExchangeData.dividedColumn_mutation_row, posPart_eq_zero.mpr (neg_nonpos.mpr hp.le),
      negPart_neg, posPart_eq_self.mpr hp.le, mul_zero, zero_add, Nat.cast_sub hn, Nat.cast_mul,
      Nat.cast_mul, hb, Nat.cast_sub hl]
    ring

private theorem coeff_mutation_eq_leading_pow (h : s.IsMutation k t) (hj : j ≠ k)
    (hp : 0 < s.state.dividedColumn j (row k)) (l : ℕ) :
    (t.state.polynomial j).coeff l =
      (s.state.polynomial k).coeff (s.state.polynomial k).degree ^
        (l * (s.state.dividedColumn j (row k)).toNat) * (s.state.polynomial j).coeff l := by
  rw [h.state_eq, ExchangeData.mutation_polynomial, ExchangeData.mutatedPolynomial_of_ne _ _ hj,
    CoefficientSystem.trivial_normalize, ExchangePolynomial.coeff_dilate,
    ExchangePolynomial.dilationFactor_of_nonneg _ hp.le,
    ← Int.toNat_of_nonneg hp.le, zpow_natCast, Int.toNat_natCast]
  congr 1
  norm_cast
  rw [← pow_mul, mul_comm, Units.val_pow_eq_pow_val, ExchangePolynomial.coe_leadingUnit]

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
  rw [mul_smul_comm, leadingExchangeTerm_pow_mul_replacementCoeff s k ha,
    coeff_mutation_eq_leading_pow h hj hp, smul_smul, mul_right_comm, ← pow_add,
    Nat.add_sub_of_le hN, hshift, exchangeTerm, smul_mul_assoc, mul_smul_comm,
    s.chart.val_monomial_mul, hpair, smul_smul, smul_smul]
  congr 1
  rw [mul_right_comm _ _ ((s.state.polynomial j).coeff l), mul_assoc,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one, mul_comm]

end Semiring

section DivisionRing

variable {R I K D : Type*} [CommRing R] [Fintype I] [DecidableEq I] [DecidableEq K]
  [DivisionRing D] [Algebra R D] {row : K ↪ I} {u : Rˣ}
  {p q : Seed (CoefficientSystem.trivial R) row u D} {k j : K}

private noncomputable def pairLattice (i j : I) : AddSubgroup (I →₀ ℤ) :=
  ((Finsupp.lapply i : (I →₀ ℤ) →ₗ[ℤ] ℤ).ker ⊓ (Finsupp.lapply j).ker).toAddSubgroup

omit [Fintype I] [DecidableEq I] in
@[simp]
private theorem mem_pairLattice {i j : I} {a : I →₀ ℤ} :
    a ∈ pairLattice i j ↔ a i = 0 ∧ a j = 0 := by
  simp [pairLattice]

private def pairHalfspace (i j : I) : AddSubmonoid (I →₀ ℤ) where
  carrier := {a | a i = 0 ∧ 0 ≤ a j}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], add_nonneg ha.2 hb.2⟩

omit [Fintype I] [DecidableEq I] in
@[simp]
private theorem mem_pairHalfspace {i j : I} {a : I →₀ ℤ} :
    a ∈ pairHalfspace i j ↔ a i = 0 ∧ 0 ≤ a j := Iff.rfl

omit [DecidableEq K] in
private theorem pairHalfspace_le_closure (p : Seed (CoefficientSystem.trivial R) row u D)
    {i j : I} (hij : i ≠ j) :
    (p.chart.subalgebra (pairHalfspace i j)).toSubring ≤
      Subring.closure (insert (p.chart.monomial (Finsupp.single j 1) : D)
        (p.chart.subalgebra (pairLattice i j) : Set D)) := by
  let C := p.chart.subalgebra (pairLattice i j)
  let z := (p.chart.monomial (Finsupp.single j 1) : D)
  rw [BasedChart.subalgebra_eq_adjoin, Algebra.adjoin_eq_ring_closure]
  refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
  · rintro _ ⟨r, rfl⟩
    exact Subring.subset_closure (Set.mem_insert_of_mem _ (C.algebraMap_mem r))
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hi, hj⟩ := mem_pairHalfspace.mp ha
    have hc : (p.chart.monomial (a.erase j) : D) ∈ C := by
      exact p.chart.monomial_mem_subalgebra (mem_pairLattice.mpr (by simp [hij, hi]))
    let n := (a j).toNat
    have hx : (z ^ n : D) * p.chart.monomial (a.erase j) =
        ((u ^ p.form (n • Finsupp.single j 1) (a.erase j) : Rˣ) : R) •
          (p.chart.monomial a : D) := by
      dsimp only [z]
      rw [p.chart.val_monomial_pow p.isAlt, p.chart.val_monomial_mul,
        ← Nat.cast_smul_eq_nsmul ℤ, Finsupp.smul_single_one, Int.toNat_of_nonneg hj,
        Finsupp.single_add_erase]
    let r := u ^ p.form (n • Finsupp.single j 1) (a.erase j)
    have hmon : (p.chart.monomial a : D) =
        (algebraMap R D) (r⁻¹ : Rˣ) * (z ^ n * p.chart.monomial (a.erase j)) := by
      rw [hx, ← Algebra.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul]
    dsimp only
    rw [hmon]
    exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ (C.algebraMap_mem _)))
      (Subring.mul_mem _ (Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _)
        (Subring.subset_closure (Set.mem_insert_of_mem _ hc)))

omit [DecidableEq K] in
private theorem first_exchange_exponent_support (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (l : ℕ) :
    p.state.exchangeExponent k l (row j) = ((p.state.polynomial k).degree - l : ℕ) *
      (p.state.dividedColumn k (row j))⁻ := by
  have hj : j ≠ k := fun he ↦ by subst j; simp at hp
  have hneg := ExchangeData.dividedColumn_neg_of_interaction hp
  rw [p.state.exchangeExponent_apply_of_ne k l (row.injective.ne hj),
    posPart_eq_zero.mpr hneg.le, mul_zero, zero_add]

omit [DecidableEq K] in
private theorem exchangeTerm_mul_coordinate_mem (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (l : ℕ) :
    exchangeTerm p k l * p.chart.monomial (Finsupp.single (row k) 1) ∈
      p.chart.subalgebra (pairHalfspace (row k) (row j)) := by
  have hj : j ≠ k := fun he ↦ by subst j; simp at hp
  rw [exchangeTerm, smul_mul_assoc, p.chart.val_monomial_mul]
  refine Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (p.chart.monomial_mem_subalgebra ?_) _) _
  rw [mem_pairHalfspace]
  simp [row.injective.ne hj, first_exchange_exponent_support p hp l,
    mul_nonneg (Int.natCast_nonneg _) (negPart_nonneg (p.state.dividedColumn k (row j)))]

omit [DecidableEq K] in
private theorem inv_mul_exchangeTerm_mul_coordinate_mem
    (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) {l : ℕ}
    (hl : l < (p.state.polynomial k).degree) :
    (p.chart.monomial (Finsupp.single (row j) 1) : D)⁻¹ *
        (exchangeTerm p k l * p.chart.monomial (Finsupp.single (row k) 1)) ∈
      p.chart.subalgebra (pairHalfspace (row k) (row j)) := by
  have hj : j ≠ k := fun he ↦ by subst j; simp at hp
  rw [exchangeTerm, p.chart.val_monomial_inv p.isAlt, smul_mul_assoc, p.chart.val_monomial_mul,
    mul_smul_comm, mul_smul_comm, p.chart.val_monomial_mul]
  refine Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (p.chart.monomial_mem_subalgebra ?_) _) _) _
  rw [mem_pairHalfspace]
  have hdeg : 0 < ((p.state.polynomial k).degree - l : ℕ) := Nat.sub_pos_of_lt hl
  have hn := ExchangeData.dividedColumn_neg_of_interaction hp
  have hprod : 0 < (((p.state.polynomial k).degree - l : ℕ) : ℤ) *
      (p.state.dividedColumn k (row j))⁻ := by
    simpa only [negPart_def, max_eq_left (by omega : 0 ≤ -p.state.dividedColumn k (row j))]
      using mul_pos (Int.natCast_pos.mpr hdeg) (neg_pos.mpr hn)
  simp [row.injective.ne hj, row.injective.ne hj.symm, first_exchange_exponent_support p hp l]
  omega

omit [DecidableEq K] in
private theorem exchangeElement_eq_sum_exchangeTerm
    (p : Seed (CoefficientSystem.trivial R) row u D) (k : K) :
    p.exchangeElement k = ∑ l ∈ Finset.range ((p.state.polynomial k).degree + 1),
      exchangeTerm p k l := by
  simp [exchangeElement_def, exchangeTerm]

omit [DecidableEq K] in
private theorem first_exchange_defect (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) :
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
    let P := p.chart.subalgebra (pairHalfspace (row k) (row j))
    p.exchangeElement k * x ∈ P ∧ p.leadingExchangeTerm k * x ∈ P ∧
      z⁻¹ * (p.exchangeElement k * x - p.leadingExchangeTerm k * x) ∈ P := by
  dsimp only
  constructor
  · rw [exchangeElement_eq_sum_exchangeTerm, Finset.sum_mul]
    exact Subalgebra.sum_mem _ fun l _ ↦ exchangeTerm_mul_coordinate_mem p hp l
  constructor
  · exact exchangeTerm_mul_coordinate_mem p hp _
  · rw [exchangeElement_eq_sum_exchangeTerm, Finset.sum_range_succ, add_mul,
      add_sub_cancel_right,
      Finset.sum_mul, Finset.mul_sum]
    exact Subalgebra.sum_mem _ fun l hl ↦
      inv_mul_exchangeTerm_mul_coordinate_mem p hp (Finset.mem_range.mp hl)

omit [DecidableEq K] in
private theorem inv_mul_conj_coordinate_mem (p : Seed (CoefficientSystem.trivial R) row u D)
    {i j : I} {v : D}
    (hv : (p.chart.monomial (Finsupp.single j 1) : D)⁻¹ * v ∈
      p.chart.subalgebra (pairHalfspace i j)) :
    let x := (p.chart.monomial (Finsupp.single i 1) : D)
    let z := (p.chart.monomial (Finsupp.single j 1) : D)
    z⁻¹ * (x⁻¹ * v * x) ∈ p.chart.subalgebra (pairHalfspace i j) := by
  dsimp only
  set x := (p.chart.monomial (Finsupp.single i 1) : D)
  set z := (p.chart.monomial (Finsupp.single j 1) : D)
  have hz : z ≠ 0 := Units.ne_zero _
  have hc := p.chart.val_monomial_mul_monomial_eq_smul_mul p.isAlt
    (-Finsupp.single i 1) (Finsupp.single j 1)
  rw [← p.chart.val_monomial_inv p.isAlt] at hc
  let r : R := ↑(u ^ (2 * p.form (-Finsupp.single i 1) (Finsupp.single j 1)))
  have hcomm : x⁻¹ * z = r • (z * x⁻¹) := hc
  have hid : z⁻¹ * (x⁻¹ * v * x) = r • (x⁻¹ * (z⁻¹ * v) * x) := by
    conv_lhs => rw [← mul_inv_cancel_left₀ hz v, ← mul_assoc x⁻¹ z, hcomm]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, inv_mul_cancel_left₀ hz]
  rw [hid]
  refine Subalgebra.smul_mem _ ?_ r
  simpa only [x, Units.val_inv_eq_inv_val] using
    p.chart.monomial_inv_mul_mul_mem_subalgebra (Finsupp.single i 1) hv

omit [DecidableEq K] in
private theorem inv_mul_power_defect_mem (p : Seed (CoefficientSystem.trivial R) row u D)
    (hp : 0 < p.state.dividedColumn j (row k)) (n : ℕ) :
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
    z⁻¹ * (p.exchangeElement k ^ n * x ^ n - p.leadingExchangeTerm k ^ n * x ^ n) ∈
      p.chart.subalgebra (pairHalfspace (row k) (row j)) := by
  dsimp only
  set x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  set z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
  let P := p.chart.subalgebra (pairHalfspace (row k) (row j))
  let y := p.exchangeElement k
  let g := p.leadingExchangeTerm k
  obtain ⟨he, hf, hef⟩ := first_exchange_defect p hp
  have hx : x ≠ 0 := Units.ne_zero _
  have hz : z ≠ 0 := Units.ne_zero _
  have conj_x {v : D} (hv : v ∈ P) : x⁻¹ * v * x ∈ P := by
    simpa only [x, Units.val_inv_eq_inv_val] using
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
    have hn := inv_mul_conj_coordinate_mem p ih
    have hzE : z⁻¹ * (y * x) * z ∈ P := by
      simpa only [z, Units.val_inv_eq_inv_val] using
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
      p.chart.subalgebra (pairLattice (row k) (row j)) := by
  rw [p.chart.val_monomial_pow p.isAlt, p.chart.val_monomial_inv p.isAlt, exchangeTerm,
    smul_mul_assoc, p.chart.val_monomial_mul, mul_smul_comm, mul_smul_comm,
    p.chart.val_monomial_mul]
  refine Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (p.chart.monomial_mem_subalgebra ?_) _) _) _
  simp [row.injective.ne hj, row.injective.ne hj.symm, ← Nat.cast_smul_eq_nsmul ℤ,
    hn]

omit [DecidableEq K] in
private theorem inv_leadingExchangeTerm_pow_mul_smul_monomial_mem
    (p : Seed (CoefficientSystem.trivial R) row u D) (hp : 0 < p.state.dividedColumn j (row k))
    {N : ℕ} {δ : I →₀ ℤ} (hδk : δ (row k) = -(N : ℤ)) (hδj : δ (row j) = 0) (r : R) :
    (p.leadingExchangeTerm k ^ N)⁻¹ * (r • (p.chart.monomial δ : D)) ∈
      p.chart.subalgebra (pairLattice (row k) (row j)) := by
  have ha : p.state.exchangeExponent k (p.state.polynomial k).degree (row j) = 0 := by
    simp [first_exchange_exponent_support p hp]
  rw [leadingExchangeTerm, exchangeTerm, smul_pow, p.chart.val_monomial_pow p.isAlt,
    ← ExchangePolynomial.coe_leadingUnit, ← Units.val_pow_eq_pow_val, Algebra.smul_def,
    mul_inv_rev, p.chart.val_monomial_inv p.isAlt]
  have hinv (v : Rˣ) : ((algebraMap R D) (v : R))⁻¹ = (algebraMap R D) (v⁻¹ : Rˣ) := by
    simp
  rw [hinv, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
    p.chart.val_monomial_mul]
  refine Subalgebra.smul_mem _
    (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (p.chart.monomial_mem_subalgebra ?_) _) _) _
  simp only [mem_pairLattice, Finsupp.add_apply, Finsupp.neg_apply,
    ← Nat.cast_smul_eq_nsmul ℤ, Finsupp.smul_apply, smul_eq_mul,
    ExchangeData.exchangeExponent_apply_row_self, hδk, hδj, ha]
  simp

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
    ∃ φ ∈ p.chart.subalgebra (pairLattice (row k) (row j)),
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

private theorem exists_replacementCoefficients (h : p.IsMutation k q) (hj : j ≠ k)
    (hp : 0 < p.state.dividedColumn j (row k)) :
    let C := p.chart.subalgebra (pairLattice (row k) (row j))
    let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
    let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
    let g := p.leadingExchangeTerm k
    let b := (p.state.dividedColumn j (row k)).toNat
    let N := (p.state.polynomial j).degree * b
    ∃ φ ∈ C, ∃ c d : ℕ → D, ∀ l ≤ (p.state.polynomial j).degree,
      let n := l * b
      c l ∈ C ∧ x ^ n * c l = exchangeTerm p j l * z ∧
        p.exchangeElement k ^ (N - n) * d l = exchangeTerm q j l * z ∧
        d l = (g ^ n * x ^ n) * ((x ^ n)⁻¹ * φ * x ^ n) * c l := by
  dsimp only
  let x := (p.chart.monomial (Finsupp.single (row k) 1) : D)
  let z := (p.chart.monomial (Finsupp.single (row j) 1) : D)
  let g := p.leadingExchangeTerm k
  let b := (p.state.dividedColumn j (row k)).toNat
  let N := (p.state.polynomial j).degree * b
  let c (l : ℕ) := (x ^ (l * b))⁻¹ * (exchangeTerm p j l * z)
  let d (l : ℕ) := (q.state.polynomial j).coeff l •
    replacementCoeff p k (q.state.exchangeExponent j l) * z
  have hx : x ≠ 0 := Units.ne_zero _
  obtain ⟨φ, hφ, hlead⟩ := exists_replacementMultiplier h hj hp
  refine ⟨φ, hφ, c, d, fun l hl ↦ ?_⟩
  obtain ⟨hrow, hrow'⟩ := replacement_exponents h hj hp hl
  have hc : x ^ (l * b) * c l = exchangeTerm p j l * z :=
    mul_inv_cancel_left₀ (pow_ne_zero _ hx) _
  refine ⟨inv_pow_mul_exchangeTerm_mul_mem p hj hrow, hc, ?_, ?_⟩
  · dsimp only [d]
    rw [← mul_assoc, mul_smul_comm, exchangeElement_pow_mul_replacementCoeff h hrow', exchangeTerm]
  · let n := l * b
    apply mul_left_cancel₀ (pow_ne_zero (N - n) (leadingExchangeTerm_isUnit p k).ne_zero)
    have hN : n ≤ N := Nat.mul_le_mul_right _ hl
    have hex : x ^ n * ((x ^ n)⁻¹ * φ * x ^ n) = φ * x ^ n := by
      rw [← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ hx)]
    calc
      g ^ (N - n) * d l = g ^ N * φ * (exchangeTerm p j l * z) := by
        simpa only [d, b, N, n, mul_assoc] using congrArg (· * z) (hlead l hl)
      _ = g ^ (N - n) * ((g ^ n * x ^ n) * ((x ^ n)⁻¹ * φ * x ^ n) * c l) := by
        rw [← hc, ← pow_sub_mul_pow g hN, mul_assoc (g ^ (N - n)) (g ^ n),
          mul_assoc (g ^ n), hex]
        simp only [mul_assoc, n]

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
  have hp := (ExchangeData.dividedColumn_pos_iff p.state j (row k)).mpr hp
  have hjk : j ≠ k := fun he ↦ by subst j; simp at hp
  let C := p.chart.subalgebra (pairLattice (row k) (row j))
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
    exact Algebra.adjoin_le (by rintro _ ⟨a, ha, rfl⟩; exact hcoeff a ha.1 ha.2)
  obtain ⟨φ, hφ, c, d, hcoeffs⟩ := exists_replacementCoefficients h hjk hp
  -- Use the full coefficient range, so the endpoint term is included in the replacement sum.
  apply ClusterReplacement.mem_of_mul_eq_add_sum (C := C.toSubring) (H := H.toSubring)
    (s := Finset.range ((p.state.polynomial j).degree + 1)) (n := n) (c := c) (d := d)
    (x := x) (z := z) (xs := p.exchangeElement k) (zs := p.exchangeElement j)
    (N := N) (φ := φ) (n₀ := 0) (m₀ := 0) (g := fun l ↦ g ^ n l * x ^ n l)
    hz ?_ ?_ hφ ?_ ?_ (mul_zero _) ?_ ?_ ?_ ?_ hC hk hj hzH
  · intro v hv
    simpa only [C, x, Subalgebra.mem_toSubring, Units.val_inv_eq_inv_val] using
      p.chart.monomial_inv_mul_mul_mem_subalgebra (Finsupp.single (row k) 1) hv
  · intro v hv
    simpa only [C, z, Subalgebra.mem_toSubring, Units.val_inv_eq_inv_val] using
      p.chart.monomial_mul_mul_inv_mem_subalgebra (Finsupp.single (row j) 1) hv
  · exact fun l hl ↦ (hcoeffs l (by simpa using hl)).1
  · intro l hl
    exact Nat.mul_le_mul_right b (by simpa using hl)
  · rw [exchangeElement_eq_sum_exchangeTerm, Finset.sum_mul, zero_add]
    exact Finset.sum_congr rfl fun l hl ↦ (hcoeffs l (by simpa using hl)).2.1.symm
  · rw [exchangeElement_eq_sum_exchangeTerm, Finset.sum_mul, mul_zero, zero_add]
    have hdeg : (q.state.polynomial j).degree = (p.state.polynomial j).degree := by
      simp [h.state_eq]
    refine Finset.sum_congr (by rw [hdeg]) fun l hl ↦ ?_
    exact (hcoeffs l (by simpa [hdeg] using hl)).2.2.1.symm
  · exact fun l hl ↦ (hcoeffs l (by simpa using hl)).2.2.2
  · intro l _
    let v := p.exchangeElement k ^ n l * x ^ n l - g ^ n l * x ^ n l
    exact ⟨z⁻¹ * v, pairHalfspace_le_closure p (row.injective.ne hjk.symm)
      (inv_mul_power_defect_mem p hp (n l)), (mul_inv_cancel_left₀ hz v).symm⟩

end DivisionRing

end Seed

end TauCeti
