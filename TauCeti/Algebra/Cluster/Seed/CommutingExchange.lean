/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.PairExchange.Basic

import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.Cluster.BasedChart.Divisibility
import TauCeti.Algebra.Cluster.Seed.Homogeneous
import TauCeti.Algebra.Cluster.Seed.PolynomialExchange
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.Ideal.Operations

/-!
# The local chart intersection for commuting exchanges

For two distinct mutable directions with zero matrix entries between them, the initial
and adjacent charts share a coefficient algebra on the remaining coordinates. The chart
algebras invert every frozen coordinate. The intersection is generated over the coefficient
algebra by the two original and two exchanged coordinates, provided the ordered power
coefficients satisfy simultaneous divisibility.

The proof compares homogeneous components in the two coordinate degrees. A common
denominator transfers the components into the initial chart, where faithfulness gives
their uniqueness. In a component of two negative degrees the two ordered power
coefficients divide the same coefficient, so simultaneous divisibility recovers
the product of the two exchanged powers. For independent columns, the divided-column lattice
gives separated divisibility of the factors in `Seed.exchangePowerPolynomial`. The polynomial
exchange factors are those of Bai–Chen–Ding–Xu, *Generalized quantum cluster algebras:
the Laurent phenomenon and upper bounds*, §4.

This is the commuting case of the local comparison in Berenstein–Zelevinsky,
*Quantum cluster algebras*, Proposition 5.7. For commutative ambient rings the hypothesis
reduces to the principal-ideal intersection of the two exchange numerators, as in the
commuting case of Berenstein–Fomin–Zelevinsky, *Cluster algebras III*, Proposition 4.3.
-/

public section

namespace TauCeti.Seed

open Finsupp

section Commuting

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {i j : K}

private noncomputable def pairDegree (k l : I) (ε δ : ℤ) : (I →₀ ℤ) →+ ℤ × ℤ :=
  (ε • applyAddHom k).prod (δ • applyAddHom l)

private theorem pairDegree_apply (k l : I) (ε δ : ℤ) (a : I →₀ ℤ) :
    pairDegree k l ε δ a = (ε * a k, δ * a l) := (rfl)

private theorem pairDegree_single_left (h : i ≠ j) (ε δ m : ℤ) :
    pairDegree (row i) (row j) ε δ (single (row i) m) = (ε * m, 0) := by
  simp [pairDegree_apply, row.injective.ne h]

private theorem pairDegree_single_right (h : i ≠ j) (ε δ m : ℤ) :
    pairDegree (row i) (row j) ε δ (single (row j) m) = (0, δ * m) := by
  simp [pairDegree_apply, row.injective.ne h.symm]

variable [Fintype I] [DecidableEq I] {s t v : Seed c row u B}

private theorem grade_pair_zero (s : Seed c row u B) (i j : K) (ε δ : ℤ)
    (hε : ε ≠ 0) (hδ : δ ≠ 0) {b : B} :
    b ∈ s.chart.grade (pairDegree (row i) (row j) ε δ) 0 ↔
      b ∈ s.pairCoefficientAlgebra i j := by
  have hker : (pairDegree (row i) (row j) ε δ).ker =
      pairLattice (row i) (row j) := by
    ext a
    simp [pairDegree_apply, mem_pairLattice, hε, hδ]
  rw [BasedChart.grade_zero, Subalgebra.mem_toSubmodule, hker,
    pairCoefficientAlgebra_eq_subalgebra_pairLattice]

variable [DecidableEq K]

omit [DecidableEq K] in
private theorem grade_pair_swap (s : Seed c row u B) (ε δ m n : ℤ) :
    s.chart.grade (pairDegree (row j) (row i) δ ε) (n, m) =
      s.chart.grade (pairDegree (row i) (row j) ε δ) (m, n) := by
  simp only [BasedChart.grade_def, pairDegree_apply, Prod.mk.injEq, and_comm]

omit [DecidableEq K] in
private theorem exchangeElement_mem_pairGrade_left (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row j) i = 0) :
    s.exchangeElement i ∈ s.chart.grade (pairDegree (row i) (row j) 1 1) (-1, 0) := by
  apply s.exchangeElement_mem_grade
  intro l _
  simp [pairDegree_apply,
    ExchangeData.exchangeExponent_apply_of_ne _ _ _ (row.injective.ne hne.symm),
    (s.state.dividedColumn_eq_zero_iff i (row j)).2 hzero]

omit [DecidableEq K] in
/-- The ordered exchange power `(X'_k)^n X_k^n` in a commuting pair, as an element of
the common coefficient algebra. -/
noncomputable def pairExchangePow (s : Seed c row u B) {k : K} (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) (hk : k = i ∨ k = j) (n : ℕ) :
    s.pairCoefficientAlgebra i j := by
  refine ⟨s.exchangeElement k ^ n * (s.chart.monomial (single (row k) 1) : B) ^ n, ?_⟩
  have hleft {a b : K} (hab : a ≠ b) (hba : s.state.exchange.matrix (row b) a = 0) :
      s.exchangeElement a ^ n * (s.chart.monomial (single (row a) 1) : B) ^ n ∈
        s.pairCoefficientAlgebra a b := by
    let d := pairDegree (row a) (row b) 1 1
    have hx : (s.chart.monomial (single (row a) 1) : B) ∈ s.chart.grade d (1, 0) := by
      simpa only [d, pairDegree_single_left hab, one_mul] using
        s.chart.monomial_mem_grade d (single (row a) 1)
    exact (grade_pair_zero s a b 1 1 one_ne_zero one_ne_zero).1 (by
      simpa [d, Prod.mk_zero_zero] using s.chart.mul_mem_grade d
        (s.chart.pow_mem_grade d (s.exchangeElement_mem_pairGrade_left hab hba) n)
        (s.chart.pow_mem_grade d hx n))
  rcases hk with hk | hk <;> subst k
  · exact hleft hne (s.state.exchange.isSkewSymmetrizer.apply_eq_zero_iff.1 hzero)
  · exact (s.pairCoefficientAlgebra_comm j i).le (hleft hne.symm hzero)

omit [DecidableEq K] in
/-- Coercion of the ordered exchange power gives the two powers in their specified order. -/
@[simp] theorem coe_pairExchangePow (s : Seed c row u B) {k : K} (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) (hk : k = i ∨ k = j) (n : ℕ) :
    (s.pairExchangePow hne hzero hk n : B) =
      s.exchangeElement k ^ n * (s.chart.monomial (single (row k) 1) : B) ^ n := (rfl)

omit [DecidableEq K] in
/-- The exchange numerator in direction `k` of a commuting pair, as an element of their common
coefficient algebra. -/
noncomputable def pairExchangeNumerator (s : Seed c row u B) {k : K} (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) (hk : k = i ∨ k = j) :
    s.pairCoefficientAlgebra i j :=
  s.pairExchangePow hne hzero hk 1

omit [DecidableEq K] in
/-- The exchange numerator is the exchange element times the original coordinate on the right. -/
@[simp] theorem coe_pairExchangeNumerator (s : Seed c row u B) {k : K} (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) (hk : k = i ∨ k = j) :
    (s.pairExchangeNumerator hne hzero hk : B) =
      s.exchangeElement k * (s.chart.monomial (single (row k) 1) : B) := by
  simp only [pairExchangeNumerator, coe_pairExchangePow, pow_one]

omit [Semiring B] [Algebra R B] [DecidableEq K] in
/-- In a commutative ambient semiring, an ordered exchange power equals the corresponding
power of the exchange numerator. -/
@[simp] theorem pairExchangePow_eq_pow_pairExchangeNumerator {D : Type*} [CommSemiring D]
    [Algebra R D] {s : Seed c row u D} {k : K} (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) (hk : k = i ∨ k = j) (n : ℕ) :
    s.pairExchangePow hne hzero hk n = s.pairExchangeNumerator hne hzero hk ^ n := by
  ext
  simp only [coe_pairExchangePow, Subalgebra.coe_pow, coe_pairExchangeNumerator, mul_pow]

private theorem IsMutation.mem_adjacent_pairGrade_left (h : s.IsMutation i t)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row j) i = 0)
    {A : Finset (ℤ × ℤ)} {f : ℤ × ℤ → B}
    (hf : ∀ g, f g ∈ s.chart.grade (pairDegree (row i) (row j) 1 1) g)
    (hA : ∀ g ∉ A, f g = 0) (hsum : ∑ g ∈ A, f g ∈ t.chart.eval.range) (g : ℤ × ℤ) :
    f g ∈ t.chart.grade (pairDegree (row i) (row j) (-1) 1) g := by
  refine h.mem_adjacent_grade_of_sum (AddMonoidHom.fst ℤ ℤ) (fun a ↦ by simp [pairDegree_apply])
    (fun a ha ↦ by simp [pairDegree_apply, ha]) ?_ ?_ hf hA hsum g
  · simp [pairDegree_single_left hne]
  · rw [h.coordinate_eq, pairDegree_single_left hne]
    exact s.exchangeElement_mem_pairGrade_left hne hzero

private theorem IsMutation.mem_adjacent_pairGrade_right (h : s.IsMutation j t)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    {A : Finset (ℤ × ℤ)} {f : ℤ × ℤ → B}
    (hf : ∀ g, f g ∈ s.chart.grade (pairDegree (row i) (row j) 1 1) g)
    (hA : ∀ g ∉ A, f g = 0) (hsum : ∑ g ∈ A, f g ∈ t.chart.eval.range) (g : ℤ × ℤ) :
    f g ∈ t.chart.grade (pairDegree (row i) (row j) 1 (-1)) g := by
  refine h.mem_adjacent_grade_of_sum (AddMonoidHom.snd ℤ ℤ) (fun a ↦ by simp [pairDegree_apply])
    (fun a ha ↦ by simp [pairDegree_apply, ha]) ?_ ?_ hf hA hsum g
  · simp [pairDegree_single_right hne]
  · rw [h.coordinate_eq, pairDegree_single_right hne, ← grade_pair_swap]
    exact s.exchangeElement_mem_pairGrade_left hne.symm hzero

omit [DecidableEq K] in
private theorem zpow_coordinate_mem_pairGrade_left (s : Seed c row u B) (hne : i ≠ j)
    (ε δ m : ℤ) :
    ((s.chart.monomial (single (row i) 1) ^ m : Bˣ) : B) ∈
      s.chart.grade (pairDegree (row i) (row j) ε δ) (ε * m, 0) := by
  simpa [pairDegree_single_left hne, mul_comm m ε] using
    s.chart.zpow_monomial_mem_grade s.isAlt (pairDegree (row i) (row j) ε δ)
      (single (row i) 1) m

omit [DecidableEq K] in
private theorem zpow_coordinate_mem_pairGrade_right (s : Seed c row u B) (hne : i ≠ j)
    (ε δ m : ℤ) :
    ((s.chart.monomial (single (row j) 1) ^ m : Bˣ) : B) ∈
      s.chart.grade (pairDegree (row i) (row j) ε δ) (0, δ * m) := by
  rw [← grade_pair_swap]
  exact s.zpow_coordinate_mem_pairGrade_left hne.symm δ ε m

omit [DecidableEq K] in
private theorem mem_pairCoefficientAlgebra_of_mem_grade (s : Seed c row u B) (hne : i ≠ j)
    {f : B} {m n ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hf : f ∈ s.chart.grade (pairDegree (row i) (row j) ε δ) (m, n)) :
    f * (((s.chart.monomial (single (row j) 1) ^ (-(δ * n))) : Bˣ) : B) *
        (((s.chart.monomial (single (row i) 1) ^ (-(ε * m))) : Bˣ) : B) ∈
      s.pairCoefficientAlgebra i j := by
  have h := s.chart.mul_mem_grade _ (s.chart.mul_mem_grade _ hf
    (s.zpow_coordinate_mem_pairGrade_right hne ε δ (-(δ * n))))
    (s.zpow_coordinate_mem_pairGrade_left hne ε δ (-(ε * m)))
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hδ₀ : δ ≠ 0 := by rcases hδ with rfl | rfl <;> decide
  have hεm : ε * -(ε * m) = -m := by rcases hε with rfl | rfl <;> simp
  have hδn : δ * -(δ * n) = -n := by rcases hδ with rfl | rfl <;> simp
  exact (grade_pair_zero s i j ε δ hε₀ hδ₀).1 (by simpa [hεm, hδn, Prod.mk_zero_zero] using h)

private theorem IsMutation.exists_pairCoefficient_mul_exchange_pow (h : s.IsMutation i t)
    (hne : i ≠ j) {f : B} {m n : ℤ}
    (hf : f ∈ s.chart.grade (pairDegree (row i) (row j) 1 1) (m, n))
    (hf' : f ∈ t.chart.grade (pairDegree (row i) (row j) (-1) 1) (m, n)) :
    let r := (-m).toNat
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    ∃ a ∈ s.pairCoefficientAlgebra i j,
      f * (↑(z ^ (-n) : Bˣ) : B) * ↑(x ^ (-m) : Bˣ) =
        a * (s.exchangeElement i ^ r * (x : B) ^ r) := by
  intro r x z
  by_cases hm : m < 0
  · let y := t.chart.monomial (single (row i) 1)
    refine ⟨f * (↑(z ^ (-n) : Bˣ) : B) * ↑(y ^ m : Bˣ), ?_, ?_⟩
    · have hmem := t.mem_pairCoefficientAlgebra_of_mem_grade hne (Or.inr rfl) (Or.inl rfl) hf'
      simpa only [one_mul, neg_one_mul, neg_neg,
        h.coordinate_eq_of_ne _ (row.injective.ne hne.symm), h.pairCoefficientAlgebra_eq j, y, z]
        using hmem
    · have hr : (r : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hpow : (y ^ m * (y ^ r * x ^ r) : Bˣ) = x ^ (-m) := by
        simp only [← zpow_natCast, hr]
        group
      rw [← h.coordinate_eq]
      simpa only [y, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc] using
        congrArg (fun w : Bˣ ↦ (f * ↑(z ^ (-n) : Bˣ)) * (w : B)) hpow.symm
  · have hr : r = 0 := by omega
    refine ⟨f * (↑(z ^ (-n) : Bˣ) : B) * ↑(x ^ (-m) : Bˣ), ?_, by simp [hr]⟩
    simpa only [one_mul, x, z] using
      s.mem_pairCoefficientAlgebra_of_mem_grade hne (Or.inl rfl) (Or.inl rfl) hf

private theorem exists_pairCoefficient_mul_exchange_pow_right (h : s.IsMutation j v)
    (hne : i ≠ j) {f : B} {m n : ℤ}
    (hf : f ∈ s.chart.grade (pairDegree (row i) (row j) 1 1) (m, n))
    (hf' : f ∈ v.chart.grade (pairDegree (row i) (row j) 1 (-1)) (m, n)) :
    let z := s.chart.monomial (single (row j) 1)
    let x := s.chart.monomial (single (row i) 1)
    let r := (-n).toNat
    ∃ b ∈ s.pairCoefficientAlgebra i j,
      f * (↑(z ^ (-n) : Bˣ) : B) * ↑(x ^ (-m) : Bˣ) =
        b * (s.exchangeElement j ^ r * (z : B) ^ r) := by
  intro z x r
  have ha := h.exists_pairCoefficient_mul_exchange_pow hne.symm
    (by rw [grade_pair_swap]; exact hf) (by rw [grade_pair_swap]; exact hf')
  obtain ⟨b, hb, he⟩ := ha
  have hcomm := s.chart.val_monomial_mul_monomial_eq_smul_mul_sub
    ((-n) • single (row j) 1) ((-m) • single (row i) 1)
  simp only [← s.chart.monomial_zpow s.isAlt] at hcomm
  let scalar : R := (u ^ (s.form ((-n) • single (row j) 1) ((-m) • single (row i) 1) -
      s.form ((-m) • single (row i) 1) ((-n) • single (row j) 1)) : Rˣ)
  refine ⟨scalar • b, (s.pairCoefficientAlgebra i j).smul_mem
    (s.pairCoefficientAlgebra_comm j i ▸ hb) _, ?_⟩
  rw [mul_assoc, hcomm, mul_smul_comm, ← mul_assoc, he, smul_mul_assoc]

private theorem IsMutation.exchange_pow_product_mul_mem_pairExchangeAlgebra
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hne : i ≠ j) (m n : ℤ) :
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    let r := (-m).toNat
    let l := (-n).toNat
    ((s.exchangeElement j ^ l * (z : B) ^ l) * (s.exchangeElement i ^ r * (x : B) ^ r)) *
      (↑(x ^ m : Bˣ) : B) * ↑(z ^ n : Bˣ) ∈ s.pairExchangeAlgebra i j := by
  intro x z r l
  let e : I →₀ ℤ := single (row i) 1
  let e' : I →₀ ℤ := single (row j) 1
  let y := t.chart.monomial e
  let w := v.chart.monomial e'
  let H := s.pairExchangeAlgebra i j
  have pow_mem (a : Bˣ) (ha : (a : B) ∈ H) (k : ℤ) (hk : 0 ≤ k) :
      (↑(a ^ k : Bˣ) : B) ∈ H := by
    rw [← Int.toNat_of_nonneg hk, zpow_natCast, Units.val_pow_eq_pow_val]
    exact H.pow_mem ha _
  have hzy := t.chart.monomial_mul_monomial_eq_map_mul t.isAlt ((l : ℤ) • e') ((r : ℤ) • e)
  simp only [← t.chart.monomial_zpow t.isAlt, e',
    hi.coordinate_eq_of_ne _ (row.injective.ne hne.symm)] at hzy
  have hzx := s.chart.monomial_mul_monomial_eq_map_mul s.isAlt ((l : ℤ) • e') (((r : ℤ) + m) • e)
  simp only [← s.chart.monomial_zpow s.isAlt] at hzx
  let a := Units.map (algebraMap R B : R →* B)
    (u ^ (2 * t.form ((l : ℤ) • e') ((r : ℤ) • e)))
  let b := Units.map (algebraMap R B : R →* B)
    (u ^ (2 * s.form ((l : ℤ) • e') (((r : ℤ) + m) • e)))
  have he : (w ^ l * z ^ l) * (y ^ r * x ^ r) * x ^ m * z ^ n =
      w ^ l * (a * (y ^ r * (b * (x ^ ((r : ℤ) + m) * z ^ ((l : ℤ) + n))))) := by
    simp only [← zpow_natCast]
    calc
      _ = w ^ (l : ℤ) * ((z ^ (l : ℤ) * y ^ (r : ℤ)) * (x ^ ((r : ℤ) + m) * z ^ n)) := by
        group
      _ = w ^ (l : ℤ) * (a * (y ^ (r : ℤ) * ((z ^ (l : ℤ) * x ^ ((r : ℤ) + m)) * z ^ n))) := by
        rw [hzy]
        simp only [mul_assoc, a, y, z, e']
      _ = _ := by
        rw [hzx]
        dsimp only [b, x, z, e, e']
        group
  rw [← hi.coordinate_eq, ← hj.coordinate_eq]
  have hmem : (↑((w ^ l * z ^ l) * (y ^ r * x ^ r) * x ^ m * z ^ n : Bˣ) : B) ∈ H := by
    simp only [he, Units.val_mul, Units.val_pow_eq_pow_val]
    refine H.mul_mem (H.pow_mem ?_ _) (H.mul_mem (H.algebraMap_mem _)
      (H.mul_mem (H.pow_mem ?_ _) (H.mul_mem (H.algebraMap_mem _) (H.mul_mem ?_ ?_))))
    · exact hj.coordinate_eq ▸ s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inr rfl)
    · exact hi.coordinate_eq ▸ s.exchangeElement_mem_pairExchangeAlgebra i j (Or.inl rfl)
    · exact pow_mem x (s.coordinate_mem_pairExchangeAlgebra i j (Or.inl rfl)) _ (by omega)
    · exact pow_mem z (s.coordinate_mem_pairExchangeAlgebra i j (Or.inr rfl)) _ (by omega)
  simpa only [y, w, e, e', Units.val_mul, Units.val_pow_eq_pow_val] using hmem

omit [DecidableEq K] in
/-- Simultaneous left divisibility for a commuting pair: a common left multiple of two
positive ordered exchange powers is a left multiple of their ordered product. -/
abbrev PairExchangeDivisibility (s : Seed c row u B) (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) : Prop :=
  ∀ (r l : ℕ), 0 < r → 0 < l →
    let p := s.pairExchangePow hne hzero (Or.inl rfl) r
    let q := s.pairExchangePow hne hzero (Or.inr rfl) l
    Set.range (· * p) ∩ Set.range (· * q) ⊆ Set.range (· * (q * p))

/-- The intersection of the initial chart and its two adjacent charts in commuting
directions, with all frozen coordinates inverted, is generated by the common coefficient
algebra and the four local coordinates. The hypothesis is simultaneous left divisibility by
the ordered power coefficients
`(X'_i)^r X_i^r` and `(X'_j)^l X_j^l` in the coefficient algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hdiv : s.PairExchangeDivisibility hne hzero) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hzero' : s.state.exchange.matrix (row j) i = 0 :=
    (s.state.exchange.isSkewSymmetrizer.apply_eq_zero_iff).1 hzero
  refine le_antisymm ?_ (le_inf (le_inf (s.pairExchangeAlgebra_le_chartAlgebra i j)
    hi.pairExchangeAlgebra_le_chartAlgebra) ?_)
  · intro b hb
    simp only [Algebra.mem_inf, chartAlgebra_univ_eq_range] at hb
    obtain ⟨A, f, hf, hA, hsum⟩ := s.chart.exists_sum_grade (pairDegree (row i) (row j) 1 1) hb.1.1
    rw [← hsum]
    refine (s.pairExchangeAlgebra i j).sum_mem fun g _ ↦ ?_
    obtain ⟨m, n⟩ := g
    have hl := hi.mem_adjacent_pairGrade_left hne hzero' hf hA (hsum.symm ▸ hb.1.2) (m, n)
    have hr := hj.mem_adjacent_pairGrade_right hne hzero hf hA (hsum.symm ▸ hb.2) (m, n)
    obtain ⟨a, ha, hea⟩ := hi.exists_pairCoefficient_mul_exchange_pow hne (hf (m, n)) hl
    obtain ⟨b, hb', heb⟩ := exists_pairCoefficient_mul_exchange_pow_right hj hne (hf (m, n)) hr
    let x := s.chart.monomial (single (row i) 1)
    let z := s.chart.monomial (single (row j) 1)
    let p : ℕ → B := fun r ↦ s.exchangeElement i ^ r * (x : B) ^ r
    let q : ℕ → B := fun l ↦ s.exchangeElement j ^ l * (z : B) ^ l
    let k := f (m, n) * (↑(z ^ (-n) : Bˣ) : B) * ↑(x ^ (-m) : Bˣ)
    have hprod : ∃ d ∈ s.pairCoefficientAlgebra i j,
        k = d * (q (-n).toNat * p (-m).toNat) := by
      by_cases hm : 0 < (-m).toNat
      · by_cases hn : 0 < (-n).toNat
        · obtain ⟨d, he⟩ := hdiv _ _ hm hn
            ⟨⟨⟨a, ha⟩, rfl⟩, ⟨⟨b, hb'⟩, Subtype.ext (heb.symm.trans hea)⟩⟩
          exact ⟨d, d.property, hea.trans (congrArg Subtype.val he).symm⟩
        · have hq : q (-n).toNat = 1 := by simp [q, Nat.eq_zero_of_not_pos hn]
          exact ⟨a, ha, by rw [hq, one_mul]; exact hea⟩
      · have hp : p (-m).toNat = 1 := by simp [p, Nat.eq_zero_of_not_pos hm]
        exact ⟨b, hb', by rw [hp, mul_one]; exact heb⟩
    obtain ⟨d, hd, he⟩ := hprod
    have hrecover : k * (↑(x ^ m : Bˣ) : B) * ↑(z ^ n : Bˣ) = f (m, n) := by
      simp only [k, zpow_neg, Units.inv_mul_cancel_right]
    rw [he, mul_assoc d, mul_assoc d] at hrecover
    rw [← hrecover]
    exact (s.pairExchangeAlgebra i j).mul_mem
      (s.pairCoefficientAlgebra_le_pairExchangeAlgebra i j hd)
      (hi.exchange_pow_product_mul_mem_pairExchangeAlgebra hj hne m n)
  · rw [s.pairExchangeAlgebra_comm i j]
    exact hj.pairExchangeAlgebra_le_chartAlgebra

/-- Re-rooting at the first mutation in a commuting pair gives the same two-exchange
algebra. The first direction exchanges its old and new coordinates, and the second
direction has the same exchange element. -/
theorem IsMutation.pairExchangeAlgebra_eq_of_commuting (hi : s.IsMutation i t)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0) :
    t.pairExchangeAlgebra i j = s.pairExchangeAlgebra i j := by
  rw [pairExchangeAlgebra_def, pairExchangeAlgebra_def, hi.pairCoefficientAlgebra_eq,
    hi.coordinate_eq, hi.coordinate_eq_of_ne _ (row.injective.ne hne.symm),
    hi.exchangeElement_eq_coordinate, hi.exchangeElement_eq_of_matrix_row_eq_zero hne.symm hzero]
  congr 1
  ext a
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The two-exchange algebra for a commuting pair lies in the chart after mutating
at the first direction and then the second. -/
theorem IsMutation.pairExchangeAlgebra_le_chartAlgebra_of_commuting
    (hi : s.IsMutation i t) (hj : t.IsMutation j v) (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0) :
    s.pairExchangeAlgebra i j ≤ v.chartAlgebra Set.univ := by
  rw [← hi.pairExchangeAlgebra_eq_of_commuting hne hzero, t.pairExchangeAlgebra_comm i j]
  exact hj.pairExchangeAlgebra_le_chartAlgebra

section CommRing

variable {S D : Type*} [CommRing S] [CommRing D] [Algebra S D]
  {c' : CoefficientSystem 𝕂 S} {u' : Sˣ} {s t v : Seed c' row u' D}

/-- In a commutative ambient ring, the commuting chart intersection requires only the
intersection of the principal ideals generated by the exchange numerators in the common
coefficient algebra to be the principal ideal generated by their product. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_principal_ideal_intersection
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hne : i ≠ j)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hdiv : Ideal.span {s.pairExchangeNumerator hne hzero (Or.inl rfl)} ⊓
      Ideal.span {s.pairExchangeNumerator hne hzero (Or.inr rfl)} =
      Ideal.span {s.pairExchangeNumerator hne hzero (Or.inl rfl) *
        s.pairExchangeNumerator hne hzero (Or.inr rfl)}) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  let A := s.pairCoefficientAlgebra i j
  let a := s.pairExchangeNumerator hne hzero (Or.inl rfl)
  let b := s.pairExchangeNumerator hne hzero (Or.inr rfl)
  have hreg (z : A) (hz : IsUnit (z : D)) : IsSMulRegular A z :=
    fun _ _ he ↦ Subtype.ext (hz.mul_left_cancel (congrArg ((↑) : A → D) he))
  have ha : IsSMulRegular A a := hreg a (by
    simpa only [a, coe_pairExchangeNumerator] using
      hi.isUnit_exchangeElement.mul (s.chart.monomial (single (row i) 1)).isUnit)
  have hb : IsSMulRegular A b := hreg b (by
    simpa only [b, coe_pairExchangeNumerator] using
      hj.isUnit_exchangeElement.mul (s.chart.monomial (single (row j) 1)).isUnit)
  refine chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting hi hj hne hzero
    (fun r l _ _ ↦ ?_)
  simp only [pairExchangePow_eq_pow_pairExchangeNumerator]
  rintro z ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hz : z ∈ Ideal.span {a ^ r} ⊓ Ideal.span {b ^ l} :=
    Submodule.mem_inf.2 ⟨Ideal.mem_span_singleton'.2 ⟨x, hx⟩,
      Ideal.mem_span_singleton'.2 ⟨y, hy⟩⟩
  have hpow : Ideal.span {a ^ r} ⊓ Ideal.span {b ^ l} = Ideal.span {a ^ r * b ^ l} :=
    Ideal.span_singleton_pow_inf_span_singleton_pow_eq_span_singleton_mul_of_isSMulRegular
      ha hb hdiv r l
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hpow ▸ hz)
  exact ⟨w, by simpa only [a, b, mul_comm] using hw⟩

end CommRing

end Commuting

section CommutingIndependent

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {i j k : K}

private theorem dividedColumn_pair_mem_pairLattice (s : Seed c row u B)
    (hzero : s.state.exchange.matrix (row i) j = 0) :
    s.state.dividedColumnVector i ∈ pairLattice (row i) (row j) ∧
    s.state.dividedColumnVector j ∈ pairLattice (row i) (row j) := by
  have hzero' : s.state.exchange.matrix (row j) i = 0 :=
    s.state.exchange.isSkewSymmetrizer.apply_eq_zero_iff.mp hzero
  simp [mem_pairLattice, (s.state.dividedColumn_eq_zero_iff i (row j)).mpr hzero',
    (s.state.dividedColumn_eq_zero_iff j (row i)).mpr hzero]

private theorem exchangePowerMonomial_mem_pairCoefficientAlgebra_units (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    (hk : k = i ∨ k = j) (n : ℕ) :
    s.exchangePowerMonomial k n ∈ (s.pairCoefficientAlgebra i j).toSubmonoid.units := by
  rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice]
  apply s.exchangePowerMonomial_mem_units k n (pairLattice (row i) (row j))
  have hzero' : s.state.exchange.matrix (row j) i = 0 :=
    s.state.exchange.isSkewSymmetrizer.apply_eq_zero_iff.mp hzero
  rcases hk with rfl | rfl
  · simp [mem_pairLattice, s.state.exchangeExponent_apply_of_ne k 0 (row.injective.ne hne.symm),
      (s.state.dividedColumn_eq_zero_iff k (row j)).mpr hzero',
      Finsupp.single_eq_of_ne (row.injective.ne hne.symm)]
  · simp [mem_pairLattice, s.state.exchangeExponent_apply_of_ne k 0 (row.injective.ne hne),
      (s.state.dividedColumn_eq_zero_iff k (row i)).mpr hzero,
      Finsupp.single_eq_of_ne (row.injective.ne hne)]

private noncomputable def pairDividedColumnMap (s : Seed c row u B)
    (hzero : s.state.exchange.matrix (row i) j = 0) :
    ℤ × ℤ →+ (pairLattice (row i) (row j)).toIntSubmodule :=
  let f := (LinearMap.id (R := ℤ)).smulRight (s.state.dividedColumnVector i)
  let g := (LinearMap.id (R := ℤ)).smulRight (s.state.dividedColumnVector j)
  (LinearMap.codRestrict _ (f.coprod g) fun p ↦ by
    simpa only [f, g, LinearMap.coprod_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      AddSubgroup.mem_toIntSubmodule] using
      add_mem (zsmul_mem (dividedColumn_pair_mem_pairLattice s hzero).1 p.1)
        (zsmul_mem (dividedColumn_pair_mem_pairLattice s hzero).2 p.2)).toAddMonoidHom

private theorem exchangePowerFactor_comm_pairCoefficientAlgebra (s : Seed c row u B)
    (hk : k = i ∨ k = j) (n : ℕ) {c₀ : B}
    (hc₀ : c₀ ∈ s.pairCoefficientAlgebra i j) :
    s.exchangePowerFactor k n * c₀ = c₀ * s.exchangePowerFactor k n := by
  have hc : c₀ ∈ s.chart.subalgebra (pairLattice (row i) (row j)) :=
    s.pairCoefficientAlgebra_eq_subalgebra_pairLattice i j ▸ hc₀
  have hcent := s.exchangePowerFactor_mem_centralizer k n (pairLattice (row i) (row j))
    (fun a ha ↦ by rcases hk with rfl | rfl <;> simp [(mem_pairLattice.mp ha).1,
      (mem_pairLattice.mp ha).2])
  exact ((Subalgebra.mem_centralizer_iff R).mp hcent c₀ hc).symm

private theorem mem_range_mul_exchangePowerFactor_of_mem_range_pairExchangePow
    (s : Seed c row u B) (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    (hk : k = i ∨ k = j) (n : ℕ) {x : s.pairCoefficientAlgebra i j}
    (hx : x ∈ Set.range (· * s.pairExchangePow hne hzero hk n)) :
    (x : B) ∈ Set.range fun a :
        s.chart.subalgebra (pairLattice (row i) (row j)).toIntSubmodule ↦
      (a : B) * s.exchangePowerFactor k n := by
  obtain ⟨d, hd⟩ := hx
  have hM := Submonoid.val_mem_of_mem_units _
    (exchangePowerMonomial_mem_pairCoefficientAlgebra_units s hne hzero hk n)
  refine ⟨⟨(d : B) * (s.exchangePowerMonomial k n : B),
    by simpa only [BasedChart.subalgebra_toIntSubmodule,
      ← pairCoefficientAlgebra_eq_subalgebra_pairLattice] using
        (s.pairCoefficientAlgebra i j).mul_mem d.property hM⟩, ?_⟩
  rw [← hd, Subalgebra.coe_mul, coe_pairExchangePow, s.exchangeElement_pow_mul_coordinate_pow]
  dsimp only
  rw [mul_assoc, (exchangePowerFactor_comm_pairCoefficientAlgebra s hk n hM).symm]

private theorem zpow_pairDividedColumnMap_form_eq_one (s : Seed c row u B)
    (hzero : s.state.exchange.matrix (row i) j = 0) (a : ℤ × ℤ)
    (b : (pairLattice (row i) (row j)).toIntSubmodule) :
    u ^ (s.form (pairDividedColumnMap s hzero a : I →₀ ℤ) (b : I →₀ ℤ)) = 1 := by
  have hb := mem_pairLattice.mp ((AddSubgroup.mem_toIntSubmodule _ _).mp b.property)
  simp [pairDividedColumnMap, LinearMap.smulRight_apply, map_add,
    s.form_dividedColumnVector_eq_zero i hb.1, s.form_dividedColumnVector_eq_zero j hb.2]

private theorem mul_inv_exchangePowerMonomial_mul_pairExchangePow (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0) (r l : ℕ) (e : B)
    (hMi : ((s.exchangePowerMonomial i r)⁻¹ : Bˣ).val ∈ s.pairCoefficientAlgebra i j)
    (hMj : ((s.exchangePowerMonomial j l)⁻¹ : Bˣ).val ∈ s.pairCoefficientAlgebra i j) :
    e * (((s.exchangePowerMonomial i r)⁻¹ : Bˣ).val *
        ((s.exchangePowerMonomial j l)⁻¹ : Bˣ).val) *
      ((s.pairExchangePow hne hzero (Or.inr rfl) l : B) *
        (s.pairExchangePow hne hzero (Or.inl rfl) r : B)) =
      e * (s.exchangePowerFactor j l * s.exchangePowerFactor i r) := by
  set mi := s.exchangePowerMonomial i r
  set mj := s.exchangePowerMonomial j l
  set Pi := s.exchangePowerFactor i r
  set Pj := s.exchangePowerFactor j l
  have hcancel {a : Bˣ} {p : B} (h : p * ((a⁻¹ : Bˣ) : B) = ((a⁻¹ : Bˣ) : B) * p) :
      ((a⁻¹ : Bˣ) : B) * (p * (a : B)) = p := by
    rw [← mul_assoc, ← h, mul_assoc, Units.inv_mul, mul_one]
  have hMi_Pj := exchangePowerFactor_comm_pairCoefficientAlgebra s (Or.inr rfl) l hMi
  have hMj_Pj := exchangePowerFactor_comm_pairCoefficientAlgebra s (Or.inr rfl) l hMj
  have hMi_Pi := exchangePowerFactor_comm_pairCoefficientAlgebra s (Or.inl rfl) r hMi
  simp only [coe_pairExchangePow, s.exchangeElement_pow_mul_coordinate_pow]
  calc e * (((mi⁻¹ : Bˣ) : B) * ((mj⁻¹ : Bˣ) : B)) * ((Pj * (mj : B)) * (Pi * (mi : B)))
      = e * (((mi⁻¹ : Bˣ) : B) * ((((mj⁻¹ : Bˣ) : B) * (Pj * (mj : B))) * (Pi * (mi : B)))) := by
        simp only [mul_assoc]
    _ = e * (((mi⁻¹ : Bˣ) : B) * (Pj * (Pi * (mi : B)))) := by rw [hcancel hMj_Pj]
    _ = e * ((((mi⁻¹ : Bˣ) : B) * Pj) * (Pi * (mi : B))) := by simp only [mul_assoc]
    _ = e * (Pj * (((mi⁻¹ : Bˣ) : B) * (Pi * (mi : B)))) := by rw [← hMi_Pj, mul_assoc]
    _ = e * (Pj * Pi) := by rw [hcancel hMi_Pi]

/-- For a commuting pair, independent exchange columns imply simultaneous left divisibility
for the ordered exchange powers. -/
theorem pairExchangeDivisibility_of_linearIndependent (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.PairExchangeDivisibility hne hzero := by
  intro r l _ _
  dsimp only
  let N := (pairLattice (row i) (row j)).toIntSubmodule
  let φ := pairDividedColumnMap s hzero
  have hind' := s.state.linearIndependent_pair_dividedColumnVector hind
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨a, b⟩ h ↦ ?_
    have hzero' : a • s.state.dividedColumnVector i + b • s.state.dividedColumnVector j = 0 := by
      simpa [φ, pairDividedColumnMap, LinearMap.smulRight_apply] using congrArg Subtype.val h
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp hind' a b hzero'
    exact Prod.ext ha hb
  have hinter := BasedChart.range_mul_laurentEval_inter s.chart N φ hφ
    (zpow_pairDividedColumnMap_form_eq_one s hzero)
    (fun a b ↦ by rw [← s.isAlt.neg_eq, zpow_neg, zpow_pairDividedColumnMap_form_eq_one, inv_one])
    (s.exchangePowerPolynomial j l).toLaurent
    (g := (s.exchangePowerPolynomial i r).toLaurent)
    (by rw [LaurentPolynomial.leadingCoeff_toLaurent]
        exact s.isUnit_exchangePowerPolynomial_leadingCoeff i r)
  intro x hx
  have hxf := mem_range_mul_exchangePowerFactor_of_mem_range_pairExchangePow s hne hzero
    (Or.inr rfl) l hx.2
  have hxg := mem_range_mul_exchangePowerFactor_of_mem_range_pairExchangePow s hne hzero
    (Or.inl rfl) r hx.1
  have hPi : laurentEval (s.chart.monomial (φ (1, 0) : I →₀ ℤ))
      (s.exchangePowerPolynomial i r).toLaurent = s.exchangePowerFactor i r := by
    simp [φ, pairDividedColumnMap, LinearMap.smulRight_apply, exchangePowerFactor_def]
  have hPj : laurentEval (s.chart.monomial (φ (0, 1) : I →₀ ℤ))
      (s.exchangePowerPolynomial j l).toLaurent = s.exchangePowerFactor j l := by
    simp [φ, pairDividedColumnMap, LinearMap.smulRight_apply, exchangePowerFactor_def]
  rw [hPj, hPi] at hinter
  have hmem : (x : B) ∈ Set.range fun a : s.chart.subalgebra N ↦
      (a : B) * (s.exchangePowerFactor j l * s.exchangePowerFactor i r) :=
    hinter ▸ Set.mem_inter hxf hxg
  obtain ⟨e, he⟩ := hmem
  have hMi2 := Submonoid.inv_val_mem_of_mem_units _
    (exchangePowerMonomial_mem_pairCoefficientAlgebra_units s hne hzero (Or.inl rfl) r)
  have hMj2 := Submonoid.inv_val_mem_of_mem_units _
    (exchangePowerMonomial_mem_pairCoefficientAlgebra_units s hne hzero (Or.inr rfl) l)
  have he' : (e : B) ∈ s.pairCoefficientAlgebra i j := by
    simpa only [N, BasedChart.subalgebra_toIntSubmodule,
      ← pairCoefficientAlgebra_eq_subalgebra_pairLattice] using e.property
  refine ⟨⟨(e : B), he'⟩ * (⟨_, hMi2⟩ * ⟨_, hMj2⟩), Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul]
  rw [mul_inv_exchangePowerMonomial_mul_pairExchangePow s hne hzero r l (e : B) hMi2 hMj2]
  exact he

private theorem ne_of_linearIndependent_pair_columns (s : Seed c row u B)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    i ≠ j := by
  rintro rfl
  exact Matrix.injective_pair_iff_ne.mp hind.injective rfl

section Decidable

variable [DecidableEq K] {s t v w : Seed c row u B}

/-- For two commuting directions whose exchange columns are linearly independent over the
integers, the initial chart and its two adjacent charts with all frozen coordinates inverted
intersect in the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting_linearIndependent
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hne := ne_of_linearIndependent_pair_columns s hind
  exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting hi hj hne hzero
    (s.pairExchangeDivisibility_of_linearIndependent hne hzero hind)

/-- The three-chart inclusion for commuting directions with independent exchange columns,
with all frozen coordinates inverted. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_commuting_linearIndependent
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hj' : t.IsMutation j w)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  rw [chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting_linearIndependent hi hj hzero hind]
  exact hi.pairExchangeAlgebra_le_chartAlgebra_of_commuting hj'
    (ne_of_linearIndependent_pair_columns s hind) hzero

end Decidable

end CommutingIndependent

end TauCeti.Seed
