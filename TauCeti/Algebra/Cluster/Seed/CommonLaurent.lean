/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.InteractingExchange
public import TauCeti.Algebra.Cluster.Seed.UpperBound
public import TauCeti.Algebra.Cluster.Seed.Word

import Mathlib.Algebra.Ring.Hom.InjSurj
import TauCeti.Algebra.Cluster.BasedChart.Divisibility
import TauCeti.Algebra.Cluster.BasedChart.Specialization
import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization
import TauCeti.Algebra.Cluster.Seed.CentralPrincipalExtension
import TauCeti.Algebra.Cluster.Seed.PolynomialExchange
import TauCeti.Algebra.Cluster.Seed.Specialization
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Upper-bound invariance and the common Laurent phenomenon

This file completes the two-direction chart intersection in the commuting case when the
two exchange columns are rationally independent, proves invariance of the full-frozen
upper bound along reachable seeds under full column rank, and deduces the rank-free common
Laurent phenomenon in any ambient division ring.

For commuting directions with independent columns, the divided-column lattice provides a
central two-variable Laurent subalgebra in the common coefficient algebra. Separated
divisibility in the based chart applies to the exchange power polynomials, and absorbing
the exchange power monomials yields the simultaneous divisibility hypothesis of
`chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting`.

Combining the commuting and interacting local inclusions gives upper-bound invariance
along every word in the total class of admissible full-rank seeds. Lifting any admissible
seed in a division ring to its central principal extension, applying the full-rank
theorem there, and specializing the added central frozen coordinates back to one proves
that every reachable coordinate lies in the initial chart algebra without any rank
assumption.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §5, Proposition 5.7, and Corollary 5.2.
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and
  double Bruhat cells*, Duke Mathematical Journal 126 (2005), §1, Corollary 1.9, and
  Proposition 4.3.
* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, Journal of the
  American Mathematical Society 15 (2002), Theorem 3.1.
-/

public section

namespace TauCeti.Seed

open Finsupp

section CommutingIndependent

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t v w : Seed c row u B} {i j k : K}

private theorem pairExchangePow_eq_exchangePowerFactor_mul (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    (hk : k = i ∨ k = j) (n : ℕ) :
    (s.pairExchangePow hne hzero hk n : B) =
      s.exchangePowerFactor k n * (s.exchangePowerMonomial k n : B) := by
  rw [coe_pairExchangePow, s.exchangeElement_pow_eq_exchangePowerFactor_mul k n,
    exchangePowerMonomial_def, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, mul_assoc]

private theorem dividedColumn_pair_mem_pairLattice (s : Seed c row u B)
    (hzero : s.state.exchange.matrix (row i) j = 0) :
    s.state.dividedColumnVector i ∈ pairLattice (row i) (row j) ∧
    s.state.dividedColumnVector j ∈ pairLattice (row i) (row j) := by
  have hzero' : s.state.exchange.matrix (row j) i = 0 :=
    s.state.exchange.isSkewSymmetrizer.apply_eq_zero_iff.mp hzero
  simp [mem_pairLattice, (s.state.dividedColumn_eq_zero_iff i (row j)).mpr hzero',
    (s.state.dividedColumn_eq_zero_iff j (row i)).mpr hzero]

private theorem dividedColumn_pair_injective (s : Seed c row u B)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    Function.Injective fun p : ℤ × ℤ ↦
      p.1 • s.state.dividedColumnVector i + p.2 • s.state.dividedColumnVector j := by
  intro ⟨a, b⟩ ⟨a', b'⟩ h
  have hzero : (a - a') • s.state.dividedColumnVector i +
      (b - b') • s.state.dividedColumnVector j = 0 := by
    have h' : a • s.state.dividedColumnVector i + b • s.state.dividedColumnVector j =
        a' • s.state.dividedColumnVector i + b' • s.state.dividedColumnVector j := h
    calc (a - a') • s.state.dividedColumnVector i + (b - b') • s.state.dividedColumnVector j
        = (a • s.state.dividedColumnVector i + b • s.state.dividedColumnVector j) -
            (a' • s.state.dividedColumnVector i + b' • s.state.dividedColumnVector j) := by
          module
      _ = 0 := sub_eq_zero.mpr h'
  let ri := ((s.state.polynomial i).degree : ℤ)
  let rj := ((s.state.polynomial j).degree : ℤ)
  have hcol := (Fintype.linearIndependent_iff.mp hind)
      ![(a - a') * rj, (b - b') * ri] (by
        ext x
        have hx := congrArg (fun v : I →₀ ℤ ↦ ri * rj * v x) hzero
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          ExchangeData.dividedColumnVector_apply, Finsupp.zero_apply, mul_zero] at hx
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
        calc (a - a') * rj * s.state.exchange.matrix x i +
              (b - b') * ri * s.state.exchange.matrix x j
            = (a - a') * rj * (ri * s.state.dividedColumn i x) +
                (b - b') * ri * (rj * s.state.dividedColumn j x) := by
              rw [s.state.mul_dividedColumn i x, s.state.mul_dividedColumn j x]
          _ = ri * rj * ((a - a') * s.state.dividedColumn i x +
                (b - b') * s.state.dividedColumn j x) := by ring
          _ = 0 := hx)
  have h0 := mul_eq_zero.mp (hcol 0) |>.resolve_right (s.state.degree_ne_zero_int j)
  have h1 := mul_eq_zero.mp (hcol 1) |>.resolve_right (s.state.degree_ne_zero_int i)
  exact Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)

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
    ℤ × ℤ →+ (pairLattice (row i) (row j)).toIntSubmodule where
  toFun p := ⟨p.1 • s.state.dividedColumnVector i + p.2 • s.state.dividedColumnVector j,
    add_mem (zsmul_mem (dividedColumn_pair_mem_pairLattice s hzero).1 _)
      (zsmul_mem (dividedColumn_pair_mem_pairLattice s hzero).2 _)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp [add_smul]; module)

private theorem pairExchangeFactor_comm_pairCoefficientAlgebra (s : Seed c row u B)
    (hne : i ≠ j) (hk : k = i ∨ k = j) (n : ℕ) {c₀ : B}
    (hc₀ : c₀ ∈ s.pairCoefficientAlgebra i j) :
    s.exchangePowerFactor k n * c₀ = c₀ * s.exchangePowerFactor k n := by
  have hc : c₀ ∈ s.chart.subalgebra (pairLattice (row i) (row j)) :=
    s.pairCoefficientAlgebra_eq_subalgebra_pairLattice i j ▸ hc₀
  have hcent := s.exchangePowerFactor_mem_centralizer k n (pairLattice (row i) (row j))
    (fun a ha ↦ by rcases hk with rfl | rfl <;> simp [(mem_pairLattice.mp ha).1,
      (mem_pairLattice.mp ha).2])
  exact ((Subalgebra.mem_centralizer_iff R).mp hcent c₀ hc).symm

private theorem chart_subalgebra_pairLattice_toIntSubmodule (s : Seed c row u B) (i j : K) :
    s.chart.subalgebra (pairLattice (row i) (row j)).toIntSubmodule =
      s.pairCoefficientAlgebra i j := by
  rw [pairCoefficientAlgebra_eq_subalgebra_pairLattice, BasedChart.subalgebra_eq_adjoin,
    BasedChart.subalgebra_eq_adjoin, AddSubgroup.coe_toIntSubmodule]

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
    (chart_subalgebra_pairLattice_toIntSubmodule s i j).symm ▸
      (s.pairCoefficientAlgebra i j).mul_mem d.property hM⟩, ?_⟩
  rw [← hd, Subalgebra.coe_mul, pairExchangePow_eq_exchangePowerFactor_mul]
  dsimp only
  rw [mul_assoc, (pairExchangeFactor_comm_pairCoefficientAlgebra s hne hk n hM).symm]

private theorem pairDividedColumnMap_form_eq_zero (s : Seed c row u B)
    (hzero : s.state.exchange.matrix (row i) j = 0) (a : ℤ × ℤ)
    (b : (pairLattice (row i) (row j)).toIntSubmodule) :
    u ^ (s.form (pairDividedColumnMap s hzero a : I →₀ ℤ) (b : I →₀ ℤ)) = 1 := by
  have hb := mem_pairLattice.mp ((AddSubgroup.mem_toIntSubmodule _ _).mp b.property)
  simp [pairDividedColumnMap, map_add,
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
  have hMi_Pj := pairExchangeFactor_comm_pairCoefficientAlgebra s hne (Or.inr rfl) l hMi
  have hMj_Pj := pairExchangeFactor_comm_pairCoefficientAlgebra s hne (Or.inr rfl) l hMj
  have hMi_Pi := pairExchangeFactor_comm_pairCoefficientAlgebra s hne (Or.inl rfl) r hMi
  rw [pairExchangePow_eq_exchangePowerFactor_mul, pairExchangePow_eq_exchangePowerFactor_mul]
  calc e * (((mi⁻¹ : Bˣ) : B) * ((mj⁻¹ : Bˣ) : B)) * ((Pj * (mj : B)) * (Pi * (mi : B)))
      = e * (((mi⁻¹ : Bˣ) : B) * ((((mj⁻¹ : Bˣ) : B) * (Pj * (mj : B))) * (Pi * (mi : B)))) := by
        simp only [mul_assoc]
    _ = e * (((mi⁻¹ : Bˣ) : B) * (Pj * (Pi * (mi : B)))) := by rw [hcancel hMj_Pj]
    _ = e * ((((mi⁻¹ : Bˣ) : B) * Pj) * (Pi * (mi : B))) := by simp only [mul_assoc]
    _ = e * (Pj * (((mi⁻¹ : Bˣ) : B) * (Pi * (mi : B)))) := by rw [← hMi_Pj, mul_assoc]
    _ = e * (Pj * Pi) := by rw [hcancel hMi_Pi]

private theorem pairExchangePow_divisibility_of_linearIndependent (s : Seed c row u B)
    (hne : i ≠ j) (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j])
    (r l : ℕ) :
    Set.range (· * s.pairExchangePow hne hzero (Or.inl rfl) r) ∩
      Set.range (· * s.pairExchangePow hne hzero (Or.inr rfl) l) ⊆
      Set.range (· * (s.pairExchangePow hne hzero (Or.inr rfl) l *
        s.pairExchangePow hne hzero (Or.inl rfl) r)) := by
  let N := (pairLattice (row i) (row j)).toIntSubmodule
  let φ := pairDividedColumnMap s hzero
  have hφ : Function.Injective φ := fun p q h ↦
    dividedColumn_pair_injective s hind (congrArg Subtype.val h)
  have hinter := BasedChart.range_mul_laurentEval_inter s.chart N φ hφ
    (pairDividedColumnMap_form_eq_zero s hzero)
    (fun a b ↦ by rw [← s.isAlt.neg_eq, zpow_neg, pairDividedColumnMap_form_eq_zero, inv_one])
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
    simp [φ, pairDividedColumnMap, exchangePowerFactor_def]
  have hPj : laurentEval (s.chart.monomial (φ (0, 1) : I →₀ ℤ))
      (s.exchangePowerPolynomial j l).toLaurent = s.exchangePowerFactor j l := by
    simp [φ, pairDividedColumnMap, exchangePowerFactor_def]
  rw [hPj, hPi] at hinter
  have hmem : (x : B) ∈ Set.range fun a : s.chart.subalgebra N ↦
      (a : B) * (s.exchangePowerFactor j l * s.exchangePowerFactor i r) :=
    hinter ▸ Set.mem_inter hxf hxg
  obtain ⟨e, he⟩ := hmem
  have hMi2 := Submonoid.inv_val_mem_of_mem_units _
    (exchangePowerMonomial_mem_pairCoefficientAlgebra_units s hne hzero (Or.inl rfl) r)
  have hMj2 := Submonoid.inv_val_mem_of_mem_units _
    (exchangePowerMonomial_mem_pairCoefficientAlgebra_units s hne hzero (Or.inr rfl) l)
  refine ⟨⟨(e : B), (chart_subalgebra_pairLattice_toIntSubmodule s i j) ▸ e.property⟩ *
    (⟨_, hMi2⟩ * ⟨_, hMj2⟩), Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul]
  rw [mul_inv_exchangePowerMonomial_mul_pairExchangePow s hne hzero r l (e : B) hMi2 hMj2]
  exact he

section Decidable

variable [DecidableEq K]

/-- For two commuting directions whose exchange columns are rationally independent, the
initial chart and its two adjacent charts intersect in the two-exchange algebra. -/
theorem chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting_linearIndependent
    (hi : s.IsMutation i t) (hj : s.IsMutation j v)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ =
      s.pairExchangeAlgebra i j := by
  have hne : i ≠ j := fun h ↦ by
    subst h
    exact absurd (hind.injective.ne (by decide : (0 : Fin 2) ≠ 1)) (by simp)
  exact chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting hi hj hne hzero
    fun r l _ _ ↦ pairExchangePow_divisibility_of_linearIndependent s hne hzero hind r l

/-- The three-chart inclusion for commuting directions with independent exchange columns. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_commuting_linearIndependent
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hj' : t.IsMutation j w)
    (hzero : s.state.exchange.matrix (row i) j = 0)
    (hind : LinearIndependent ℤ
      ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  have hne : i ≠ j := fun h ↦ by
    subst h
    exact absurd (hind.injective.ne (by decide : (0 : Fin 2) ≠ 1)) (by simp)
  rw [chartAlgebra_inf_inf_eq_pairExchangeAlgebra_of_commuting_linearIndependent hi hj hzero hind]
  exact hi.pairExchangeAlgebra_le_chartAlgebra_of_commuting hj' hne hzero

end Decidable

end CommutingIndependent

section DivisionRing

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [Fintype I]
  [DecidableEq I] [DecidableEq K] [DivisionRing D] [Algebra R D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  {s t v w : Seed c row u D} {i j : K}

/-- The three-chart inclusion for two directions over a division ring, assuming their exchange
columns are linearly independent when they commute. -/
theorem IsMutation.chartAlgebra_inf_inf_le_of_linearIndependent
    (hi : s.IsMutation i t) (hj : s.IsMutation j v) (hj' : t.IsMutation j w)
    (hind : s.state.exchange.matrix (row i) j = 0 →
      LinearIndependent ℤ
        ![fun a ↦ s.state.exchange.matrix a i, fun a ↦ s.state.exchange.matrix a j]) :
    s.chartAlgebra Set.univ ⊓ t.chartAlgebra Set.univ ⊓ v.chartAlgebra Set.univ ≤
      w.chartAlgebra Set.univ := by
  by_cases hzero : s.state.exchange.matrix (row i) j = 0
  · exact hi.chartAlgebra_inf_inf_le_of_commuting_linearIndependent hj hj' hzero (hind hzero)
  · exact hi.chartAlgebra_inf_inf_le_of_matrix_row_ne_zero hj hj' hzero

private theorem isTotal_admissible_linearIndependent :
    IsTotal {t : Seed c row u D | t.Admissible ∧
      LinearIndependent ℚ (t.state.exchange.matrix.map (Int.castRingHom ℚ)).col} where
  isUnit_exchangeElement := fun {_} h ↦ (admissible_iff_isUnit_exchangeElement _).mp h.1
  mem_of_isMutation := fun {a b k} ha h ↦ by
    have : Finite K := Finite.of_injective row row.injective
    refine ⟨h.admissible_iff.mpr ha.1, ?_⟩
    rw [h.state_eq, ExchangeData.mutation_exchange, ExchangeMatrix.mutation_matrix,
      linearIndependent_col_matrixMutation_iff row _ k (a.state.exchange.matrix_row_self k)]
    exact ha.2

private theorem local_chartAlgebra_inf_inf_le_of_fullRank
    (a : {t : Seed c row u D | t.Admissible ∧
      LinearIndependent ℚ (t.state.exchange.matrix.map (Int.castRingHom ℚ)).col})
    (k l : K) (hkl : k ≠ l) :
    a.val.chartAlgebra Set.univ ⊓
        (isTotal_admissible_linearIndependent.mutation a k).val.chartAlgebra Set.univ ⊓
        (isTotal_admissible_linearIndependent.mutation a l).val.chartAlgebra Set.univ ≤
      (isTotal_admissible_linearIndependent.mutation
        (isTotal_admissible_linearIndependent.mutation a k) l).val.chartAlgebra Set.univ := by
  refine (isTotal_admissible_linearIndependent.isMutation_mutation a
    k).chartAlgebra_inf_inf_le_of_linearIndependent
    (isTotal_admissible_linearIndependent.isMutation_mutation a l)
    (isTotal_admissible_linearIndependent.isMutation_mutation
      (isTotal_admissible_linearIndependent.mutation a k) l) fun _ ↦ ?_
  have hinj : Function.Injective ![k, l] := fun m n h ↦ by
    fin_cases m <;> fin_cases n <;> simp_all
  have hli := (a.property.2.comp ![k, l] hinj).restrict_scalars' ℤ
  have hcomp :
      LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap I ∘
          ![fun x ↦ a.val.state.exchange.matrix x k, fun x ↦ a.val.state.exchange.matrix x l] =
        (a.val.state.exchange.matrix.map (Int.castRingHom ℚ)).col ∘ ![k, l] := by
    ext m x
    fin_cases m <;> simp [Matrix.col_apply]
  exact (hcomp ▸ hli).of_comp (LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap I)

/-- **Upper-bound invariance**: under full column rank, the upper bound with all frozen
coordinates inverted is invariant across all reachable seeds. -/
theorem upperBound_eq_of_reachable (s : Seed c row u D) (hs : s.Admissible)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) :
    t.upperBound Set.univ = s.upperBound Set.univ := by
  obtain ⟨w, hw⟩ := (isTotal_admissible_linearIndependent.reachable_iff ⟨s, hs, hrank⟩ t).mp ht
  rw [← hw, IsTotal.mutationWord_eq_foldl]
  exact upperBound_foldl_eq_of_local Subtype.val
    (fun k a ↦ isTotal_admissible_linearIndependent.mutation a k)
    (fun k a ↦ isTotal_admissible_linearIndependent.isMutation_mutation a k) Set.univ
    local_chartAlgebra_inf_inf_le_of_fullRank ⟨s, hs, hrank⟩ w

/-- Under full column rank, the initial upper bound with all frozen coordinates inverted equals
the intersection of all reachable chart algebras. -/
theorem upperBound_eq_iInf_reachable (s : Seed c row u D) (hs : s.Admissible)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col) :
    s.upperBound Set.univ =
      ⨅ (t : Seed c row u D) (_ : s.Reachable t), t.chartAlgebra Set.univ := by
  have hfold := upperBound_eq_iInf_chartAlgebra_foldl_of_local Subtype.val
    (fun k a ↦ isTotal_admissible_linearIndependent.mutation a k)
    (fun k a ↦ isTotal_admissible_linearIndependent.isMutation_mutation a k) Set.univ
    local_chartAlgebra_inf_inf_le_of_fullRank ⟨s, hs, hrank⟩
  rw [hfold]
  simp only [← IsTotal.mutationWord_eq_foldl]
  refine le_antisymm (le_iInf₂ fun t ht ↦ ?_) (le_iInf fun w ↦ ?_)
  · obtain ⟨w, rfl⟩ := (isTotal_admissible_linearIndependent.reachable_iff ⟨s, hs, hrank⟩ t).mp ht
    exact iInf_le _ w
  · exact iInf₂_le _
      ((isTotal_admissible_linearIndependent.reachable_iff ⟨s, hs, hrank⟩ _).mpr ⟨w, rfl⟩)

private theorem coordinate_mem_chartAlgebra_of_linearIndependent (s : Seed c row u D)
    (hs : s.Admissible)
    (hrank : LinearIndependent ℚ (s.state.exchange.matrix.map (Int.castRingHom ℚ)).col)
    {t : Seed c row u D} (ht : s.Reachable t) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈ s.chartAlgebra Set.univ := by
  have hi := t.coordinate_mem_upperBound Set.univ i
  rw [upperBound_eq_of_reachable s hs hrank ht, upperBound_eq_iInf_reachable s hs hrank] at hi
  exact (Algebra.mem_iInf.mp (Algebra.mem_iInf.mp hi s) (.refl s))

private theorem linearIndependent_centralPrincipalExtension [IsDomain R] [Fintype K]
    (s : Seed c row u D) :
    LinearIndependent ℚ
      (s.centralPrincipalExtension.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
  rw [centralPrincipalExtension_state]
  exact s.state.linearIndependent_degreePrincipalExtension

private theorem exists_simultaneousPath_centralPrincipalExtension [IsDomain R] [Fintype K]
    (s : Seed c row u D) {t : Seed c row u D} (ht : s.Reachable t) :
    ∃ t₀, s.centralPrincipalExtension.Reachable t₀ ∧
      Relation.ReflTransGen
        (SimultaneousMutationStepWithin (s.centralPrincipalExtension.chart.eval.range : Set _))
        (s.centralPrincipalExtension, s) (t₀, t) := by
  refine ht.induction_on ⟨s.centralPrincipalExtension, .refl _, .refl⟩
    fun {a b k} _ hab ⟨a₀, ha₀, hpath⟩ ↦ ?_
  have hadm : a₀.Admissible := ha₀.admissible_iff.mpr (admissible_centralPrincipalExtension s)
  have hu : IsUnit (a₀.exchangeElement k) :=
    (admissible_iff_isUnit_exchangeElement a₀).mp hadm k
  obtain ⟨b₀, hb₀⟩ := (a₀.exists_isMutation_iff k).mpr hu
  have hmem : a₀.exchangeElement k ∈ s.centralPrincipalExtension.chart.eval.range := by
    rw [← hb₀.coordinate_eq, ← chartAlgebra_univ_eq_range]
    exact coordinate_mem_chartAlgebra_of_linearIndependent s.centralPrincipalExtension
      (admissible_centralPrincipalExtension s) (linearIndependent_centralPrincipalExtension s)
      (ha₀.trans hb₀.step.reachable) _
  exact ⟨b₀, ha₀.trans hb₀.step.reachable,
    .tail hpath (simultaneousMutationStepWithin_iff.mpr ⟨k, hb₀, hab, hmem⟩)⟩

/-- **Common Laurent phenomenon** (rank-free): for any seed of any coefficient system in a
division ring, every coordinate of every reachable seed lies in the initial chart algebra. -/
theorem Reachable.coordinate_mem_chartAlgebra {s t : Seed c row u D}
    (ht : s.Reachable t) (i : I) :
    (t.chart.monomial (Finsupp.single i 1) : D) ∈ s.chartAlgebra Set.univ := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R D) s.chart.algebraMap_injective
  let : Fintype K := Fintype.ofInjective row row.injective
  obtain ⟨t₀, ht₀, hpath⟩ := exists_simultaneousPath_centralPrincipalExtension s ht
  have hmem := coordinate_mem_chartAlgebra_of_linearIndependent s.centralPrincipalExtension
    (admissible_centralPrincipalExtension s) (linearIndependent_centralPrincipalExtension s)
    ht₀ (Sum.inl i)
  rw [chartAlgebra_univ_eq_range] at hmem
  obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp hmem
  have hspec :=
    s.isCentralFrozenExtension_centralPrincipalExtension.specializeFrozen_coordinates_of_path
      hpath (Sum.inl i) ha
  simp only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single] at hspec
  rw [← hspec, chartAlgebra_univ_eq_range]
  exact s.chart.specializeFrozen_mem_range _ a

/-- Every monomial of a reachable seed with nonnegative mutable exponents lies in the initial
chart algebra. -/
theorem Reachable.monomial_mem_chartAlgebra {s t : Seed c row u D}
    (ht : s.Reachable t) {a : I →₀ ℤ} (ha : ∀ k, 0 ≤ a (row k)) :
    (t.chart.monomial a : D) ∈ s.chartAlgebra Set.univ := by
  refine t.chart.monomial_mem_of_coordinate_mem t.isAlt (s.chartAlgebra Set.univ)
    (fun i _ ↦ ht.coordinate_mem_chartAlgebra i) fun i hi ↦ ?_
  have hnot : i ∉ Set.range row := by
    rintro ⟨k, rfl⟩
    exact not_lt_of_ge (ha k) hi
  rw [ht.frozen_coordinate_eq hnot]
  exact s.inv_coordinate_mem_chartAlgebra Set.univ fun _ ↦ Set.mem_univ _

/-- **Common Laurent theorem** (unique representative): for any seed of any coefficient system
in a division ring, every coordinate of every reachable seed has a unique finite expansion in
the initial based quantum torus. -/
theorem existsUnique_laurentExpansion (s : Seed c row u D)
    {t : Seed c row u D} (ht : s.Reachable t) (i : I) :
    ∃! p : QuantumTorus R (I →₀ ℤ) u s.form,
      s.chart.eval p = (t.chart.monomial (Finsupp.single i 1) : D) := by
  have hmem := ht.coordinate_mem_chartAlgebra i
  rw [chartAlgebra_univ_eq_range] at hmem
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp hmem
  exact ⟨p, hp, fun q hq ↦ s.chart.eval_injective (hq.trans hp.symm)⟩

end DivisionRing

end TauCeti.Seed
