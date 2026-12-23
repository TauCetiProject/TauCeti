/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.RingTheory.Valuation.AddValuation
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive valuations of determinants and semilinear iterates

Assign each basis vector an initial weight `b i` and a slope `s i`. An entry in row `i`
and column `j` of a semilinear operator has weight at least `b i - b j + s i` if it
carries the initial filtration into the filtration shifted by the row slope.
The weights cancel in each determinant term, leaving the sum of slopes. For monomial
matrices attaining the entry bounds, this gives the exact degree.

If the scalar endomorphism never decreases valuations and the operator only sends
vectors towards weakly smaller slopes, the coordinates of the iterates of a vector
starting in the initial filtration have bounds `b i + m * s i` at step `m`.
In the determinant of the first `n` iterates, each pair of slopes contributes at least
its minimum, independently of row order. The bound also holds when leading terms cancel.

## Main results

* `Matrix.le_addValuation_det_of_sub_add_le` and
  `Matrix.addValuation_det_eq_sum_of_permutation` give the degree estimate and equality.
* `Matrix.le_addValuation_det_of_affine_le` gives the bound for affine row estimates.
* `Module.Basis.le_addValuation_det_iterate` applies this to the cyclic determinant.
-/

public section

open Finset Module
variable {R Γ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ] {n : ℕ}

variable {ι : Type*}

/-- A common lower bound for all permutation sums bounds the valuation of the determinant. -/
theorem Matrix.le_addValuation_det_of_forall_perm [Fintype ι] [DecidableEq ι]
    (v : AddValuation R Γ) (A : Matrix ι ι R) (b : Γ)
    (h : ∀ σ : Equiv.Perm ι, b ≤ ∑ i, v (A (σ i) i)) : b ≤ v A.det := by
  rw [Matrix.det_apply']
  apply AddValuation.map_le_sum
  intro σ _
  rw [AddValuation.map_mul, AddValuation.map_units_intCast, zero_add, AddValuation.map_prod]
  exact h σ

section

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Row and column weights cancel, leaving the sum of the slopes as a lower bound. -/
theorem Matrix.le_addValuation_det_of_sub_add_le [Fintype ι] [DecidableEq ι]
    (v : AddValuation R (WithTop G))
    (A : Matrix ι ι R) (b s : ι → G)
    (h : ∀ i j, A i j ≠ 0 → ↑(b i - b j + s i) ≤ v (A i j)) :
    ↑(∑ i, s i) ≤ v A.det := by
  apply Matrix.le_addValuation_det_of_forall_perm
  intro σ
  have he : (∑ i, (b (σ i) - b i + s (σ i))) = ∑ i, s i := by
    rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp σ b, Equiv.sum_comp σ s,
      sub_self, zero_add]
  rw [← he, WithTop.coe_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hz : A (σ i) i = 0
  · simp [hz]
  exact h _ _ hz

/-- A matrix supported on a permutation with the prescribed weights has determinant
valuation equal to the sum of its slopes. -/
theorem Matrix.addValuation_det_eq_sum_of_permutation [Fintype ι] [DecidableEq ι]
    (v : AddValuation R (WithTop G))
    (A : Matrix ι ι R) (b s : ι → G) (σ : Equiv.Perm ι)
    (h : ∀ i, v (A (σ i) i) = ↑(b (σ i) - b i + s (σ i)))
    (hz : ∀ i j, i ≠ σ j → A i j = 0) :
    v A.det = ↑(∑ i, s i) := by
  have hd : A.submatrix σ id = Matrix.diagonal (fun i ↦ A (σ i) i) := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [Matrix.diagonal_apply_ne _ hij, hz _ _ (σ.injective.ne hij)]
  have he := congrArg v (Matrix.det_permute σ A)
  rw [hd, Matrix.det_diagonal, AddValuation.map_prod, AddValuation.map_mul,
    AddValuation.map_units_intCast, zero_add] at he
  rw [← he]
  simp_rw [h]
  rw [← WithTop.coe_sum, sum_add_distrib, sum_sub_distrib, Equiv.sum_comp σ b,
    Equiv.sum_comp σ s, sub_self, zero_add]

end

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Each pair contributes its later entry to the index-weighted sum, hence at least
the smaller of the two entries. The double sum also includes the diagonal. -/
theorem Fin.sum_sum_min_le_sum_add_two_mul_sum (s : Fin n → K) :
    (∑ i, ∑ j, min (s i) (s j)) ≤ ∑ i, s i + 2 * ∑ i, (i.val : K) * s i := by
  let f (i j : Fin n) := if j < i then s i else 0
  have he (i : Fin n) : (∑ j, f i j) = (i.val : K) * s i := by
    have hh : (univ.filter fun j ↦ j < i) = Iio i := by ext; simp
    simp [f, ← sum_filter, hh]
  calc
    _ ≤ ∑ i, ∑ j, ((if j = i then s i else 0) + f i j + f j i) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      rcases lt_trichotomy j i with h | rfl | h
      · simp [f, h, h.ne, h.not_gt]
      · simp [f]
      · simp [f, h, h.ne', h.not_gt]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      rw [sum_comm (f := fun i j ↦ f j i)]
      simp_rw [he]
      ring

/-- Symmetric lower bound for an index-weighted sum in terms of pairwise distances. -/
theorem Fin.sum_sub_sum_abs_sub_le_sum_mul (s : Fin n → K) :
    ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4 ≤
      ∑ i, (i.val : K) * s i := by
  have he (i j : Fin n) : |s i - s j| = s i + s j - 2 * min (s i) (s j) := by
    rcases le_total (s i) (s j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  linarith [Fin.sum_sum_min_le_sum_add_two_mul_sum s]

/-- A lower bound for the determinant when the entry bounds vary affinely along each row. -/
theorem Matrix.le_addValuation_det_of_affine_le
    (v : AddValuation R (WithTop K)) (A : Matrix (Fin n) (Fin n) R)
    (b s : Fin n → K)
    (h : ∀ i j, ↑(b i + (j.val : K) * s i) ≤ v (A i j)) :
    ↑((∑ i, b i) + ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4) ≤ v A.det := by
  apply Matrix.le_addValuation_det_of_forall_perm
  intro σ
  have hb := Fin.sum_sub_sum_abs_sub_le_sum_mul (s ∘ σ)
  simp only [Function.comp_apply] at hb
  have hs (i : Fin n) : (∑ j, |s (σ i) - s (σ j)|) = ∑ j, |s (σ i) - s j| :=
    Equiv.sum_comp σ (fun j ↦ |s (σ i) - s j|)
  simp_rw [hs] at hb
  rw [Equiv.sum_comp σ s, Equiv.sum_comp σ (fun i ↦ ∑ j, |s i - s j|)] at hb
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ ↦ h (σ j) j))
  rw [← WithTop.coe_sum, WithTop.coe_le_coe, sum_add_distrib, Equiv.sum_comp σ b]
  linarith

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- The valuation of each coordinate grows at least at its row slope when nonzero
matrix entries carry larger slopes to smaller ones or preserve them. -/
theorem Module.Basis.le_addValuation_repr_iterate
    (v : AddValuation R (WithTop K)) (B : Basis ι R V)
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : ι → K)
    (hD : ∀ i j, B.repr (D (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i) ∧ s i ≤ s j)
    (x : V) (hx : ∀ i, ↑(b i) ≤ v (B.repr x i)) (m : ℕ) (i : ι) :
    ↑(b i + (m : K) * s i) ≤ v (B.repr (D^[m] x) i) := by
  induction m generalizing i with
  | zero => simpa using hx i
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← B.linearCombination_repr (D^[m] x),
      Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smulₛₗ, RingHom.id_apply, sum_apply, smul_apply,
      smul_eq_mul]
    apply AddValuation.map_le_sum
    intro j _
    by_cases hz : B.repr (D (B j)) i = 0
    · simp [hz]
    obtain ⟨hl, hs⟩ := hD i j hz
    rw [AddValuation.map_mul]
    refine le_trans ?_ (add_le_add ((ih j).trans (hv _)) hl)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := K) m)]

/-- Lower bound for the valuation of the determinant of the first `n` iterates of `x`,
starting at the zeroth iterate. No linear independence assumption is needed. -/
theorem Module.Basis.le_addValuation_det_iterate
    (v : AddValuation R (WithTop K)) (B : Basis (Fin n) R V)
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : Fin n → K)
    (hD : ∀ i j, B.repr (D (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i) ∧ s i ≤ s j)
    (x : V) (hx : ∀ i, ↑(b i) ≤ v (B.repr x i)) :
    ↑((∑ i, b i) + ((n : K) - 1) / 2 * ∑ i, s i - (∑ i, ∑ j, |s i - s j|) / 4) ≤
      v (B.det fun i ↦ D^[i.val] x) := by
  rw [Basis.det_apply]
  apply Matrix.le_addValuation_det_of_affine_le
  intro i j
  rw [Basis.toMatrix_apply]
  exact Module.Basis.le_addValuation_repr_iterate v B σ hv D b s hD x hx j.val i
