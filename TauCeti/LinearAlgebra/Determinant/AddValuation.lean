/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Order.BigOperators.Fin
public import TauCeti.LinearAlgebra.Matrix.Determinant.AddValuation
public import TauCeti.LinearAlgebra.Basis.AddValuation
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Valuation bounds for determinants of semilinear iterates

Each pair of row slopes contributes at least its minimum to the determinant valuation
of the first iterates. Expanding along the initial column and using Cauchy–Binet
on the remaining columns only requires lower bounds on the matrix entries.
-/

public section

open Finset Module

variable {R K V : Type*} [CommRing R] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
  [AddCommGroup V] [Module R V] {n m : ℕ}

private theorem minor_bound (A : Matrix (Fin n) (Fin n) R) (v : AddValuation R (WithTop K))
    (b s : Fin n → K) (h : ∀ i j, ↑(b i - b j + s i) ≤ v (A i j))
    (row col : Fin m → Fin n) :
    ↑((∑ i, b (row i)) - (∑ i, b (col i)) + ∑ i, s (row i)) ≤
      v (A.submatrix row col).det := by
  apply Matrix.le_addValuation_det_of_forall_perm
  intro e
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ ↦ h (row (e j)) (col j)))
  rw [← WithTop.coe_sum, sum_add_distrib, sum_sub_distrib,
    Equiv.sum_comp e (fun j ↦ b (row j)), Equiv.sum_comp e (fun j ↦ s (row j))]

private theorem matrix_iterate (B : Basis (Fin n) R V) (σ : R →+* R) (D : V →ₛₗ[σ] V)
    (x : Fin m → V) :
    (Matrix.of fun i j ↦ B.repr (D^[j.val + 1] (x j)) i) =
      (B.toMatrix fun j ↦ D (B j)) *
        (B.toMatrix fun j ↦ D^[j.val] (x j)).map σ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Basis.toMatrix_apply, Matrix.map_apply,
    Function.iterate_succ_apply']
  conv_lhs => rw [← B.sum_repr (D^[j.val] (x j))]
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply, sum_apply,
    smul_apply, smul_eq_mul, mul_comm]

private theorem iter_bound (B : Basis (Fin n) R V) (v : AddValuation R (WithTop K))
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : Fin n → K) (hD : ∀ i j, ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i))
    (c : ℕ → K) (hc : ∀ k (f : Fin k → Fin n), Function.Injective f → c k ≤ ∑ j, s (f j))
    (x : Fin m → V) (d : Fin m → K) (hx : ∀ i j, ↑(b i + d j) ≤ v (B.repr (x j) i))
    (row : Fin m → Fin n) (hr : Function.Injective row) :
    ↑((∑ i, b (row i)) + (∑ k ∈ range m, c k) + ∑ j, d j) ≤
      v ((B.toMatrix fun j ↦ D^[j.val] (x j)).submatrix row id).det := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_column_zero]
    apply AddValuation.map_le_sum
    intro i _
    let r := row ∘ i.succAbove
    have hr' := hr.comp (Fin.succAbove_right_injective (p := i))
    -- After deleting column zero, the exponent in column j is the value of j.succ.
    have ht : ((B.toMatrix fun j ↦ D^[j.val] (x j)).submatrix row id).submatrix
        i.succAbove Fin.succ = (Matrix.of fun k (j : Fin m) ↦
          B.repr (D^[j.val + 1] (x j.succ)) k).submatrix r id := rfl
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_neg,
      AddValuation.map_one, smul_zero, zero_add, ht,
      matrix_iterate B σ D (fun j : Fin m ↦ x j.succ), Matrix.det_submatrix_mul_eq_sum]
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succ d, sum_range_succ]
    refine le_trans (b := ↑(b (row i) + d 0) +
      ↑((∑ j, b (r j)) + c m + (∑ k ∈ range m, c k) + ∑ j : Fin m, d j.succ)) ?_
      (add_le_add (hx _ _) ?_)
    · rw [← WithTop.coe_add, WithTop.coe_le_coe]
      exact le_of_eq (by simp only [r, Function.comp_apply]; abel)
    apply AddValuation.map_le_sum
    intro T _
    -- The intermediate row weights cancel. The surviving m slopes cost at least c m.
    let u := Set.powersetCard.ofFinEmbEquiv.symm T
    have hi := ih (fun j ↦ x j.succ) (fun j ↦ d j.succ) (fun k j ↦ hx k j.succ) u u.injective
    rw [AddValuation.map_mul]
    -- Mapping entries by σ commutes with selecting these rows.
    have he := σ.map_det ((B.toMatrix fun j : Fin m ↦ D^[j.val] (x j.succ)).submatrix u id)
    have hu := hi.trans (hv _)
    rw [he] at hu
    refine le_trans ?_ (add_le_add (minor_bound (B.toMatrix fun j ↦ D (B j)) v b s hD r u)
      hu)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    refine le_trans (add_le_add_left (add_le_add_left (add_le_add_right (hc m r hr') _) _) _) ?_
    exact le_of_eq (by abel)

/-- For column `j`, take `j` iterates of a vector with extra weight `d j`.
The starting vectors need not agree. -/
theorem Module.Basis.le_addValuation_det_iterate_family
    (B : Basis (Fin n) R V) (v : AddValuation R (WithTop K))
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : Fin n → K)
    (hD : ∀ i j, ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i))
    (x : Fin n → V) (d : Fin n → K) (hx : ∀ i j, ↑(b i + d j) ≤ v (B.repr (x j) i)) :
    ↑((∑ i, b i) + (∑ i, ∑ j ∈ Iio i, min (s i) (s j)) + ∑ j, d j) ≤
      v (B.det fun i ↦ D^[i.val] (x i)) := by
  rw [Fin.sum_sum_Iio_min_eq_sum_prefixSum_sort, Basis.det_apply]
  exact iter_bound B v σ hv D b s hD _ (Fin.prefixSum_sort_le_sum_of_injective s)
    x d hx id Function.injective_id

/-- Lower bound for the valuation of the determinant of the first `n` iterates of `x`,
starting at the zeroth iterate. No linear independence assumption is needed. -/
theorem Module.Basis.le_addValuation_det_iterate
    (B : Basis (Fin n) R V) (v : AddValuation R (WithTop K))
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : Fin n → K)
    (hD : ∀ i j, ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i))
    (x : V) (hx : ∀ i, ↑(b i) ≤ v (B.repr x i)) :
    ↑((∑ i, b i) + ∑ i, ∑ j ∈ Iio i, min (s i) (s j)) ≤
      v (B.det fun i ↦ D^[i.val] x) := by
  simpa using B.le_addValuation_det_iterate_family v σ hv D b s hD
    (fun _ ↦ x) (fun _ ↦ 0) (fun i _ ↦ by simpa using hx i)
