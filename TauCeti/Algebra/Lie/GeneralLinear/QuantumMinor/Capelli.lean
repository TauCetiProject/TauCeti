/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Basic

import Mathlib.Algebra.Ring.Subring.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# The Capelli identity for polarization operators

Let `K` be a commutative ring, `A` a `K`-algebra, and `X, D : Matrix ι κ A` two matrices whose
entries satisfy the canonical commutation relations: all entries of `X` commute, all entries of `D`
commute, and `D b t * X a s = X a s * D b t + δ_{a,b} δ_{s,t}`. The polarization matrix is
`X * Dᵀ` with entries `(X * Dᵀ) a b = ∑ s, X a s * D b s`.

This file proves the abstract Capelli identity for any `k`-by-`k` quantum minor of `X * Dᵀ` with
spectral parameter `k - 1`, and specializes it to square matrices (`X.columnDet * D.columnDet`),
to the vanishing case `Fintype.card κ < k`, and to polarization operators
`E a b = ∑ s, LinearMap.mulLeft K (X (a, s)) ∘ₗ pderiv (b, s)` on `MvPolynomial (Fin n × Fin n) K`.

## Main results

* `Matrix.quantumMinor_mul_transpose_eq_sum`: for any `k : ℕ` and `a, b : Fin k → ι`,
  `(X * Dᵀ).quantumMinor ((k : K) - 1) a b` equals the sum over `s : Fin k → κ` of
  `(of fun i j ↦ X (a i) (s j)).columnDet * (List.ofFn fun j ↦ D (b j) (s j)).prod`.
* `Matrix.quantumMinor_mul_transpose_eq_zero_of_card_lt`: when `Fintype.card κ < k`,
  `(X * Dᵀ).quantumMinor ((k : K) - 1) a b = 0`.
* `Matrix.quantumMinor_mul_transpose_eq_columnDet_mul`: for square `n × n` matrices `X, D`,
  `(X * Dᵀ).quantumMinor ((n : K) - 1) id id = X.columnDet * D.columnDet`.
* `Matrix.quantumMinor_mvPolynomialPolarization_eq_mulLeft_det_comp_pderivDet`: on
  `MvPolynomial (Fin n × Fin n) K`, the Capelli determinant of the polarization operators
  equals `LinearMap.mulLeft K (det X) ∘ₗ (of fun i j ↦ (pderiv (i, j)).toLinearMap).columnDet`.

## References

* A. Capelli, *Sur les opérations dans la théorie des formes algébriques*, Math. Ann. **37**
  (1890), 1–37.
* R. Howe and T. Umeda, *The Capelli identity, the double commutant theorem, and multiplicity-free
  actions*, Math. Ann. **290** (1991), 565–619.
* A. Molev, M. Nazarov, and G. Olshanski, *Yangians and classical Lie algebras*, §2.
-/

public section

open Equiv Equiv.Perm Finset

namespace Matrix

section AbstractCapelli

variable {ι κ K A : Type*} [CommRing K] [Ring A] [Algebra K A]

private lemma mul_list_prod_of_commutator {k : ℕ} (d : A) (x : Fin k → A) (P : Fin k → Prop)
    [DecidablePred P]
    (hdx : ∀ j, d * x j = x j * d + if P j then 1 else 0) :
    d * (List.ofFn x).prod =
      (List.ofFn x).prod * d +
        ∑ r : Fin k, if P r then
          (List.ofFn fun j : Fin k ↦ if j = r then 1 else x j).prod
        else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hdx 0, add_mul, mul_assoc,
      ih (fun i ↦ x i.succ) (fun j ↦ P j.succ) (fun j ↦ hdx j.succ),
      mul_add, ← mul_assoc, Fin.sum_univ_succ]
    have h0 : (if P 0 then (1 : A) else 0) * (List.ofFn fun i ↦ x i.succ).prod =
        if P 0 then (List.ofFn fun j : Fin (k + 1) ↦ if j = 0 then 1 else x j).prod else 0 := by
      by_cases hp : P 0
      · simp [hp, List.ofFn_succ, Fin.succ_ne_zero]
      · simp [hp]
    rw [Finset.mul_sum, ← add_assoc, add_right_comm _ _ ((if P 0 then (1 : A) else 0) * _), h0]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hp : P r.succ
    · simp [hp, List.ofFn_succ, (Fin.succ_ne_zero r).symm]
    · simp [hp]

private lemma list_prod_ite_eq_one_mul {k : ℕ} (x : Fin k → A) (r : Fin k)
    (hcomm : ∀ i j, Commute (x i) (x j)) :
    x r * (List.ofFn fun j : Fin k ↦ if j = r then 1 else x j).prod = (List.ofFn x).prod := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ r
    · rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      simp [Fin.succ_ne_zero]
    · intro r'
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      simp only [(Fin.succ_ne_zero r').symm, ↓reduceIte, Fin.succ_inj]
      rw [← mul_assoc, (hcomm r'.succ 0).eq, mul_assoc,
        ih (fun i ↦ x i.succ) r' (fun i j ↦ hcomm i.succ j.succ)]

private lemma sum_commutator_columnDet [DecidableEq ι] {k : ℕ} (X : Matrix ι κ A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (a : Fin (k + 1) → ι) (b₀ : ι) (s' : Fin k → κ) (r : Fin k) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        (∑ σ : Perm (Fin k), sign σ •
          (if a (i.succAbove (σ r)) = b₀ then
            X (a i) (s' r) * (List.ofFn fun j : Fin k ↦
              if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
          else 0)) =
      - ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
          (if a p = b₀ then (of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet else 0) := by
  have hlhs := TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
    (fun u : Fin (k + 1) → Fin (k + 1) ↦
      if a (u r.succ) = b₀ then
        X (a (u 0)) (s' r) * (List.ofFn fun j : Fin k ↦
          if j = r then 1 else X (a (u j.succ)) (s' j)).prod
      else 0) id
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.removeNth, id_eq] at hlhs
  rw [← hlhs]
  have hrhs := TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth
    (fun u : Fin (k + 1) → Fin (k + 1) ↦
      if a (u 0) = b₀ then (List.ofFn fun j : Fin k ↦ X (a (u j.succ)) (s' j)).prod else 0) id
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Fin.removeNth, id_eq] at hrhs
  have hcol : ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
      (if a p = b₀ then (of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet else 0) =
      ∑ τ : Perm (Fin (k + 1)), sign τ •
        (if a (τ 0) = b₀ then (List.ofFn fun j : Fin k ↦ X (a (τ j.succ)) (s' j)).prod else 0) := by
    rw [hrhs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : a p = b₀ <;> simp [hp, columnDet_apply]
  rw [hcol, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin (k + 1)) r.succ)) _ _
    fun τ ↦ ?_).symm
  simp only [Equiv.coe_mulRight, map_mul, Perm.sign_swap (Fin.succ_ne_zero r).symm, mul_neg_one,
    Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul]
  congr 1; congr 1
  by_cases h : a (τ 0) = b₀
  · simp only [h, ↓reduceIte]
    have hprod : (List.ofFn fun j : Fin k ↦
        if j = r then 1 else X (a (τ (Equiv.swap 0 r.succ j.succ))) (s' j)) =
        (List.ofFn fun j : Fin k ↦ if j = r then 1 else X (a (τ j.succ)) (s' j)) := by
      congr 1; ext j
      by_cases hj : j = r
      · simp [hj]
      · simp [hj, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (Fin.succ_inj.ne.mpr hj)]
    rw [hprod, list_prod_ite_eq_one_mul (fun j ↦ X (a (τ j.succ)) (s' j)) r
      (fun _ _ ↦ hXX _ _ _ _)]
  · simp [h]

private lemma mul_columnDet_commutator [DecidableEq ι] [DecidableEq κ] {k : ℕ} (X D : Matrix ι κ A)
    (hDX : ∀ b t a s, D b t * X a s = X a s * D b t + if a = b ∧ s = t then 1 else 0)
    (a : Fin (k + 1) → ι) (b₀ : ι) (i : Fin (k + 1)) (s₀ : κ) (s' : Fin k → κ) :
    X (a i) s₀ * D b₀ s₀ * (of fun x y ↦ X (a (i.succAbove x)) (s' y)).columnDet =
      (X (a i) s₀ * (of fun x y ↦ X (a (i.succAbove x)) (s' y)).columnDet) * D b₀ s₀ +
        ∑ r : Fin k, ∑ σ : Perm (Fin k), sign σ •
          (if a (i.succAbove (σ r)) = b₀ ∧ s' r = s₀ then
            X (a i) s₀ * (List.ofFn fun j : Fin k ↦
              if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
          else 0) := by
  rw [columnDet_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [of_apply]
  rw [mul_assoc, mul_smul_comm, mul_list_prod_of_commutator (D b₀ s₀)
    (fun j ↦ X (a (i.succAbove (σ j))) (s' j))
    (fun j ↦ a (i.succAbove (σ j)) = b₀ ∧ s' j = s₀) (fun j ↦ hDX _ _ _ _)]
  simp only [mul_add, smul_add, Finset.mul_sum, Finset.smul_sum, mul_assoc, mul_smul_comm,
    smul_mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

private lemma sum_commutator_cancel [DecidableEq ι] [Fintype κ] [DecidableEq κ] {k : ℕ}
    (X D : Matrix ι κ A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (a b : Fin (k + 1) → ι) (s' : Fin k → κ) :
    ∑ s₀ : κ, ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ((∑ r : Fin k, ∑ σ : Perm (Fin k), sign σ •
          (if a (i.succAbove (σ r)) = b 0 ∧ s' r = s₀ then
            X (a i) s₀ * (List.ofFn fun j : Fin k ↦
              if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
          else 0)) * (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod) =
      - ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
          ((if a p = b 0 then (k : A) else 0) *
            ((of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet *
              (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod)) := by
  have hfactor : ∑ s₀ : κ, ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
      ((∑ r : Fin k, ∑ σ : Perm (Fin k), sign σ •
        (if a (i.succAbove (σ r)) = b 0 ∧ s' r = s₀ then
          X (a i) s₀ * (List.ofFn fun j : Fin k ↦
            if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
        else 0)) * (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod) =
      (∑ r : Fin k, ∑ i : Fin (k + 1), ∑ s₀ : κ, (-1 : ℤ) ^ i.val •
        ∑ σ : Perm (Fin k), sign σ •
          (if a (i.succAbove (σ r)) = b 0 ∧ s' r = s₀ then
            X (a i) s₀ * (List.ofFn fun j : Fin k ↦
              if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
          else 0)) * (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod := by
    simp_rw [← smul_mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.smul_sum]; exact Finset.sum_comm).trans
      Finset.sum_comm
  rw [hfactor]
  have hr (r : Fin k) :
      ∑ i : Fin (k + 1), ∑ s₀ : κ, (-1 : ℤ) ^ i.val •
        ∑ σ : Perm (Fin k), sign σ •
          (if a (i.succAbove (σ r)) = b 0 ∧ s' r = s₀ then
            X (a i) s₀ * (List.ofFn fun j : Fin k ↦
              if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
          else 0) =
      - ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
          (if a p = b 0 then
            (of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet else 0) := by
    rw [← sum_commutator_columnDet X hXX a (b 0) s' r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.smul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.smul_sum]; congr 1
    rw [Finset.sum_eq_single (s' r) (fun s₀ _ hs₀ ↦ by simp [Ne.symm hs₀]) (by simp)]
    simp
  simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg,
    neg_mul, Finset.smul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_comm, ← smul_mul_assoc, ← mul_assoc]
  congr 1
  by_cases hp : a p = b 0 <;> simp [hp, nsmul_eq_mul, mul_assoc]

private lemma sum_columnDet_succ_mul_list_prod [Fintype κ] {k : ℕ} (X D : Matrix ι κ A)
    (a b : Fin (k + 1) → ι) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ∑ s₀ : κ, ∑ s' : Fin k → κ,
          (X (a i) s₀ * (of fun x y ↦ X (a (i.succAbove x)) (s' y)).columnDet) * D (b 0) s₀ *
            (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod =
      ∑ s : Fin (k + 1) → κ,
        (of fun i j ↦ X (a i) (s j)).columnDet * (List.ofFn fun j ↦ D (b j) (s j)).prod := by
  have hcons := (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) ↦ κ)
    (fun s : Fin (k + 1) → κ ↦
      (of fun i j ↦ X (a i) (s j)).columnDet * (List.ofFn fun j ↦ D (b j) (s j)).prod)).symm
  rw [hcons, Fintype.sum_prod_type]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp_rw [mul_assoc _ (D (b 0) s₀), ← smul_mul_assoc, ← Finset.sum_mul]
  congr 1
  · rw [columnDet_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.consEquiv, mul_assoc]
    rfl
  · rw [List.ofFn_succ, List.prod_cons]
    simp [Fin.consEquiv]

/-- **The abstract Capelli identity (rectangular / minor form).** If `X, D : Matrix ι κ A` satisfy
the canonical commutation relations (`hXX`, `hDX`), then any `k × k` quantum minor of the
polarization matrix `X * Dᵀ` at spectral parameter `k - 1` equals the sum over `s : Fin k → κ` of
the `X`-minor on columns `s` multiplied on the right by the ordered product of the `D`-entries. -/
theorem quantumMinor_mul_transpose_eq_sum [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X D : Matrix ι κ A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (hDX : ∀ b t a s, D b t * X a s = X a s * D b t + if a = b ∧ s = t then 1 else 0)
    {k : ℕ} (a b : Fin k → ι) :
    (X * Dᵀ).quantumMinor ((k : K) - 1) a b =
      ∑ s : Fin k → κ,
        (of fun i j ↦ X (a i) (s j)).columnDet * (List.ofFn fun j ↦ D (b j) (s j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [quantumMinor_succ_column_zero]
    have hparam : ((k + 1 : ℕ) : K) - 1 - 1 = (k : K) - 1 := by push_cast; ring
    have hparam0 : ((k + 1 : ℕ) : K) - 1 = (k : K) := by push_cast; ring
    simp_rw [hparam, ih, hparam0, map_natCast, Fin.removeNth, Fin.tail, add_mul, smul_add,
      Finset.sum_add_distrib]
    have hE (i : Fin (k + 1)) : (X * Dᵀ) (a i) (b 0) = ∑ s₀ : κ, X (a i) s₀ * D (b 0) s₀ := by
      simp [Matrix.mul_apply]
    simp_rw [hE, Finset.sum_mul, Finset.mul_sum, ← mul_assoc (X (a _) _ * D (b 0) _),
      mul_columnDet_commutator X D hDX, add_mul, Finset.sum_add_distrib, smul_add,
      Finset.sum_add_distrib]
    have hcancel : ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
        ∑ s₀ : κ, ∑ s' : Fin k → κ,
          (∑ r : Fin k, ∑ σ : Perm (Fin k), sign σ •
            (if a (i.succAbove (σ r)) = b 0 ∧ s' r = s₀ then
              X (a i) s₀ * (List.ofFn fun j : Fin k ↦
                if j = r then 1 else X (a (i.succAbove (σ j))) (s' j)).prod
            else 0)) * (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod =
        - ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
          ∑ s' : Fin k → κ,
            (if a p = b 0 then (k : A) else 0) *
              ((of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet *
                (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod) := by
      simp_rw [Finset.smul_sum]
      calc ∑ i : Fin (k + 1), ∑ s₀ : κ, ∑ s' : Fin k → κ, _
          = ∑ s' : Fin k → κ, ∑ s₀ : κ, ∑ i : Fin (k + 1), _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm) |>.trans Finset.sum_comm
        _ = ∑ s' : Fin k → κ, - ∑ p : Fin (k + 1), (-1 : ℤ) ^ p.val •
              ((if a p = b 0 then (k : A) else 0) *
                ((of fun x y ↦ X (a (p.succAbove x)) (s' y)).columnDet *
                  (List.ofFn fun j ↦ D (b j.succ) (s' j)).prod)) :=
              Finset.sum_congr rfl fun s' _ ↦ sum_commutator_cancel X D hXX a b s'
        _ = _ := by
              rw [Finset.sum_neg_distrib, Finset.sum_comm]
    rw [sum_columnDet_succ_mul_list_prod, hcancel, add_left_comm, add_neg_cancel, add_zero]

private lemma commute_of_mem_subringClosure {R : Type*} [Ring R] {s : Set R}
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, Commute x y) {x y : R}
    (hx : x ∈ Subring.closure s) (hy : y ∈ Subring.closure s) : Commute x y := by
  induction hx using Subring.closure_induction with
  | mem a ha =>
    induction hy using Subring.closure_induction with
    | mem b hb => exact hcomm a ha b hb
    | zero => exact Commute.zero_right a
    | one => exact Commute.one_right a
    | add _ _ _ _ h1 h2 => exact h1.add_right h2
    | neg _ _ h => exact h.neg_right
    | mul _ _ _ _ h1 h2 => exact h1.mul_right h2
  | zero => exact Commute.zero_left y
  | one => exact Commute.one_left y
  | add _ _ _ _ h1 h2 => exact h1.add_left h2
  | neg _ _ h => exact h.neg_left
  | mul _ _ _ _ h1 h2 => exact h1.mul_left h2

@[instance_reducible]
private def subringClosureCommRing {R : Type*} [Ring R] {s : Set R}
    (hcomm : ∀ x ∈ s, ∀ y ∈ s, Commute x y) : CommRing (Subring.closure s) :=
  { (inferInstance : Ring (Subring.closure s)) with
    mul_comm := fun x y ↦ Subtype.ext (commute_of_mem_subringClosure hcomm x.property y.property) }

private lemma columnDet_eq_zero_of_not_injective_cols {k : ℕ} (X : Matrix ι κ A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (a : Fin k → ι) {s : Fin k → κ} (hs : ¬ Function.Injective s) :
    (of fun i j ↦ X (a i) (s j)).columnDet = 0 := by
  let S : Subring A := Subring.closure (Set.range fun p : ι × κ ↦ X p.fst p.snd)
  let _ : CommRing S := subringClosureCommRing fun _ ⟨⟨i, u⟩, hi⟩ _ ⟨⟨j, v⟩, hj⟩ ↦
    hi ▸ hj ▸ hXX i u j v
  let X_S : Matrix ι κ S := of fun i u ↦ ⟨X i u, Subring.subset_closure ⟨(i, u), rfl⟩⟩
  obtain ⟨j₁, j₂, hjeq, hne⟩ := Function.not_injective_iff.mp hs
  have hmap : (of fun i j ↦ X (a i) (s j)) = (of fun i j ↦ X_S (a i) (s j)).map S.subtype := rfl
  rw [hmap, ← RingHom.map_columnDet, columnDet_eq_det,
    det_zero_of_column_eq hne (fun i ↦ by simp [hjeq]), map_zero]

/-- When `Fintype.card κ < k`, the `k × k` Capelli determinant of `X * Dᵀ` vanishes. -/
theorem quantumMinor_mul_transpose_eq_zero_of_card_lt [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X D : Matrix ι κ A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (hDX : ∀ b t a s, D b t * X a s = X a s * D b t + if a = b ∧ s = t then 1 else 0)
    {k : ℕ} (hk : Fintype.card κ < k) (a b : Fin k → ι) :
    (X * Dᵀ).quantumMinor ((k : K) - 1) a b = 0 := by
  rw [quantumMinor_mul_transpose_eq_sum X D hXX hDX]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hnotinj : ¬ Function.Injective s := fun hinj ↦
    hk.not_ge (by simpa using Fintype.card_le_of_injective s hinj)
  rw [columnDet_eq_zero_of_not_injective_cols X hXX a hnotinj, zero_mul]

/-- **The abstract Capelli identity (square form).** For square `n × n` matrices `X, D` satisfying
the canonical commutation relations (`hXX`, `hDD`, `hDX`), the Capelli determinant of `X * Dᵀ`
equals `X.columnDet * D.columnDet`. -/
theorem quantumMinor_mul_transpose_eq_columnDet_mul {n : ℕ} (X D : Matrix (Fin n) (Fin n) A)
    (hXX : ∀ i s j t, Commute (X i s) (X j t))
    (hDD : ∀ i s j t, Commute (D i s) (D j t))
    (hDX : ∀ b t a s, D b t * X a s = X a s * D b t + if a = b ∧ s = t then 1 else 0) :
    (X * Dᵀ).quantumMinor ((n : K) - 1) id id = X.columnDet * D.columnDet := by
  rw [quantumMinor_mul_transpose_eq_sum X D hXX hDX]
  simp only [id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Injective))
    (fun s _ hs ↦ by
      have hz := columnDet_eq_zero_of_not_injective_cols X hXX id (by simpa using hs)
      simp only [id_eq] at hz
      rw [hz, zero_mul])]
  have hbij : ∑ s ∈ Finset.univ.filter Function.Injective,
      (of fun i j ↦ X i (s j)).columnDet * (List.ofFn fun j ↦ D j (s j)).prod =
      ∑ τ : Perm (Fin n),
        (of fun i j ↦ X i (τ j)).columnDet * (List.ofFn fun j ↦ D j (τ j)).prod :=
    Finset.sum_bij (fun s hs ↦ Equiv.ofBijective s
      (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hs).right))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ funext fun i ↦ Equiv.congr_fun h i)
      (fun τ _ ↦ ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩, by ext i; rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  let S_X : Subring A := Subring.closure (Set.range fun p : Fin n × Fin n ↦ X p.fst p.snd)
  let _ : CommRing S_X := subringClosureCommRing fun _ ⟨⟨i, u⟩, hi⟩ _ ⟨⟨j, v⟩, hj⟩ ↦
    hi ▸ hj ▸ hXX i u j v
  let X_S : Matrix (Fin n) (Fin n) S_X :=
    of fun i s ↦ ⟨X i s, Subring.subset_closure ⟨(i, s), rfl⟩⟩
  have hperm (τ : Perm (Fin n)) :
      (of fun i j ↦ X i (τ j)).columnDet = sign τ • X.columnDet := by
    have h1 : (of fun i j ↦ X i (τ j)) = (X_S.submatrix id τ).map S_X.subtype := rfl
    have h2 : X = X_S.map S_X.subtype := rfl
    rw [h1, h2, ← RingHom.map_columnDet, ← RingHom.map_columnDet, columnDet_eq_det,
      columnDet_eq_det, det_permute', map_mul, map_intCast, Units.smul_def, zsmul_eq_mul]
  simp_rw [hperm, smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
  congr 1
  let S_D : Subring A := Subring.closure (Set.range fun p : Fin n × Fin n ↦ D p.fst p.snd)
  let _ : CommRing S_D := subringClosureCommRing fun _ ⟨⟨i, u⟩, hi⟩ _ ⟨⟨j, v⟩, hj⟩ ↦
    hi ▸ hj ▸ hDD i u j v
  let D_S : Matrix (Fin n) (Fin n) S_D :=
    of fun i s ↦ ⟨D i s, Subring.subset_closure ⟨(i, s), rfl⟩⟩
  have hD_map : D = D_S.map S_D.subtype := rfl
  rw [hD_map, ← RingHom.map_columnDet, columnDet_eq_det, ← det_transpose, det_apply, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  rw [← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl

end AbstractCapelli

section MvPolynomialCapelli

/-- **The classical Capelli identity on `MvPolynomial (Fin n × Fin n) K`.** Let
`E a b = ∑ s, LinearMap.mulLeft K (X (a, s)) ∘ₗ (pderiv (b, s)).toLinearMap` be the matrix of
polarization operators. Then the Capelli determinant `E.quantumMinor (n - 1) id id` equals
multiplication by `det (X_{i,j})` composed with the column determinant of `(∂ / ∂ X_{i,j})`. -/
theorem quantumMinor_mvPolynomialPolarization_eq_mulLeft_det_comp_pderivDet
    {K : Type*} [CommRing K] {n : ℕ} :
    let Xop : Matrix (Fin n) (Fin n) (Module.End K (MvPolynomial (Fin n × Fin n) K)) :=
      of fun i s ↦ LinearMap.mulLeft K (MvPolynomial.X (i, s))
    let Dop : Matrix (Fin n) (Fin n) (Module.End K (MvPolynomial (Fin n × Fin n) K)) :=
      of fun j s ↦ (MvPolynomial.pderiv (R := K) (j, s)).toLinearMap
    (Xop * Dopᵀ).quantumMinor ((n : K) - 1) id id =
      LinearMap.mulLeft K (of fun i j : Fin n ↦ MvPolynomial.X (R := K) (i, j)).det ∘ₗ
        Dop.columnDet := by
  intro Xop Dop
  have hXX : ∀ i s j t : Fin n, Commute (Xop i s) (Xop j t) := by
    intro i s j t
    refine LinearMap.ext fun p ↦ ?_
    simp only [Xop, of_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply]
    exact mul_left_comm _ _ _
  have hDD : ∀ i s j t : Fin n, Commute (Dop i s) (Dop j t) := by
    intro i s j t
    refine LinearMap.ext fun p ↦ ?_
    simp only [Dop, of_apply, mul_apply_eq_comp, Derivation.coeFn_coe]
    exact MvPolynomial.pderiv_comm (i, s) (j, t) p
  have hDX : ∀ b t a s : Fin n,
      Dop b t * Xop a s = Xop a s * Dop b t + if a = b ∧ s = t then 1 else 0 := by
    intro b t a s
    refine LinearMap.ext fun p ↦ ?_
    simp only [Dop, Xop, of_apply, mul_apply_eq_comp, LinearMap.add_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X]
    rw [mul_comm (MvPolynomial.X (a, s))]
    by_cases h : a = b ∧ s = t <;> simp [h, add_comm]
  rw [quantumMinor_mul_transpose_eq_columnDet_mul Xop Dop hXX hDD hDX]
  have hXdet : Xop.columnDet =
      LinearMap.mulLeft K (of fun i j : Fin n ↦ MvPolynomial.X (R := K) (i, j)).det := by
    have hmap : Xop = (of fun i j : Fin n ↦ MvPolynomial.X (R := K) (i, j)).map
        (Algebra.lmul K (MvPolynomial (Fin n × Fin n) K)).toRingHom := rfl
    rw [hmap, ← RingHom.map_columnDet, columnDet_eq_det]
    rfl
  rw [hXdet]
  rfl

end MvPolynomialCapelli

end Matrix
