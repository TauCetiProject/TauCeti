/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Chebotarev's theorem on roots of unity and Tao's uncertainty principle

This file proves Chebotarev's theorem on roots of unity — every square minor of the discrete
Fourier transform matrix `(e(j k / p))` modulo a prime `p` is nonzero — and deduces Tao's
uncertainty principle for a prime modulus: every nonzero function `f : ZMod p → ℂ` satisfies
`p + 1 ≤ |supp f| + |supp 𝓕f|`.

## Main results

* `IsPrimitiveRoot.det_pow_mul_ne_zero`: Chebotarev's theorem over any characteristic-zero
  integral domain `K`: for a prime `p`, a primitive `p`-th root of unity `ζ ∈ K`, and injections
  `a, b : Fin n → ZMod p`, the minor `(ζ ^ (a i * b j).val)` has nonzero determinant.
* `ZMod.det_stdAddChar_mul_ne_zero` and `ZMod.det_stdAddChar_neg_mul_ne_zero`: every square minor
  of `(e(j k / p))` and of the DFT matrix `(e(-j k / p))` is invertible.
* `ZMod.add_one_le_ncard_support_add`: Tao's uncertainty principle for a prime modulus,
  `p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard`.

## References

* Terence Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett. 12
  (2005), 121–127.
-/

public section

open Finset Function Polynomial
open scoped Matrix

section Chebotarev

private lemma min_eq_sum_range (m n : ℕ) :
    min m n = ∑ k ∈ Finset.range n, if k < m then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    split_ifs <;> omega

private lemma sum_range_sub_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (n - (k + 1)) = n * (n - 1) / 2 := by
  calc
    ∑ k ∈ Finset.range n, (n - (k + 1))
        = ∑ k ∈ Finset.range n, (n - 1 - k) :=
      Finset.sum_congr rfl fun k _ => by omega
    _ = ∑ k ∈ Finset.range n, k := by
      rw [Finset.sum_range_reflect (fun k => k) n]
    _ = n * (n - 1) / 2 := Finset.sum_range_id n

private lemma card_filter_lt_add_card_filter_gt {n : ℕ} (r : Fin n → ℕ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k < r i).card +
      (Finset.univ.filter fun i : Fin n => r i < k + 1).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => k < r i)
      (Finset.univ.filter fun i : Fin n => r i < k + 1) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
  have hun : (Finset.univ.filter fun i : Fin n => k < r i) ∪
      (Finset.univ.filter fun i : Fin n => r i < k + 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]

private lemma sum_filter_gt_le_sum {n : ℕ} (r : Fin n → ℕ) :
    ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card ≤
      ∑ i : Fin n, r i := by
  calc
    ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card
        = ∑ k ∈ Finset.range n, ∑ i : Fin n, (if k < r i then 1 else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [Finset.card_filter]
    _ = ∑ i : Fin n, min (r i) n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (min_eq_sum_range (r i) n).symm
    _ ≤ ∑ i : Fin n, r i := Finset.sum_le_sum fun i _ => min_le_left _ _

private lemma injective_of_card_filter_lt_eq {n : ℕ} (r : Fin n → ℕ)
    (hle : ∀ k : ℕ, (Finset.univ.filter fun i : Fin n => r i < k).card ≤ k)
    (hfilt : ∀ k ∈ Finset.range n,
      (Finset.univ.filter fun i : Fin n => r i < k + 1).card = k + 1) :
    (∀ i, r i < n) ∧ Function.Injective r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · have hlt : ∀ i, r i < n := fun i => by
      have htop : (Finset.univ.filter fun i : Fin n => r i < n).card = n := by
        have h' := hfilt (n - 1) (Finset.mem_range.2 (Nat.sub_lt hn zero_lt_one))
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        simpa [hsub] using h'
      have heq := Finset.eq_univ_of_card (Finset.univ.filter fun i : Fin n => r i < n)
        (by simpa using htop)
      have hi : i ∈ Finset.univ.filter fun i : Fin n => r i < n := heq.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 hi).2
    have hsurj : Finset.range n ⊆ Finset.univ.image r := fun k hk => by
      have hcard_succ := hfilt k hk
      have hcard_lt := hle k
      have hsub : (Finset.univ.filter fun i : Fin n => r i < k) ⊂
          Finset.univ.filter fun i : Fin n => r i < k + 1 :=
        Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_trans (Finset.mem_filter.1 hx).2 (Nat.lt_succ_self k)⟩,
          fun heq => by have := congrArg Finset.card heq; omega⟩
      obtain ⟨i, hi1, hi2⟩ := Finset.exists_of_ssubset hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi1 hi2
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, by omega⟩
    have hcard_img : (Finset.univ.image r).card = (Finset.univ : Finset (Fin n)).card :=
      le_antisymm Finset.card_image_le (by simpa using Finset.card_le_card hsurj)
    exact ⟨hlt, fun _ _ h => Finset.card_image_iff.1 hcard_img
      (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) h⟩

private lemma exists_card_filter_lt_of_sum_le {n : ℕ} (r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ((∀ i, r i < n) ∧ Function.Injective r)) :
    ∃ k : ℕ, k < (Finset.univ.filter fun i => r i < k).card := by
  by_contra! hle
  have hge : ∀ k ∈ Finset.range n,
      n - (k + 1) ≤ (Finset.univ.filter fun i : Fin n => k < r i).card := fun k _ => by
    have hc := card_filter_lt_add_card_filter_gt r k
    have hk' := hle (k + 1)
    omega
  have heq_sum : ∑ k ∈ Finset.range n, (n - (k + 1)) =
      ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card := by
    refine le_antisymm (Finset.sum_le_sum hge) ?_
    calc
      ∑ k ∈ Finset.range n, (Finset.univ.filter fun i : Fin n => k < r i).card
          ≤ ∑ i : Fin n, r i := sum_filter_gt_le_sum r
      _ ≤ n * (n - 1) / 2 := hsum
      _ = ∑ k ∈ Finset.range n, (n - (k + 1)) := (sum_range_sub_add_one n).symm
  have hfilt : ∀ k ∈ Finset.range n,
      (Finset.univ.filter fun i : Fin n => r i < k + 1).card = k + 1 := fun k hk => by
    have h1 := ((Finset.sum_eq_sum_iff_of_le hge).mp heq_sum k hk).symm
    have hc := card_filter_lt_add_card_filter_gt r k
    rw [Finset.mem_range] at hk
    omega
  exact hnot (injective_of_card_filter_lt_eq r hle hfilt)

private lemma det_eq_zero_of_natDegree_lt {n : ℕ} (α : Fin n → ℚ) (Q : Fin n → ℚ[X])
    {k : ℕ} (hk : k < (Finset.univ.filter fun i => (Q i).natDegree < k).card) :
    (Matrix.of fun i j => (Q i).eval (α j)).det = 0 := by
  by_contra hdet
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  set S : Finset (Fin n) := Finset.univ.filter fun i => (Q i).natDegree < k
  let V : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ (Set.range fun d : Fin k => fun j => α j ^ (d : ℕ))
  have hmem : ∀ i : S, (Matrix.of fun i j => (Q i).eval (α j)).row i ∈ V := by
    intro ⟨i, hi⟩
    have hdeg : (Q i).natDegree < k := (Finset.mem_filter.1 hi).2
    have hrow : (Matrix.of fun i j => (Q i).eval (α j)).row i =
        ∑ d : Fin k, (Q i).coeff d • (fun j => α j ^ (d : ℕ)) := by
      ext j
      simp only [Matrix.row_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    rw [hrow]
    exact Submodule.sum_mem V fun d _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨d, rfl⟩)
  have hliS : LinearIndependent ℚ (fun i : S => (⟨_, hmem i⟩ : V)) :=
    (LinearMap.linearIndependent_iff V.subtype V.ker_subtype).1
      (hli.comp (Subtype.val : S → Fin n) Subtype.val_injective)
  have hrank : Module.finrank ℚ V ≤ k := by
    refine (finrank_span_le_card _).trans ?_
    simpa [Set.toFinset_range] using
      (Finset.card_image_le (f := fun d : Fin k => fun j => α j ^ (d : ℕ))
        (s := Finset.univ)).trans (by simp)
  have hcard : S.card ≤ Module.finrank ℚ V := by
    simpa [Fintype.card_coe] using hliS.fintype_card_le_finrank
  omega

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : R[X]) (c : R) (d : ℕ) :
    (P.comp (C c * X)).coeff d = P.coeff d * c ^ d := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial n a =>
    simp only [Polynomial.monomial_comp, Polynomial.coeff_monomial, mul_pow, ← C_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h <;> simp [h, mul_comm]

private lemma natDegree_comp_C_mul_X_le {R : Type*} [CommRing R]
    (P : R[X]) (c : R) : (P.comp (C c * X)).natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have hdeg : (C c * X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le)
  exact (Nat.mul_le_mul_left P.natDegree hdeg).trans_eq (mul_one _)

private lemma eval_choose_poly {n : ℕ} (α β : Fin n → ℕ) (r : Fin n → ℕ) (i j : Fin n) :
    let Q : ℚ[X] :=
      (((r i).factorial : ℚ)⁻¹) • (descPochhammer ℚ (r i)).comp (C (β i : ℚ) * X)
    Q.eval (α j : ℚ) = ((α j * β i).choose (r i) : ℚ) := by
  intro Q
  simp only [Q, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
  rw [← Nat.cast_mul, mul_comm (β i) (α j), descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

private lemma det_choose_eq_zero_of_sum_le {n : ℕ} (α β r : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ n * (n - 1) / 2)
    (hnot : ¬ ((∀ i, r i < n) ∧ Function.Injective r)) :
    (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det = 0 := by
  obtain ⟨k, hk⟩ := exists_card_filter_lt_of_sum_le r hsum hnot
  let Q : Fin n → ℚ[X] := fun i =>
    (((r i).factorial : ℚ)⁻¹) • (descPochhammer ℚ (r i)).comp (C (β i : ℚ) * X)
  have hQdeg : ∀ i, (Q i).natDegree ≤ r i := fun i =>
    (Polynomial.natDegree_smul_le _ _).trans
      ((natDegree_comp_C_mul_X_le _ _).trans (by rw [descPochhammer_natDegree]))
  have hkQ : k < (Finset.univ.filter fun i => (Q i).natDegree < k).card :=
    lt_of_lt_of_le hk (Finset.card_le_card fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt (hQdeg i) (Finset.mem_filter.1 hi).2⟩)
  have hmat : (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)) =
      Matrix.of fun i j => (Q i).eval (α j : ℚ) := by
    ext i j; exact (eval_choose_poly α β r i j).symm
  rw [hmat]
  exact det_eq_zero_of_natDegree_lt (fun j => (α j : ℚ)) Q hkQ

private lemma det_choose_perm_coeff_mat {n : ℕ} (β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    let Q : Fin n → ℚ[X] := fun i =>
      (((σ i : ℕ).factorial : ℚ)⁻¹) • (descPochhammer ℚ (σ i)).comp (C (β i : ℚ) * X)
    (Matrix.of fun i d : Fin n => (Q i).coeff d).det = (Equiv.Perm.sign σ : ℚ) *
      ((∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ)) := by
  intro Q
  let Cmat : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i d => (Q i).coeff d
  have hCtri : (Cmat.submatrix σ.symm id).IsLowerTriangular := fun d' d hlt => by
    have hlt' : (d' : ℕ) < (d : ℕ) := OrderDual.toDual_lt_toDual.mp hlt
    have hdeg : (Q (σ.symm d')).natDegree ≤ (d' : ℕ) :=
      (Polynomial.natDegree_smul_le _ _).trans
        ((natDegree_comp_C_mul_X_le _ _).trans (by simp [descPochhammer_natDegree]))
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt')
  have hCdet' : (Cmat.submatrix σ.symm id).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    rw [Matrix.det_of_isLowerTriangular _ hCtri]
    have hdiag : ∀ d : Fin n, (Cmat.submatrix σ.symm id) d d =
        ((d : ℕ).factorial : ℚ)⁻¹ * (β (σ.symm d) : ℚ) ^ (d : ℕ) := fun d => by
      simp only [Matrix.submatrix_apply, id_eq, Cmat, Matrix.of_apply, Q,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_comp_C_mul_X,
        Equiv.apply_symm_apply]
      have hlc : (descPochhammer ℚ d).coeff d = 1 := by
        simpa [descPochhammer_natDegree] using (monic_descPochhammer (R := ℚ) d).coeff_natDegree
      rw [hlc, one_mul]
    rw [Finset.prod_congr rfl fun d _ => hdiag d, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp σ.symm fun i => (β i : ℚ) ^ (σ i : ℕ)]
    simp
  have hCperm : (Cmat.submatrix σ.symm id).det = (Equiv.Perm.sign σ.symm : ℤ) • Cmat.det :=
    Matrix.det_permute σ.symm Cmat
  have hsign2 : ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have h1 : ((Equiv.Perm.sign σ : ℤ) : ℚ) * Cmat.det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    simpa [zsmul_eq_mul, Equiv.Perm.sign_inv] using hCperm.symm.trans hCdet'
  calc
    Cmat.det = ((Equiv.Perm.sign σ : ℤ) : ℚ) * (((Equiv.Perm.sign σ : ℤ) : ℚ) * Cmat.det) := by
      rw [← mul_assoc, hsign2, one_mul]
    _ = _ := by rw [h1]

private lemma det_choose_perm {n : ℕ} (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det =
      (Equiv.Perm.sign σ : ℚ) * (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ)) *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  let Q : Fin n → ℚ[X] := fun i =>
    (((σ i : ℕ).factorial : ℚ)⁻¹) • (descPochhammer ℚ (σ i)).comp (C (β i : ℚ) * X)
  let Cmat : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i d => (Q i).coeff d
  let Vmat : Matrix (Fin n) (Fin n) ℚ := (Matrix.vandermonde fun j => (α j : ℚ))ᵀ
  have hfactor : (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)) = Cmat * Vmat := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Cmat, Vmat, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    have hdeg : (Q i).natDegree < n := by
      refine lt_of_le_of_lt ((Polynomial.natDegree_smul_le _ _).trans
        (natDegree_comp_C_mul_X_le _ _)) ?_
      rw [descPochhammer_natDegree]
      exact (σ i).isLt
    rw [← eval_choose_poly α β (fun i => (σ i : ℕ)) i j,
      Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  rw [hfactor, Matrix.det_mul, det_choose_perm_coeff_mat β σ, Matrix.det_transpose]
  ring

private lemma det_X_add_one_pow_coeff_eq {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hM : ∀ i j, α j * β i ≤ M) (m : ℕ) :
    (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det.coeff m =
      ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
        (fun r => ∑ i, r i = m),
        (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det := by
  have hrow : ∀ i j, (X + 1 : ℚ[X]) ^ (α j * β i) =
      ∑ r ∈ Finset.range (M + 1), C (((α j * β i).choose r : ℕ) : ℚ) * X ^ r := by
    intro i j
    rw [add_pow]
    simp only [one_pow, mul_one, C_eq_natCast]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hM i j)))]
    · refine Finset.sum_congr rfl fun r _ => by ring
    · intro r _ hr
      rw [Finset.mem_range, not_lt] at hr
      simp [Nat.choose_eq_zero_of_lt hr]
  let g : Fin n → ℕ → (Fin n → ℚ[X]) := fun i r =>
    (X ^ r : ℚ[X]) • (fun j => C (((α j * β i).choose r : ℕ) : ℚ))
  have hmat : (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)) =
      fun i => ∑ r ∈ Finset.range (M + 1), g i r := by
    ext i j
    simp [g, hrow i j, mul_comm]
  have hf_expand : (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1)),
        C ((Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det) * X ^ (∑ i, r i) := by
    change (Matrix.detRowAlternating : (Fin n → ℚ[X]) [⋀^Fin n]→ₗ[ℚ[X]] ℚ[X])
      (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)) = _
    rw [hmat]
    change Matrix.detRowAlternating.toMultilinearMap
      (fun i => ∑ r ∈ Finset.range (M + 1), g i r) = _
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [g, MultilinearMap.map_smul_univ, smul_eq_mul]
    change (∏ i, X ^ r i) *
      ((C : ℚ →+* ℚ[X]).mapMatrix (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ))).det = _
    rw [Finset.prod_pow_eq_pow_sum, mul_comm, RingHom.map_det]
  rw [hf_expand, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by simp [eq_comm]

private lemma sum_det_choose_eq_perm_sum {n : ℕ} (α β : Fin n → ℕ) (M : ℕ)
    (hn_le : n ≤ M + 1) :
    ∑ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = n * (n - 1) / 2),
      (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det =
    ∑ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det := by
  set K := n * (n - 1) / 2
  have hterm : ∀ r ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (M + 1))).filter
      (fun r => ∑ i, r i = K),
      (¬ ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r) →
        (Matrix.of fun i j => ((α j * β i).choose (r i) : ℚ)).det = 0 := by
    intro r hr hnot
    refine det_choose_eq_zero_of_sum_le α β r (Finset.mem_filter.1 hr).2.le ?_
    rintro ⟨hlt, hinj⟩
    apply hnot
    have hbij : Function.Bijective (fun i : Fin n => (⟨r i, hlt i⟩ : Fin n)) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun i j h => hinj (congrArg Fin.val h), rfl⟩
    exact ⟨Equiv.ofBijective _ hbij, rfl⟩
  rw [← Finset.sum_filter_of_ne (p := fun r =>
      ∃ σ : Equiv.Perm (Fin n), (fun i => (σ i : ℕ)) = r)
    (fun r hr hne => by_contra fun hnot => hne (hterm r hr hnot))]
  refine (Finset.sum_bij (fun σ _ => fun i => (σ i : ℕ)) ?_
    (fun σ₁ _ σ₂ _ h => Equiv.ext fun i => Fin.ext (congrFun h i))
    (fun r hr => ⟨(Finset.mem_filter.1 hr).2.choose, Finset.mem_univ _,
      (Finset.mem_filter.1 hr).2.choose_spec⟩)
    (fun _ _ => rfl)).symm
  · intro σ _
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩,
      ⟨σ, rfl⟩⟩
    · exact Finset.mem_range.2 ((σ i).isLt.trans_le hn_le)
    · dsimp only [K]
      rw [Equiv.sum_comp σ (fun k : Fin n => (k : ℕ)), ← Finset.sum_range_id n,
        ← Fin.sum_univ_eq_sum_range]

private lemma sum_det_choose_perm_eq_vandermonde {n : ℕ} (α β : Fin n → ℕ) :
    ∑ σ : Equiv.Perm (Fin n),
        (Matrix.of fun i j => ((α j * β i).choose (σ i : ℕ) : ℚ)).det =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  simp_rw [det_choose_perm]
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc]
  have hvanβ : (Matrix.vandermonde fun i => (β i : ℚ)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
        ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hsum_comm : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℚ) *
      ((∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * ∏ i : Fin n, (β i : ℚ) ^ (σ i : ℕ))) =
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det := by
    rw [hvanβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hsum_comm]
  ring

private lemma det_X_add_one_pow_coeff {n : ℕ} (α β : Fin n → ℕ) :
    let f : ℚ[X] := (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det
    (∀ m < n * (n - 1) / 2, f.coeff m = 0) ∧
      f.coeff (n * (n - 1) / 2) = (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) *
        (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det := by
  intro f
  set K := n * (n - 1) / 2
  set M := max K (Finset.univ.sup fun p : Fin n × Fin n => α p.2 * β p.1)
  have hM : ∀ i j, α j * β i ≤ M := fun i j =>
    (Finset.le_sup (f := fun p : Fin n × Fin n => α p.2 * β p.1)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [det_X_add_one_pow_coeff_eq α β M hM m]
    refine Finset.sum_eq_zero fun r hr => ?_
    refine det_choose_eq_zero_of_sum_le α β r ((Finset.mem_filter.1 hr).2.le.trans hm.le) ?_
    rintro ⟨hlt, hinj⟩
    have hbij : Function.Bijective (fun i : Fin n => (⟨r i, hlt i⟩ : Fin n)) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun i j h => hinj (congrArg Fin.val h), rfl⟩
    let σ := Equiv.ofBijective _ hbij
    have hsum_r : ∑ i : Fin n, r i = K := by
      calc
        ∑ i : Fin n, r i = ∑ i : Fin n, (σ i : ℕ) := rfl
        _ = ∑ k : Fin n, (k : ℕ) := Equiv.sum_comp σ (fun k : Fin n => (k : ℕ))
        _ = K := by
          dsimp only [K]
          rw [← Finset.sum_range_id n, ← Fin.sum_univ_eq_sum_range]
    rw [← (Finset.mem_filter.1 hr).2, hsum_r] at hm
    exact hm.false
  · have hn_le : n ≤ M + 1 := by
      have hK : n ≤ K + 1 := by
        rcases n with _ | _ | k
        · omega
        · omega
        · have h2 : (k + 1) * 2 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
          have h3 : k + 1 ≤ (k + 2) * (k + 1) / 2 :=
            (Nat.le_div_iff_mul_le zero_lt_two).2 (by rw [mul_comm (k + 2)]; exact h2)
          change k + 2 ≤ (k + 2) * (k + 1) / 2 + 1
          omega
      exact hK.trans (Nat.succ_le_succ (le_max_left _ _))
    rw [det_X_add_one_pow_coeff_eq α β M hM K, sum_det_choose_eq_perm_sum α β M hn_le,
      sum_det_choose_perm_eq_vandermonde]

private lemma factor_X_pow_of_coeff_lt {R : Type*} [CommRing R] (p : R[X]) (K : ℕ)
    (hvan : ∀ m < K, p.coeff m = 0) :
    ∃ h : R[X], p = X ^ K * h ∧ h.eval 0 = p.coeff K := by
  let h : R[X] := ∑ m ∈ Finset.range (p.natDegree + 1 - K), C (p.coeff (m + K)) * X ^ m
  refine ⟨h, ?_, ?_⟩
  · ext d
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hd
    · simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl (fun m _ => by
        rw [show (if d - K = m then p.coeff (m + K) else 0) =
          (if m = d - K then p.coeff (m + K) else 0) by simp only [eq_comm]]),
        Finset.sum_ite_eq']
      split_ifs with hd'
      · congr 1; omega
      · rw [Finset.mem_range] at hd'
        have hlt : p.natDegree < d := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · exact hvan d (not_le.1 hd)
  · rw [Polynomial.eval_finsetSum]
    rcases eq_or_ne (p.natDegree + 1 - K) 0 with h0 | hpos
    · rw [h0, Finset.range_zero, Finset.sum_empty]
      have hlt : p.natDegree < K := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [Polynomial.eval_mul, Polynomial.eval_C, hb]
      · intro h0'; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hpos)) h0'

private lemma map_comp_X_add_one_eq_aeval (p : ℤ[X]) :
    (p.comp (X + 1)).map (Int.castRingHom ℚ) = aeval (X + 1 : ℚ[X]) p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.add_comp, hf, hg]
  | monomial n a => simp [Polynomial.monomial_comp]

private lemma map_det_comp_X_add_one {n : ℕ} (α β : Fin n → ℕ) :
    ((Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det.comp (X + 1)).map
        (Int.castRingHom ℚ) =
      (Matrix.of fun i j => (X + 1 : ℚ[X]) ^ (α j * β i)).det := by
  rw [map_comp_X_add_one_eq_aeval, AlgHom.map_det]
  congr 1; refine Matrix.ext fun i j => ?_
  change aeval (X + 1 : ℚ[X]) ((X : ℤ[X]) ^ (α j * β i)) = _
  simp

private lemma dvd_coeff_X_add_one_of_det_eq_zero {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α β : Fin n → ℕ)
    (hzero : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det = 0) :
    let f : ℤ[X] := (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det
    (p : ℤ) ∣ (f.comp (X + 1)).coeff (n * (n - 1) / 2) := by
  intro f
  have : Fact p.Prime := ⟨hp⟩
  let f₁ : ℤ[X] := f.comp (X + 1)
  have hf₁_van : ∀ m < n * (n - 1) / 2, f₁.coeff m = 0 := fun m hm => by
    have := (det_X_add_one_pow_coeff α β).1 m hm
    rw [← map_det_comp_X_add_one α β, Polynomial.coeff_map] at this
    exact Int.cast_eq_zero.1 this
  obtain ⟨h, hf₁_eq, hh0⟩ := factor_X_pow_of_coeff_lt f₁ (n * (n - 1) / 2) hf₁_van
  let q : ℤ[X] := h.comp (X - 1)
  have hf_eq : f = (X - 1) ^ (n * (n - 1) / 2) * q := by
    have hcomp : f = f₁.comp (X - 1) := by simp [f₁, Polynomial.comp_assoc]
    rw [hcomp, hf₁_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hζ_ne : ζ ≠ 1 := fun h1 => hp.ne_one (by simpa [h1] using hζ.eq_orderOf)
  have hq_root : aeval ζ q = 0 := by
    change aeval ζ f = 0 at hzero
    rw [hf_eq, map_mul, map_pow, map_sub, aeval_X, map_one] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hζ_ne))
  have hdvd : Polynomial.cyclotomic p ℤ ∣ q := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hq_root
  have hq1_eq : q.eval 1 = f₁.coeff (n * (n - 1) / 2) := by
    simpa [q, Polynomial.eval_comp] using hh0
  obtain ⟨r, hr⟩ := hdvd
  exact ⟨r.eval 1, by rw [← hq1_eq, hr, Polynomial.eval_mul, Polynomial.eval_one_cyclotomic_prime]⟩

private lemma dvd_vandermonde_of_det_pow_mul_eq_zero {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (α β : Fin n → ℕ)
    (hzero : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det = 0) :
    (p : ℤ) ∣ (Matrix.vandermonde fun i => (β i : ℤ)).det *
      (Matrix.vandermonde fun j => (α j : ℤ)).det := by
  let f : ℤ[X] := (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det
  let f₁ : ℤ[X] := f.comp (X + 1)
  have hp_dvd_f₁ : (p : ℤ) ∣ f₁.coeff (n * (n - 1) / 2) :=
    dvd_coeff_X_add_one_of_det_eq_zero hp hζ α β hzero
  have hprod_eq : ((f₁.coeff (n * (n - 1) / 2) : ℤ) : ℚ) *
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)) =
      (Matrix.vandermonde fun i => (β i : ℚ)).det *
        (Matrix.vandermonde fun j => (α j : ℚ)).det := by
    have hcoeff' : (f₁.coeff (n * (n - 1) / 2) : ℚ) = (Matrix.of (fun i j =>
        (X + 1 : ℚ[X]) ^ (α j * β i))).det.coeff (n * (n - 1) / 2) := by
      rw [← map_det_comp_X_add_one α β, Polynomial.coeff_map, eq_intCast]
    rw [hcoeff', (det_X_add_one_pow_coeff α β).2]
    calc
      (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹) * (Matrix.vandermonde fun i => (β i : ℚ)).det *
          (Matrix.vandermonde fun j => (α j : ℚ)).det * (∏ d : Fin n, ((d : ℕ).factorial : ℚ))
          = (∏ d : Fin n, ((d : ℕ).factorial : ℚ)⁻¹ * ((d : ℕ).factorial : ℚ)) *
              ((Matrix.vandermonde fun i => (β i : ℚ)).det *
                (Matrix.vandermonde fun j => (α j : ℚ)).det) := by
        rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
        have hinv : ∀ d : Fin n,
            ((d : ℕ).factorial : ℚ)⁻¹ * ((d : ℕ).factorial : ℚ) = 1 := fun d =>
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero _))
        rw [Finset.prod_congr rfl fun d _ => hinv d, Finset.prod_const_one, one_mul]
  have hprod_int : f₁.coeff (n * (n - 1) / 2) * (∏ d : Fin n, ((d : ℕ).factorial : ℤ)) =
      (Matrix.vandermonde fun i => (β i : ℤ)).det *
        (Matrix.vandermonde fun j => (α j : ℤ)).det := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hvan1 : ((Matrix.vandermonde fun i => (β i : ℤ)).map fun x : ℤ => (x : ℚ)).det =
        (Matrix.vandermonde fun i => (β i : ℚ)).det := by congr 1; ext i j; simp
    have hvan2 : ((Matrix.vandermonde fun j => (α j : ℤ)).map fun x : ℤ => (x : ℚ)).det =
        (Matrix.vandermonde fun j => (α j : ℚ)).det := by congr 1; ext i j; simp
    rw [hvan1, hvan2]
    exact hprod_eq
  rw [← hprod_int]
  exact dvd_mul_of_dvd_left hp_dvd_f₁ _

private lemma det_pow_mul_ne_zero_of_field {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : Fin n → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ (a i * b j).val).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let α : Fin n → ℕ := fun j => (b j).val
  let β : Fin n → ℕ := fun i => (a i).val
  have hα : Function.Injective α := fun i j h => hb (ZMod.val_injective p h)
  have hβ : Function.Injective β := fun i j h => ha (ZMod.val_injective p h)
  have hf_eval : aeval ζ (Matrix.of fun i j => (X : ℤ[X]) ^ (α j * β i)).det =
      (Matrix.of fun i j => ζ ^ (a i * b j).val).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    change aeval ζ ((X : ℤ[X]) ^ (α j * β i)) = ζ ^ (a i * b j).val
    rw [map_pow, aeval_X, mul_comm (α j) (β i),
      ← Nat.mod_add_div (β i * α j) p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
      ← ZMod.val_mul]
  intro hzero
  rw [← hf_eval] at hzero
  have hp_dvd := dvd_vandermonde_of_det_pow_mul_eq_zero hp hζ α β hzero
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hndvd : ∀ γ : Fin n → ℕ, Function.Injective γ → (∀ i, γ i < p) →
      ¬ (p : ℤ) ∣ (Matrix.vandermonde fun i => (γ i : ℤ)).det := by
    intro γ hγ hlt hdvd_van
    rw [Matrix.det_vandermonde] at hdvd_van
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hprime_int _).1 hdvd_van
    obtain ⟨j, hj, hij⟩ := (Prime.dvd_finsetProd_iff hprime_int _).1 hi
    have hne : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    have h1 : (γ j : ℤ) - γ i ≠ 0 :=
      sub_ne_zero.2 fun h => hne (hγ (Int.ofNat.inj h)).symm
    have h2 : ((γ j : ℤ) - γ i).natAbs < p := by
      have hi' := hlt i
      have hj' := hlt j
      omega
    have h3 : p ∣ ((γ j : ℤ) - γ i).natAbs := Int.natCast_dvd.1 hij
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 h1) h3) (not_le.2 h2)
  rcases hprime_int.dvd_or_dvd hp_dvd with h1 | h2
  · exact hndvd β hβ (fun i => ZMod.val_lt _) h1
  · exact hndvd α hα (fun j => ZMod.val_lt _) h2

/-- **Chebotarev's theorem on roots of unity.** Let `p` be a prime, let `ζ` be a primitive
`p`-th root of unity in a characteristic-zero integral domain `K`, and let `a, b : Fin n → ZMod p`
be injective maps. Then the `n × n` minor `(ζ ^ (a i * b j).val)` has nonzero determinant. -/
theorem IsPrimitiveRoot.det_pow_mul_ne_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {p n : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : Fin n → ZMod p} (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ (a i * b j).val).det ≠ 0 := by
  let φ : K →+* FractionRing K := algebraMap K (FractionRing K)
  have hφ : Function.Injective φ := IsFractionRing.injective K (FractionRing K)
  have hζ' : IsPrimitiveRoot (φ ζ) p := hζ.map_of_injective hφ
  have hdet := det_pow_mul_ne_zero_of_field hp hζ' ha hb
  intro hzero
  apply hdet
  have hmap : (Matrix.of fun i j => φ ζ ^ (a i * b j).val) =
      (Matrix.of fun i j => ζ ^ (a i * b j).val).map φ := by
    ext i j; simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hzero, map_zero]

end Chebotarev

namespace ZMod

/-- Every square minor of the Fourier character matrix `(e(a i * b j / p))` modulo a prime `p`
has nonzero determinant. -/
theorem det_stdAddChar_mul_ne_zero {p n : ℕ} [Fact p.Prime] {a b : Fin n → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => (stdAddChar (a i * b j) : ℂ)).det ≠ 0 := by
  have hζ : IsPrimitiveRoot (stdAddChar (1 : ZMod p)) p := isPrimitiveRoot_stdAddChar_one p
  have hmat : (Matrix.of fun i j => (stdAddChar (a i * b j) : ℂ)) =
      Matrix.of fun i j => (stdAddChar (1 : ZMod p)) ^ (a i * b j).val := by
    ext i j
    simp only [Matrix.of_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, natCast_zmod_val]
  rw [hmat]
  exact hζ.det_pow_mul_ne_zero Fact.out ha hb

/-- Every square minor of the DFT matrix `(e(-a i * b j / p))` modulo a prime `p` has nonzero
determinant. -/
theorem det_stdAddChar_neg_mul_ne_zero {p n : ℕ} [Fact p.Prime] {a b : Fin n → ZMod p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => (stdAddChar (-(a i * b j)) : ℂ)).det ≠ 0 := by
  have hmat : (Matrix.of fun i j => (stdAddChar (-(a i * b j)) : ℂ)) =
      Matrix.of fun i j => (stdAddChar ((-a i) * b j) : ℂ) := by
    ext i j; simp [neg_mul]
  rw [hmat]
  exact det_stdAddChar_mul_ne_zero (neg_injective.comp ha) hb

/-- **Tao's uncertainty principle for a prime modulus.** If `p` is prime and `f : ZMod p → ℂ` is
nonzero, then `p + 1 ≤ |supp f| + |supp 𝓕f|` (Tao, Theorem 1.1). -/
theorem add_one_le_ncard_support_add {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) (hf : f ≠ 0) :
    p + 1 ≤ (Function.support f).ncard + (Function.support (ZMod.dft f)).ncard := by
  by_contra! hle
  let S : Finset (ZMod p) := Finset.univ.filter fun x => f x ≠ 0
  let T : Finset (ZMod p) := Finset.univ.filter fun x => ZMod.dft f x ≠ 0
  have hS : S.card = (Function.support f).ncard := by
    rw [← Set.ncard_coe_finset S]
    congr 1; ext x; simp [S]
  have hT : T.card = (Function.support (ZMod.dft f)).ncard := by
    rw [← Set.ncard_coe_finset T]
    congr 1; ext x; simp [T]
  have hle_sdiff : S.card ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle_sdiff
  let n := S.card
  let a : Fin n ≃ S := S.equivFin.symm
  let b : Fin n ≃ A := (Finset.equivFinOfCardEq hAcard).symm
  let aVal : Fin n → ZMod p := fun j => (a j).val
  let bVal : Fin n → ZMod p := fun i => (b i).val
  have ha : Function.Injective aVal := Subtype.val_injective.comp a.injective
  have hb : Function.Injective bVal := Subtype.val_injective.comp b.injective
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => stdAddChar (-(bVal i * aVal j))
  have hmul : M *ᵥ (fun j => f (aVal j)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply]
    have hnotT : bVal i ∉ T := (Finset.mem_sdiff.1 (hAsub (b i).property)).2
    have hdft0 : ZMod.dft f (bVal i) = 0 := by simpa [T] using hnotT
    rw [← hdft0, ZMod.dft_apply]
    have hsum : ∑ x : ZMod p, stdAddChar (-(x * bVal i)) • f x =
        ∑ x ∈ S, stdAddChar (-(x * bVal i)) * f x := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · simp [smul_eq_mul]
      · intro x _ hx
        have hfx : f x = 0 := by simpa [S] using hx
        simp [hfx]
    rw [hsum, ← Finset.sum_attach S fun x => stdAddChar (-(x * bVal i)) * f x,
      ← Finset.univ_eq_attach,
      ← Equiv.sum_comp a fun x => stdAddChar (-(x.val * bVal i)) * f x.val]
    exact Finset.sum_congr rfl fun j _ => by simp [aVal, mul_comm]
  have hv0 : (fun j => f (aVal j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (det_stdAddChar_neg_mul_ne_zero hb ha) hmul
  apply hf
  ext x
  by_cases hx : x ∈ S
  · simpa [aVal] using congrFun hv0 (a.symm ⟨x, hx⟩)
  · simpa [S] using hx

end ZMod
