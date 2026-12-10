/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

public import TauCeti.LinearAlgebra.Matrix.Hankel

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Algebra.Polynomial.Eval.Degree
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.LinearAlgebra.Lagrange

/-!
# Prony's method

For nodes `zⱼ` and weights `cⱼ`, `j < M`, in an integral domain, write `h k = ∑ⱼ cⱼ zⱼ ^ k` for
the samples of the exponential sum. Prony's method recovers the nodes and the weights from the
`2 M` samples `h 0, …, h (2 M - 1)`: the nodes are the roots of the Prony polynomial, whose
coefficients solve a Hankel system, and the weights solve a Vandermonde system.

## Main results

* `TauCeti.prony`: for distinct nodes and nonzero weights, the `M × M` Hankel matrix
  `TauCeti.hankelMatrix h M = (h (k + l))` factors as `V diag(c) Vᵀ`, where `V` has entry `zₖ ^ j`
  in row `j` and column `k`, its determinant `TauCeti.hankelDet h M` is nonzero, the Hankel
  system `∑ₖ pₖ h (k + l) = -h (M + l)` has exactly one solution, every solution gives the Prony
  polynomial `X ^ M + ∑ₖ pₖ X ^ k = ∏ⱼ (X - zⱼ)`, and `c` is the unique solution of
  `V c = (h 0, …, h (M - 1))`.
* `TauCeti.rank_trajectoryHankel`: a rectangular section of the samples has rank `M` if both
  dimensions are at least `M`, the nodes are pairwise distinct, and each shifted weight is nonzero.
* `TauCeti.exists_perm_eq_of_sum_mul_pow_eq`: an exponential sum `∑ⱼ dⱼ wⱼ ^ k` with `M`
  distinct nodes and nonzero weights is determined, up to relabelling, by its samples at
  `k < 2 M`, among all sums of `M` terms.
* `TauCeti.exists_perm_eq_of_expSum_eq`: the same for `∑ⱼ dⱼ exp (ψⱼ x)` sampled at
  `x = 0, 1, …, 2 M - 1`, with exponents whose imaginary parts lie in `[-π, π)`.

The Hankel factorization and the Prony polynomial are adapted from lean-NASC
(https://github.com/bjbraams/lean-NASC), file `NASC/DiscreteFourier/SamplingAndTransforms.lean`
(`existsUnique_prony_annihilator`); the uniqueness of the parameters is proved here by testing the
samples against products of linear factors, and for exponential sums it uses the injectivity of
`exp` on a strip, `Complex.exp_injOn_im_mem_Ico`.

## References

* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, 2nd ed.,
  Birkhäuser, 2023, §10.1, (10.1)–(10.9) and Algorithm 10.1.
-/

public section

noncomputable section

open Polynomial Matrix Function Finset Lagrange

namespace TauCeti

private theorem factor_trajectoryHankel {R : Type*} [CommRing R] {M : ℕ}
    (z c : Fin M → R) (L K : ℕ) :
    (Matrix.of fun (i : Fin L) (k : Fin K) ↦ ∑ j, c j * z j ^ (i.val + k.val)) =
      (rectVandermonde z 1 L)ᵀ * diagonal c * rectVandermonde z 1 K := by
  ext i k
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, rectVandermonde_apply, pow_add, mul_assoc, mul_comm]

/-- **Prony's method.** For distinct nodes `z` and nonzero weights `c` in an integral domain,
with samples `h k = ∑ⱼ cⱼ zⱼ ^ k`: the Hankel matrix `hankelMatrix h M = (h (k + l))` factors as
`V diag(c) Vᵀ` with `V` the transposed Vandermonde matrix, with entry `zₖ ^ j` in row `j` and
column `k`, its determinant `hankelDet h M` is nonzero, the Hankel system
`∑ₖ pₖ h (k + l) = -h (M + l)` has exactly one solution, every solution gives the Prony
polynomial `X ^ M + ∑ₖ pₖ X ^ k = ∏ⱼ (X - zⱼ)`, and `c` is the unique solution of
`V c = (h 0, …, h (M - 1))`. -/
theorem prony {R : Type*} [CommRing R] [IsDomain R] {M : ℕ} (z c : Fin M → R) (hz : Injective z)
    (hc : ∀ j, c j ≠ 0) :
    let h : ℕ → R := fun k => ∑ j, c j * z j ^ k
    let V : Matrix (Fin M) (Fin M) R := (Matrix.vandermonde z)ᵀ
    hankelMatrix h M = V * diagonal c * Vᵀ ∧ hankelDet h M ≠ 0 ∧
      (∃! p : Fin M → R, ∀ l : Fin M, ∑ k, p k * h (k.val + l.val) = -h (M + l.val)) ∧
      (∀ p : Fin M → R, (∀ l : Fin M, ∑ k, p k * h (k.val + l.val) = -h (M + l.val)) →
        X ^ M + ∑ k, C (p k) * X ^ k.val = ∏ j, (X - C (z j))) ∧
      ∀ d : Fin M → R, V *ᵥ d = (fun k => h k.val) ↔ d = c := by
  intro h V
  have hVdet : V.det ≠ 0 := by
    simpa only [V, det_transpose] using det_vandermonde_ne_zero_iff.mpr hz
  have hfactor : hankelMatrix h M = V * diagonal c * Vᵀ := by
    calc hankelMatrix h M = Matrix.of (fun i k : Fin M ↦ ∑ j, c j * z j ^ (i.val + k.val)) := by
          ext i k
          simp only [hankelMatrix_apply, Matrix.of_apply, h]
      _ = _ := by
          simpa only [V, transpose_transpose, vandermonde_eq_projVandermonde, projVandermonde]
            using factor_trajectoryHankel z c M M
  have hHdet : hankelDet h M ≠ 0 := by
    rw [← det_hankelMatrix, hfactor, det_mul, det_mul, det_diagonal, det_transpose V]
    exact mul_ne_zero (mul_ne_zero hVdet (prod_ne_zero_iff.mpr fun i _ => hc i)) hVdet
  -- The coefficients of the monic polynomial `P = ∏ⱼ (X - zⱼ)` below degree `M`.
  set P : R[X] := nodal univ z with hP
  have hPdeg : P.natDegree = M := by simp [hP, natDegree_nodal]
  have hPsum : X ^ M + ∑ k : Fin M, C (P.coeff k.val) * X ^ k.val = P := by
    have hmon : P.Monic := nodal_monic
    conv_rhs => rw [hmon.as_sum, hPdeg]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => C (P.coeff k) * X ^ k)]
  have hq : ∀ l : Fin M, ∑ k : Fin M, P.coeff k.val * h (k.val + l.val) = -h (M + l.val) := by
    intro l
    have hroot (j : Fin M) : z j ^ M + ∑ k : Fin M, P.coeff k.val * z j ^ k.val = 0 := by
      have := congrArg (Polynomial.eval (z j)) hPsum
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
      rw [this, hP, eval_nodal_at_node (mem_univ j)]
    simp only [h, Finset.mul_sum, pow_add, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc _ = c j * z j ^ l.val * ∑ k : Fin M, P.coeff k.val * z j ^ k.val := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by linear_combination c j * z j ^ l.val * hroot j
  have hsol (p : Fin M → R) (hp : ∀ l : Fin M, ∑ k, p k * h (k.val + l.val) = -h (M + l.val)) :
      p = fun k => P.coeff k.val := by
    -- The Hankel system reads `p ᵥ* H = -(h (M + l))_l`, and `H *ᵥ p = p ᵥ* H` as `Hᵀ = H`.
    apply mulVec_injective_of_det_ne_zero (det_hankelMatrix h M ▸ hHdet)
    rw [← hankelMatrix_transpose, mulVec_transpose, mulVec_transpose]
    funext l
    simpa only [vecMul, dotProduct, hankelMatrix_apply] using (hp l).trans (hq l).symm
  refine ⟨hfactor, hHdet, ⟨_, hq, hsol⟩, fun p hp => ?_, fun d => ?_⟩
  · rw [hsol p hp, hPsum, hP, nodal_eq]
  · have hcV : V *ᵥ c = fun k => h k.val := by
      funext k
      simp only [mulVec, dotProduct, V, h, transpose_apply, vandermonde_apply, mul_comm]
    rw [← hcV]
    exact (mulVec_injective_of_det_ne_zero hVdet).eq_iff

/-- A rectangular Hankel matrix of samples of an exponential sum on `M` distinct nodes has rank
`M` over an integral domain when both dimensions are at least `M` and every shifted weight
`c j * z j ^ s` is nonzero. At shift zero a node may itself vanish.

See Plonka, Potts, Steidl and Tasche, *Numerical Fourier Analysis*, §10.2, Lemma 10.6. -/
theorem rank_trajectoryHankel {R : Type*} [CommRing R] [IsDomain R] {M L K : ℕ}
    {z : Fin M → R} (c : Fin M → R) (s : ℕ) (hz : Injective z)
    (hc : ∀ j, c j * z j ^ s ≠ 0) (hL : M ≤ L) (hK : M ≤ K) :
    (Matrix.of fun (i : Fin L) (k : Fin K) ↦ ∑ j, c j * z j ^ (s + i.val + k.val)).rank = M := by
  let d (j : Fin M) := c j * z j ^ s
  let h (n : ℕ) := ∑ j, d j * z j ^ n
  let H := Matrix.of fun (i : Fin L) (k : Fin K) ↦ h (i.val + k.val)
  have shift (i k : ℕ) : ∑ j, c j * z j ^ (s + i + k) = h (i + k) := by
    simp only [h, d, Nat.add_assoc, pow_add, mul_assoc]
  have hshift : (Matrix.of fun (i : Fin L) (k : Fin K) ↦
      ∑ j, c j * z j ^ (s + i.val + k.val)) = H := by
    ext i k
    simp only [H, Matrix.of_apply, shift]
  rw [hshift]
  refine le_antisymm ?_ ?_
  · -- The rectangular Vandermonde factorization goes through the node space.
    let V := (rectVandermonde z 1 L)ᵀ * diagonal d
    have hfactor : H = V * rectVandermonde z 1 K := factor_trajectoryHankel z d L K
    rw [hfactor]
    exact (rank_mul_le_left ..).trans V.rank_le_width
  · -- The leading square section is the nonsingular Prony matrix for the shifted weights.
    have hdet : (hankelMatrix h M).det ≠ 0 := by
      rw [det_hankelMatrix]
      exact (prony z d hz hc).2.1
    have hminor : H.submatrix (Fin.castLE hL) (Fin.castLE hK) = hankelMatrix h M := by
      ext i k
      simp only [submatrix_apply, H, Matrix.of_apply, Fin.val_castLE, hankelMatrix_apply]
    have hsub := rank_submatrix_le H (Fin.castLE hL) (Fin.castLE hK)
    simpa only [hminor, rank_of_det_ne_zero hdet, Fintype.card_fin] using hsub

/-- **Uniqueness of the parameters of an exponential sum.** In an integral domain, let `w` be
`M` distinct nodes with nonzero weights `d`. If an arbitrary sum of `M` terms `∑ⱼ cⱼ zⱼ ^ k` has
the same samples as `∑ⱼ dⱼ wⱼ ^ k` for `k < 2 M`, then the two sums agree up to relabelling: the
nodes `z` are distinct as well and `zⱼ = w (e j)`, `cⱼ = d (e j)` for a permutation `e`. -/
theorem exists_perm_eq_of_sum_mul_pow_eq {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    {z w c d : Fin M → R} (hw : Injective w) (hd : ∀ j, d j ≠ 0)
    (h : ∀ k < 2 * M, ∑ j, c j * z j ^ k = ∑ j, d j * w j ^ k) :
    ∃ e : Equiv.Perm (Fin M), ∀ j, z j = w (e j) ∧ c j = d (e j) := by
  classical
  -- The test polynomials `∏_{i ≠ j} (X - wᵢ)` have degree `M - 1` and do not vanish at `wⱼ`.
  have hdeg (j : Fin M) : (nodal (univ.erase j) w).natDegree < M := by
    rw [natDegree_nodal_erase (mem_univ j), card_univ, Fintype.card_fin]
    have := j.pos
    omega
  have hne (j : Fin M) : eval (w j) (nodal (univ.erase j) w) ≠ 0 :=
    eval_nodal_erase_ne_zero fun i _ hi ↦ hw.ne hi.symm
  -- Each node `wⱼ` is a node of `z`: test with `∏ᵢ (X - zᵢ) ∏_{i ≠ j} (X - wᵢ)`.
  have hmem (j : Fin M) : ∃ i, z i = w j := by
    have hf : (nodal univ z * nodal (univ.erase j) w).natDegree < 2 * M := by
      rw [natDegree_mul nodal_ne_zero nodal_ne_zero, natDegree_nodal, card_univ, Fintype.card_fin]
      linarith [hdeg j]
    have := sum_mul_eval_eq_of_sum_mul_pow_eq h hf
    simp only [eval_mul, eval_nodal_at_node (mem_univ _), zero_mul, mul_zero, sum_const_zero]
      at this
    rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [eval_nodal_at_node (mem_erase.mpr ⟨hi, mem_univ i⟩), mul_zero, mul_zero])
      (by simp)] at this
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp (eval_nodal (s := univ) (v := z) ▸
      (mul_eq_zero.mp (mul_eq_zero.mp this.symm |>.resolve_left (hd j))).resolve_right (hne j))
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  choose g hg using hmem
  have hginj : Injective g := fun i j hij => hw (by rw [← hg i, ← hg j, hij])
  let e : Equiv.Perm (Fin M) := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm
  have hze (i : Fin M) : z i = w (e i) := by
    rw [← hg]
    exact congrArg z (Equiv.ofBijective_apply_symm_apply g _ i).symm
  -- The weights match: test with `∏_{i ≠ e j} (X - wᵢ)`.
  refine ⟨e, fun j => ⟨hze j, ?_⟩⟩
  have hf : (nodal (univ.erase (e j)) w).natDegree < 2 * M := by linarith [hdeg (e j)]
  have hzero {i : Fin M} (hi : i ≠ e j) : eval (w i) (nodal (univ.erase (e j)) w) = 0 :=
    eval_nodal_at_node (mem_erase.mpr ⟨hi, mem_univ i⟩)
  have := sum_mul_eval_eq_of_sum_mul_pow_eq h hf
  simp only [hze] at this
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hzero (e.injective.ne hi), mul_zero])
    (by simp), Finset.sum_eq_single (e j) (fun i _ hi => by rw [hzero hi, mul_zero])
    (by simp)] at this
  exact mul_right_cancel₀ (hne (e j)) this

open _root_.Complex Real in
/-- **Uniqueness of the parameters of an exponential sum.** An exponential sum
`∑ⱼ dⱼ exp (ψⱼ x)` with `M` distinct exponents `ψⱼ` and nonzero coefficients `dⱼ` is determined,
up to relabelling, by its values at `x = 0, 1, …, 2 M - 1`, among all exponential sums of `M`
terms, provided all exponents have imaginary part in `[-π, π)`: a sum `∑ⱼ cⱼ exp (φⱼ x)` with the
same samples has `φⱼ = ψ (e j)` and `cⱼ = d (e j)` for a permutation `e`. -/
theorem exists_perm_eq_of_expSum_eq {M : ℕ} (φ ψ c d : Fin M → ℂ) (hψ : Injective ψ)
    (hd : ∀ j, d j ≠ 0) (hφim : ∀ j, (φ j).im ∈ Set.Ico (-π) π)
    (hψim : ∀ j, (ψ j).im ∈ Set.Ico (-π) π)
    (hsamples : ∀ k : ℕ, k < 2 * M →
      ∑ j, c j * cexp (φ j * k) = ∑ j, d j * cexp (ψ j * k)) :
    ∃ e : Equiv.Perm (Fin M), ∀ j, φ j = ψ (e j) ∧ c j = d (e j) := by
  -- `exp` is injective on the strip `-π ≤ im x < π`.
  have hinj := Complex.exp_injOn_im_mem_Ico (a := -π) (b := π) (by linarith)
  obtain ⟨e, he⟩ := exists_perm_eq_of_sum_mul_pow_eq (z := cexp ∘ φ) (w := cexp ∘ ψ) (c := c)
    (fun i j hij => hψ (hinj (hψim i) (hψim j) hij)) hd fun k hk => by
      simpa only [Function.comp_apply, ← Complex.exp_natCast_mul, mul_comm (k : ℂ)] using
        hsamples k hk
  exact ⟨e, fun j => ⟨hinj (hφim j) (hψim (e j)) (he j).1, (he j).2⟩⟩

end TauCeti
