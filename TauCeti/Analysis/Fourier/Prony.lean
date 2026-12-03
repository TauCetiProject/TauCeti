/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Prony's method

For nodes `zⱼ` and weights `cⱼ`, `j < M`, in an integral domain, write `h k = ∑ⱼ cⱼ zⱼ ^ k` for
the samples of the exponential sum. Prony's method recovers the nodes and the weights from the
`2 M` samples `h 0, …, h (2 M - 1)`: the nodes are the roots of the Prony polynomial, whose
coefficients solve a Hankel system, and the weights solve a Vandermonde system.

## Main results

* `TauCeti.prony`: for distinct nodes and nonzero weights, the `M × M` Hankel matrix
  `(h (k + l))` factors as `V diag(c) Vᵀ`, where `V` has entry `zₖ ^ j` in row `j` and column
  `k`, it is nonsingular, the Hankel system `∑ₖ pₖ h (k + l) = -h (M + l)` has exactly one
  solution, every solution gives the Prony polynomial `X ^ M + ∑ₖ pₖ X ^ k = ∏ⱼ (X - zⱼ)`, and
  `c` is the unique solution of `V c = (h 0, …, h (M - 1))`.
* `TauCeti.exists_perm_eq_of_sum_mul_pow_eq`: an exponential sum `∑ⱼ dⱼ wⱼ ^ k` with `M`
  distinct nodes and nonzero weights is determined, up to relabelling, by its samples at
  `k < 2 M`, among all sums of `M` terms.
* `TauCeti.exists_perm_eq_of_expSum_eq`: the same for `∑ⱼ dⱼ exp (ψⱼ x)` sampled at
  `x = 0, 1, …, 2 M - 1`, with exponents whose imaginary parts lie in `[-π, π)`.

The Hankel factorization, the Prony polynomial and the injectivity of `exp` on the strip are
adapted from lean-NASC (https://github.com/bjbraams/lean-NASC), files
`NASC/DiscreteFourier/SamplingAndTransforms.lean` (`existsUnique_prony_annihilator`) and
`NASC/Support/Analysis.lean` (`exp_injOn_im_mem_Ico`); the uniqueness of the parameters is proved
here by testing the samples against products of linear factors.

## References

* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, 2nd ed.,
  Birkhäuser, 2023, §10.1, (10.1)–(10.9) and Algorithm 10.1.
-/

public section

noncomputable section

open Polynomial Matrix Function Finset Lagrange

namespace TauCeti

/-- If two weighted power sums `∑ᵢ cᵢ zᵢ ^ k` and `∑ⱼ dⱼ wⱼ ^ k` agree for every `k < n`, then
`∑ᵢ cᵢ f (zᵢ) = ∑ⱼ dⱼ f (wⱼ)` for every polynomial `f` of natural degree less than `n`. -/
theorem sum_mul_eval_eq_of_sum_mul_pow_eq {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] {z c : ι → R} {w d : κ → R} {n : ℕ}
    (h : ∀ k < n, ∑ i, c i * z i ^ k = ∑ j, d j * w j ^ k) {f : R[X]} (hf : f.natDegree < n) :
    ∑ i, c i * f.eval (z i) = ∑ j, d j * f.eval (w j) := by
  simp only [eval_eq_sum_range' hf, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_left_comm (c _), mul_left_comm (d _), ← Finset.mul_sum,
    h k (Finset.mem_range.mp hk)]

/-- **Prony's method.** For distinct nodes `z` and nonzero weights `c` in an integral domain,
with samples `h k = ∑ⱼ cⱼ zⱼ ^ k`: the Hankel matrix `(h (k + l))` factors as `V diag(c) Vᵀ` with
`V` the transposed Vandermonde matrix, with entry `zₖ ^ j` in row `j` and column `k`, it has
nonzero determinant, the Hankel system
`∑ₖ pₖ h (k + l) = -h (M + l)` has exactly one solution, every solution gives the Prony
polynomial `X ^ M + ∑ₖ pₖ X ^ k = ∏ⱼ (X - zⱼ)`, and `c` is the unique solution of
`V c = (h 0, …, h (M - 1))`. -/
theorem prony {R : Type*} [CommRing R] [IsDomain R] {M : ℕ} (z c : Fin M → R) (hz : Injective z)
    (hc : ∀ j, c j ≠ 0) :
    let h : ℕ → R := fun k => ∑ j, c j * z j ^ k
    let V : Matrix (Fin M) (Fin M) R := (Matrix.vandermonde z)ᵀ
    let H : Matrix (Fin M) (Fin M) R := Matrix.of fun k l => h (k.val + l.val)
    H = V * diagonal c * Vᵀ ∧ H.det ≠ 0 ∧
      (∃! p : Fin M → R, ∀ l : Fin M, ∑ k, p k * h (k.val + l.val) = -h (M + l.val)) ∧
      (∀ p : Fin M → R, (∀ l : Fin M, ∑ k, p k * h (k.val + l.val) = -h (M + l.val)) →
        X ^ M + ∑ k, C (p k) * X ^ k.val = ∏ j, (X - C (z j))) ∧
      ∀ d : Fin M → R, V *ᵥ d = (fun k => h k.val) ↔ d = c := by
  intro h V H
  have hVdet : V.det ≠ 0 := by
    simpa only [V, det_transpose] using det_vandermonde_ne_zero_iff.mpr hz
  have hfactor : H = V * diagonal c * Vᵀ := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [H, h, V, of_apply, Matrix.mul_diagonal, transpose_apply, vandermonde_apply,
      pow_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hHdet : H.det ≠ 0 := by
    rw [hfactor, det_mul, det_mul, det_diagonal, det_transpose V]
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
    apply mulVec_injective_of_det_ne_zero hHdet
    funext l
    simpa only [mulVec, dotProduct, H, of_apply, Nat.add_comm l.val, mul_comm (h _)] using
      (hp l).trans (hq l).symm
  refine ⟨hfactor, hHdet, ⟨_, hq, hsol⟩, fun p hp => ?_, fun d => ?_⟩
  · rw [hsol p hp, hPsum, hP, nodal_eq]
  · have hcV : V *ᵥ c = fun k => h k.val := by
      funext k
      simp only [mulVec, dotProduct, V, h, transpose_apply, vandermonde_apply, mul_comm]
    rw [← hcV]
    exact (mulVec_injective_of_det_ne_zero hVdet).eq_iff

/-- **Uniqueness of the parameters of an exponential sum.** In an integral domain, let `w` be
`M` distinct nodes with nonzero weights `d`. If an arbitrary sum of `M` terms `∑ⱼ cⱼ zⱼ ^ k` has
the same samples as `∑ⱼ dⱼ wⱼ ^ k` for `k < 2 M`, then the two sums agree up to relabelling: the
nodes `z` are distinct as well and `zⱼ = w (e j)`, `cⱼ = d (e j)` for a permutation `e`. -/
theorem exists_perm_eq_of_sum_mul_pow_eq {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    {z w c d : Fin M → R} (hw : Injective w) (hd : ∀ j, d j ≠ 0)
    (h : ∀ k < 2 * M, ∑ j, c j * z j ^ k = ∑ j, d j * w j ^ k) :
    ∃ e : Equiv.Perm (Fin M), ∀ j, z j = w (e j) ∧ c j = d (e j) := by
  classical
  -- Each node `wⱼ` is a node of `z`: test with `∏ᵢ (X - zᵢ) ∏_{i ≠ j} (X - wᵢ)`.
  have hmem (j : Fin M) : ∃ i, z i = w j := by
    have hf : (nodal univ z * nodal (univ.erase j) w).natDegree < 2 * M := by
      rw [natDegree_mul nodal_ne_zero nodal_ne_zero, natDegree_nodal, natDegree_nodal,
        card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
      have := j.pos
      omega
    have := sum_mul_eval_eq_of_sum_mul_pow_eq h hf
    simp only [eval_mul, eval_nodal_at_node (mem_univ _), zero_mul, mul_zero, sum_const_zero]
      at this
    rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [eval_nodal_at_node (mem_erase.mpr ⟨hi, mem_univ i⟩), mul_zero, mul_zero])
      (by simp)] at this
    have hne : eval (w j) (nodal (univ.erase j) w) ≠ 0 :=
      eval_nodal_not_at_node fun i hi => hw.ne (ne_of_mem_erase hi).symm
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp (eval_nodal (s := univ) (v := z) ▸
      (mul_eq_zero.mp (mul_eq_zero.mp this.symm |>.resolve_left (hd j))).resolve_right hne)
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  choose g hg using hmem
  have hginj : Injective g := fun i j hij => hw (by rw [← hg i, ← hg j, hij])
  let e : Equiv.Perm (Fin M) := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm
  have hze (i : Fin M) : z i = w (e i) := by
    rw [← hg]
    exact congrArg z (Equiv.ofBijective_apply_symm_apply g _ i).symm
  -- The weights match: test with `∏_{i ≠ e j} (X - wᵢ)`.
  refine ⟨e, fun j => ⟨hze j, ?_⟩⟩
  have hf : (nodal (univ.erase (e j)) w).natDegree < 2 * M := by
    rw [natDegree_nodal, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := j.pos
    omega
  have hzero {i : Fin M} (hi : i ≠ e j) : eval (w i) (nodal (univ.erase (e j)) w) = 0 :=
    eval_nodal_at_node (mem_erase.mpr ⟨hi, mem_univ i⟩)
  have := sum_mul_eval_eq_of_sum_mul_pow_eq h hf
  simp only [hze] at this
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hzero (e.injective.ne hi), mul_zero])
    (by simp), Finset.sum_eq_single (e j) (fun i _ hi => by rw [hzero hi, mul_zero])
    (by simp)] at this
  exact mul_right_cancel₀
    (eval_nodal_not_at_node fun i hi => hw.ne (ne_of_mem_erase hi).symm) this

open Complex Real in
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
  have hinj : Set.InjOn cexp {x | x.im ∈ Set.Ico (-π) π} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Set.mem_Ico] at hx hy
    refine neg_injective (Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ ?_)
    · simpa only [Complex.neg_im, neg_lt_neg_iff] using hx.2
    · simpa only [Complex.neg_im, neg_le] using hx.1
    · simpa only [Complex.neg_im, neg_lt_neg_iff] using hy.2
    · simpa only [Complex.neg_im, neg_le] using hy.1
    · rw [Complex.exp_neg, Complex.exp_neg, hxy]
  obtain ⟨e, he⟩ := exists_perm_eq_of_sum_mul_pow_eq (z := cexp ∘ φ) (w := cexp ∘ ψ) (c := c)
    (fun i j hij => hψ (hinj (hψim i) (hψim j) hij)) hd fun k hk => by
      simpa only [Function.comp_apply, ← Complex.exp_natCast_mul, mul_comm (k : ℂ)] using
        hsamples k hk
  exact ⟨e, fun j => ⟨hinj (hφim j) (hψim (e j)) (he j).1, (he j).2⟩⟩

end TauCeti
