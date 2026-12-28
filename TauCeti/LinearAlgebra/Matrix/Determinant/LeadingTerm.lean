/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Leading terms of determinants modulo a power of an ideal

Let `I` be an ideal of a commutative ring `R` and `m` a finite type with `r` elements.

If every entry of `M` lies in `I` and every entry of `N` lies in `I * J`, then
`det (M + N) ≡ det M` modulo `I ^ r * J`: in the Leibniz expansion of `det (M + N)`, every term
other than those of `det M` takes at least one factor from `N` and its other factors from `M`.
For `J = I` this says that perturbing a matrix with entries in `I` by a matrix with entries in
`I ^ 2` does not change its determinant modulo `I ^ (r + 1)`.

If `z * e i = 0` for every `i`, the determinant of `z • a + diagonal e * b`, whose `(i, j)` entry
is `z * a i j + e i * b i j`, is exactly `z ^ r * det a + (∏ i, e i) * det b` when `m` is
nonempty: every term of the expansion which mixes a factor `z` with a factor `e i` vanishes. For an
empty `m` the determinant is `1`, while the right-hand side is `2`.

Together, for `z` and the `e i` in `I` and `N` with entries in `I ^ 2`,
`det (z • a + diagonal e * b + N) ≡ z ^ r * det a + (∏ i, e i) * det b` modulo `I ^ (r + 1)`.
This is the determinant computation in the proof of the Gross–Stark conjecture by Dasgupta, Kakde
and Ventullo: there `R` is an Artin algebra with maximal ideal `I`, `z` is the weight coordinate
(`π`, or `π - y`), the `e i` are the infinitesimal Hecke operators `ε_i` with `z ε_i = 0`, `a` and
`b` are the matrices of logarithms and valuations of `p`-units, and `N` collects the errors.

## Main results

* `Matrix.det_add_sub_det_mem_pow_mul`: `det (M + N) - det M ∈ I ^ r * J` when the entries of `M`
  lie in `I` and those of `N` in `I * J`.
* `Matrix.det_smul_add_diagonal_mul`: `det (z • a + diagonal e * b) = z ^ r * det a +
  (∏ i, e i) * det b` when `z * e i = 0` for every `i`.
* `Matrix.det_smul_add_diagonal_mul_add_sub_mem_pow_succ`: the combination of the two, modulo
  `I ^ (r + 1)`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Annals of Mathematics
  188 (2018), §5.1, (85)–(87), pp. 866–867.
-/

public section

namespace Matrix

open Finset

variable {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- **The determinant of a perturbation.** If every entry of `M` lies in `I` and every entry of
`N` lies in `I * J`, then `det (M + N) - det M ∈ I ^ r * J`, where `r` is the size of the
matrices. -/
theorem det_add_sub_det_mem_pow_mul (M N : Matrix m m R) {I J : Ideal R}
    (hM : ∀ i j, M i j ∈ I) (hN : ∀ i j, N i j ∈ I * J) :
    (M + N).det - M.det ∈ I ^ Fintype.card m * J := by
  rw [det_apply', det_apply', ← sum_sub_distrib]
  refine sum_mem fun σ _ ↦ ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  simp only [Matrix.add_apply]
  rw [prod_add, ← sum_erase_add _ _ (mem_powerset_self _), Finset.sdiff_self, prod_empty,
    mul_one, add_sub_cancel_right]
  refine sum_mem fun t ht ↦ ?_
  obtain ⟨htu, -⟩ := mem_erase.mp ht
  have hne : (univ \ t).Nonempty := sdiff_nonempty.mpr fun h ↦ htu (subset_univ t |>.antisymm h)
  have hx : ∏ i ∈ t, M (σ i) i ∈ I ^ #t := by
    simpa using Ideal.prod_mem_prod (I := fun _ ↦ I) fun i _ ↦ hM (σ i) i
  have hy : ∏ i ∈ univ \ t, N (σ i) i ∈ I ^ #(univ \ t) * J := by
    have := Ideal.prod_mem_prod (I := fun _ ↦ I * J) fun i (_ : i ∈ univ \ t) ↦ hN (σ i) i
    rw [prod_const, mul_pow] at this
    exact Ideal.mul_mono_right (Ideal.pow_le_self hne.card_pos.ne') this
  have hcard : #t + #(univ \ t) = Fintype.card m := by
    rw [add_comm, card_sdiff_add_card_eq_card (subset_univ t), card_univ]
  rw [← hcard, pow_add, mul_assoc]
  exact Ideal.mul_mem_mul hx hy

/-- **The determinant of `z • a + diagonal e * b` when `z` kills every `e i`.** Over a nonempty
index type, if `z * e i = 0` for every `i`, the determinant of the matrix with `(i, j)` entry
`z * a i j + e i * b i j` is `z ^ r * det a + (∏ i, e i) * det b`. -/
theorem det_smul_add_diagonal_mul [Nonempty m] (a b : Matrix m m R) {z : R} {e : m → R}
    (h : ∀ i, z * e i = 0) :
    (z • a + diagonal e * b).det = z ^ Fintype.card m * a.det + (∏ i, e i) * b.det := by
  have hdet : (z • a + diagonal e * b).det = (z • a).det + (diagonal e * b).det := by
    rw [det_apply', det_apply', det_apply', ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_add]
    congr 1
    simp only [Matrix.add_apply]
    refine prod_add_eq_of_mul_eq_zero univ_nonempty fun i _ j _ _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, diagonal_mul]
    rw [mul_mul_mul_comm, h, zero_mul]
  rw [hdet, det_smul, det_mul, det_diagonal]

/-- **The leading term of a determinant modulo `I ^ (r + 1)`.** Over a nonempty index type with
`r` elements, if `z` and every `e i` lie in `I`, `z * e i = 0` for every `i`, and every entry of
`N` lies in `I ^ 2`, then the determinant of the matrix with `(i, j)` entry
`z * a i j + e i * b i j + N i j` is congruent to `z ^ r * det a + (∏ i, e i) * det b` modulo
`I ^ (r + 1)`. -/
theorem det_smul_add_diagonal_mul_add_sub_mem_pow_succ [Nonempty m] (a b N : Matrix m m R)
    {I : Ideal R} {z : R} {e : m → R} (hz : z ∈ I) (he : ∀ i, e i ∈ I) (hze : ∀ i, z * e i = 0)
    (hN : ∀ i j, N i j ∈ I ^ 2) :
    (z • a + diagonal e * b + N).det - (z ^ Fintype.card m * a.det + (∏ i, e i) * b.det) ∈
      I ^ (Fintype.card m + 1) := by
  rw [← det_smul_add_diagonal_mul a b hze, pow_succ]
  refine det_add_sub_det_mem_pow_mul _ _ (fun i j ↦ ?_) (fun i j ↦ by simpa [sq] using hN i j)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul]
  exact add_mem (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_right _ _ (he i))

end Matrix
