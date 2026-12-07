/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Arakelov.RelativeSiegel
public import Mathlib.Algebra.MvPolynomial.Degrees
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.MvPolynomial.Abv.Eval

/-!
# Siegel's lemma for values of integer polynomials

Let `K` be a number field of degree `D`. This file proves the form of Siegel's lemma used by Yu
to construct the auxiliary functions of the theory of linear forms in `p`-adic logarithms
(Yu 1990, Lemma 1.5). Let `β₁, …, β_r ∈ K` and let `P_{ij} ∈ ℤ[x₁, …, x_r]`
(`1 ≤ i ≤ n`, `1 ≤ j ≤ m`) satisfy `deg_{x_k} P_{ij} ≤ N_{jk}`. If `X ≥ 1` bounds

`(∑ i, ℓ(P_{ij})) ∏ k, H(β_k) ^ N_{jk}`

for every `j`, where `ℓ(P)` is the length of `P` (the sum of the absolute values of its
coefficients) and `H` the absolute multiplicative height, and if `n > m D`, then there are
rational integers `y₁, …, y_n`, not all zero, with

`∑ i, P_{ij}(β) y_i = 0` for every `j`, and `|y_i| ≤ X ^ (m D / (n - m D))` for every `i`.

The lemma is a consequence of Bombieri and Vaaler's Siegel lemma relative to the extension
`K / ℚ`, in the form `Matrix.exists_ne_zero_int_mulVec_eq_zero_abs_le`: it bounds the entries of
a nonzero integer solution by a power of the product of the relative Euclidean heights of the rows
of the system. The row bound is `TauCeti.arakelovMulHeight_aeval_le`:

`H₂,K(P₁(β), …, P_n(β)) ≤ (∑ i, ℓ(P_i)) ^ D ∏ k, H_K(β_k) ^ N_k`

for the relative Euclidean height `H₂,K` and relative heights `H_K`, if `deg_{x_k} P_i ≤ N_k`. At
an infinite place the Euclidean norm of the row is at most its `ℓ¹`-norm, and each value is at
most `ℓ(P_i) ∏ k, max(1, |β_k|) ^ N_k`; at a finite place the ultrametric inequality removes the
lengths. The local-to-global step is `TauCeti.arakelovMulHeight_le_pow_mul_prod_mulHeight₁_pow`.

## Main results

* `TauCeti.arakelovMulHeight_le_pow_mul_prod_mulHeight₁_pow`: local bounds by `C` times
  `∏ k, max(1, v(x_k)) ^ N_k` at the infinite places, in Euclidean norm, and by
  `∏ k, max(1, v(x_k)) ^ N_k` at the finite places give
  `H₂,K(z) ≤ C ^ [K : ℚ] ∏ k, H_K(x_k) ^ N_k`.
* `TauCeti.arakelovMulHeight_aeval_le`: the relative Euclidean height of a tuple of values of
  integer polynomials.
* `TauCeti.exists_ne_zero_int_sum_aeval_mul_eq_zero_abs_le`: Yu's Siegel lemma.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  Lemma 1.5.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), §2.9, Theorem 2.9.19.
-/

public section

open Finset Module MvPolynomial NumberField Height

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] {ι α κ : Type*} [Fintype κ]

/-- **Local-to-global bound for the Euclidean height.** Let `z : ι → K` and `x : κ → K` be finite
tuples over a number field `K`, let `N : κ → ℕ` and `C ≥ 1`. If at every infinite place `w` the
Euclidean norm of the embedded tuple `z` is at most `C ∏ k, max(w(x_k), 1) ^ N_k`, and at every
finite place `v` every coordinate satisfies `v(z_i) ≤ ∏ k, max(v(x_k), 1) ^ N_k`, then the
relative Euclidean height of `z` is at most `C ^ [K : ℚ] ∏ k, H_K(x_k) ^ N_k`. -/
theorem arakelovMulHeight_le_pow_mul_prod_mulHeight₁_pow [Fintype ι] {C : ℝ} (hC : 1 ≤ C)
    (z : ι → K) (x : κ → K) (N : κ → ℕ)
    (harch : ∀ w : InfinitePlace K,
      √(∑ i, ‖w.embedding (z i)‖ ^ 2) ≤ C * ∏ k, max (w (x k)) 1 ^ N k)
    (hnonarch : ∀ (v : FinitePlace K) (i : ι), v (z i) ≤ ∏ k, max (v (x k)) 1 ^ N k) :
    arakelovMulHeight z ≤ C ^ finrank ℚ K * ∏ k, mulHeight₁ (x k) ^ N k := by
  -- `arakelovMulHeight_eq` sums over the instance `Fintype.ofFinite ι`; `hF` transports `harch`
  -- from the caller's `Fintype ι` instance to that one.
  have hF : ‹Fintype ι› = Fintype.ofFinite ι := Subsingleton.elim _ _
  -- The local factors of the bound are at least `1`.
  have hM (v : AbsoluteValue K ℝ) : 1 ≤ ∏ k, max (v (x k)) 1 ^ N k :=
    Finset.one_le_prod₀ fun k _ ↦ one_le_pow₀ (le_max_right _ _)
  rcases eq_or_ne z 0 with rfl | hz
  · rw [arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun k _ ↦ one_le_pow₀ (one_le_mulHeight₁ _))
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.mp hz; ⟨i⟩
  rw [arakelovMulHeight_eq hz, prod_mulHeight₁_pow_eq, ← mul_assoc, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp only [← mul_pow]
  rw [hF] at harch
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_) ?_
    (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg (zero_le_one.trans hC)
      (zero_le_one.trans (hM w.val))) _)
  · rw [← Real.pow_sqrt_eq_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (harch w) _
  · exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport_iSup hz)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      (Function.HasFiniteMulSupport.prod
        (fun k ↦ (FinitePlace.hasFiniteMulSupport_max_one (x k)).pow (N k)) univ)
      fun v ↦ ciSup_le (hnonarch v)

/-- **The Euclidean height of a tuple of values of integer polynomials.** Let `P : ι → ℤ[x_k]`
be a nonzero tuple of integer polynomials with `deg_{x_k} P_i ≤ N_k`, and let `x : κ → K` be a
point of a number field `K`. Then the relative Euclidean height of `(P_i(x))_i` is at most
`(∑ i, ℓ(P_i)) ^ [K : ℚ] ∏ k, H_K(x_k) ^ N_k`, where `ℓ(P)` is the sum of the absolute values of
the coefficients of `P` and `H_K` the relative height. -/
theorem arakelovMulHeight_aeval_le [Fintype ι] {P : ι → MvPolynomial κ ℤ} (hP : P ≠ 0)
    {N : κ → ℕ} (hN : ∀ i k, (P i).degreeOf k ≤ N k) (x : κ → K) :
    arakelovMulHeight (fun i ↦ aeval x (P i)) ≤
      (∑ i, ∑ s ∈ (P i).support, |((P i).coeff s : ℝ)|) ^ finrank ℚ K *
        ∏ k, mulHeight₁ (x k) ^ N k := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hP
  have hℓ (i : ι) : 0 ≤ ∑ s ∈ (P i).support, |((P i).coeff s : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine arakelovMulHeight_le_pow_mul_prod_mulHeight₁_pow
    ((one_le_sum_abs_coeff hi₀).trans (Finset.single_le_sum (fun i _ ↦ hℓ i) (mem_univ i₀))) _ x N
    (fun w ↦ ?_) fun v i ↦
      IsNonarchimedean.apply_aeval_le (v := v.val) (FinitePlace.add_le v) (hN i) x
  -- At an infinite place the Euclidean norm is at most the `ℓ¹`-norm.
  have hnn (i : ι) : 0 ≤ ‖w.embedding (aeval x (P i))‖ := norm_nonneg _
  calc √(∑ i, ‖w.embedding (aeval x (P i))‖ ^ 2) ≤ ∑ i, ‖w.embedding (aeval x (P i))‖ :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnn i)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hnn i))
    _ ≤ ∑ i, (∑ s ∈ (P i).support, |((P i).coeff s : ℝ)|) * ∏ k, max (w (x k)) 1 ^ N k :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [InfinitePlace.norm_embedding_eq]
          exact w.val.apply_aeval_le (hN i) x
    _ = _ := by rw [Finset.sum_mul]

/-! ### Siegel's lemma -/

/-- The relative Euclidean height of a row `(P_i(β))_i` of Yu's system is at most `X ^ [K : ℚ]`
when `X ≥ 1` bounds `(∑ i, ℓ(P_i)) ∏ k, H(β_k) ^ N_k` in absolute heights. -/
private theorem arakelovMulHeight_aeval_le_pow [Fintype ι] {P : ι → MvPolynomial κ ℤ} {N : κ → ℕ}
    (hN : ∀ i k, (P i).degreeOf k ≤ N k) (β : κ → K) {X : ℝ} (hX : 1 ≤ X)
    (hrow : (∑ i, ∑ s ∈ (P i).support, |((P i).coeff s : ℝ)|) *
      ∏ k, absMulHeight₁ (β k) ^ N k ≤ X) :
    arakelovMulHeight (fun i ↦ aeval β (P i)) ≤ X ^ finrank ℚ K := by
  rcases eq_or_ne P 0 with rfl | hP
  · have h0 : (fun i ↦ aeval β ((0 : ι → MvPolynomial κ ℤ) i)) = 0 := funext fun _ ↦ map_zero _
    rw [h0, arakelovMulHeight_zero]
    exact one_le_pow₀ hX
  refine (arakelovMulHeight_aeval_le hP hN β).trans (le_of_eq_of_le ?_
    (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _) (Finset.prod_nonneg fun k _ ↦
        pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ _)) _)) hrow _))
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, absMulHeight₁_pow_finrank]

/-- **Siegel's lemma for values of integer polynomials** (Yu 1990, Lemma 1.5). Let `K` be a
number field of degree `D`, `β : κ → K`, and let `P_{ij} ∈ ℤ[x_k : k ∈ κ]` (`i ∈ ι`, `j ∈ α`)
satisfy `deg_{x_k} P_{ij} ≤ N_{jk}`. Suppose that `X ≥ 1` and that for every `j`

`(∑ i, ℓ(P_{ij})) ∏ k, H(β_k) ^ N_{jk} ≤ X`,

where `ℓ(P)` is the sum of the absolute values of the coefficients of `P` and `H` the absolute
multiplicative height. If `D · #α < #ι`, there are rational integers `y_i`, not all zero, with
`∑ i, P_{ij}(β) y_i = 0` for every `j` and `|y_i| ≤ X ^ (D #α / (#ι - D #α))` for every `i`. -/
theorem exists_ne_zero_int_sum_aeval_mul_eq_zero_abs_le [Fintype ι] [Fintype α]
    (P : ι → α → MvPolynomial κ ℤ) {N : α → κ → ℕ} (hN : ∀ i j k, (P i j).degreeOf k ≤ N j k)
    (β : κ → K) {X : ℝ} (hX : 1 ≤ X)
    (hrow : ∀ j, (∑ i, ∑ s ∈ (P i j).support, |((P i j).coeff s : ℝ)|) *
      ∏ k, absMulHeight₁ (β k) ^ N j k ≤ X)
    (hcard : finrank ℚ K * Fintype.card α < Fintype.card ι) :
    ∃ y : ι → ℤ, y ≠ 0 ∧ (∀ j, ∑ i, aeval β (P i j) * y i = 0) ∧
      ∀ i, |(y i : ℝ)| ≤ X ^ ((finrank ℚ K * Fintype.card α : ℝ) /
        (Fintype.card ι - finrank ℚ K * Fintype.card α)) := by
  set A : Matrix α ι K := fun j i ↦ aeval β (P i j)
  obtain ⟨y, hy0, hAy, hy⟩ := A.exists_ne_zero_int_mulVec_eq_zero_abs_le hcard
  refine ⟨y, hy0, fun j ↦ congrFun hAy j, fun i ↦ (hy i).trans ?_⟩
  -- Each row has relative Euclidean height at most `X ^ D`.
  have hprod : ∏ j, arakelovMulHeight (A j) ≤ X ^ (finrank ℚ K * Fintype.card α) := by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ ↦ arakelovMulHeight_nonneg _) fun j _ ↦
      arakelovMulHeight_aeval_le_pow (fun i k ↦ hN i j k) β hX (hrow j)
  have hk : (0 : ℝ) ≤ ((Fintype.card ι - finrank ℚ K * Fintype.card α : ℕ) : ℝ)⁻¹ := by
    positivity
  calc (∏ j, arakelovMulHeight (A j)) ^
        ((Fintype.card ι - finrank ℚ K * Fintype.card α : ℕ) : ℝ)⁻¹
      ≤ (X ^ (finrank ℚ K * Fintype.card α)) ^
          ((Fintype.card ι - finrank ℚ K * Fintype.card α : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ arakelovMulHeight_nonneg _) hprod hk
    _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hX), Nat.cast_sub hcard.le,
          Nat.cast_mul, div_eq_mul_inv]

end TauCeti
