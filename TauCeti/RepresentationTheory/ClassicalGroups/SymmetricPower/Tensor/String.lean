/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.BinaryForm
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Tensor.HighestVector
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.RingTheory.Derivation.Leibniz
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# The strings of highest weight vectors in tensor products of binary forms

In the tensor product of the binary forms of degrees `m` and `n`, let `v_r`, for `r ≤ min m n`, be
the highest weight vector `TauCeti.polynomialTensorHighest`, of weight `N = m + n - 2 r` for
`SL₂`. The lowering operator `F = y ∂_x`, acting on both factors by the Leibniz rule, generates
from it the string `v_r, F v_r, …, F ^ N v_r`. This file normalizes the string to

`s_(r,k) = (N (N - 1) ⋯ (N - k + 1))⁻¹ • F ^ k v_r`   (`TauCeti.polynomialTensorString`).

Over a field of characteristic zero, which is assumed from here on, the scalar is `(N - k)! / N!`
for `k ≤ N`, and the string behaves like the binary monomial `e_k^N = x ^ (N - k) * y ^ k`: the
lowering operator sends `s_(r,k)` to `(N - k) s_(r,k+1)` and the raising operator `x ∂_y` sends it
to `k s_(r,k-1)`. In binary monomials it is

`s_(r,k) = (choose N k)⁻¹ • (x ⊗ y - y ⊗ x) ^ r *
  ∑_{i + j = k} choose (m - r) i * choose (n - r) j • e_i^(m-r) ⊗ e_j^(n-r)`.

So the linear map `e_k^N ↦ s_(r,k)` (`TauCeti.polynomialTensorStringMap`) sends the `N`-th power
of a linear form `ℓ` to `(x ⊗ y - y ⊗ x) ^ r * (ℓ ^ (m - r) ⊗ ℓ ^ (n - r))`. Since these powers span
the forms of degree `N`, and a matrix `g` multiplies `x ⊗ y - y ⊗ x` by `det g`, the map
intertwines the substitution by `g`, up to the factor `det g ^ r`. It is injective on the forms of
degree `N` for `r ≤ min m n`, so it embeds `det ^ r ⊗ Sym^N(K²)` in `Symᵐ(K²) ⊗ Symⁿ(K²)`.

The vectors `s_(r,k)`, for `r ≤ min m n` and `k ≤ N`, form a basis of the tensor product
(`TauCeti.polynomialTensorStringBasis`), adapted to the Clebsch–Gordan decomposition: the vectors
with a given `r` span the image of the embedding of `det ^ r ⊗ Sym^N(K²)`. The decomposition for the
coordinate model of the `sl₂`-modules is `TauCeti.Sl2Std.isInternal_cgSummand`. For the invariant
Hermitian form over `ℝ` or `ℂ` the basis is orthogonal, see
`TauCeti/RepresentationTheory/ClassicalGroups/SymmetricPower/Tensor/Form.lean`.

## Main definitions

* `TauCeti.polynomialTensorString K m n r k`: the vector `s_(r,k)`, zero for `k > N`.
* `TauCeti.polynomialTensorStringMap K m n r`: the linear map sending `e_k^N` to `s_(r,k)`.
* `TauCeti.polynomialTensorStringBasis K m n`: the basis of the vectors `s_(r,k)`.

## Main results

* `TauCeti.hasPrimitiveVectorWith_polynomialTensorHighest`: `v_r` is a primitive vector of weight
  `m + n - 2 r` for the `sl₂`-triple of the operators `x ∂_x - y ∂_y`, `x ∂_y`, `y ∂_x`.
* `TauCeti.pow_tensorPolynomialOperator_polynomialTensorHighest`: the lowerings `F ^ k v_r` in
  binary monomials, over every commutative ring.
* `TauCeti.tensorPolynomialOperator_one_zero_polynomialTensorString`,
  `TauCeti.tensorPolynomialOperator_zero_one_polynomialTensorString`,
  `TauCeti.tensorPolynomialOperator_sub_polynomialTensorString`: the action of the `sl₂`-triple on
  the strings.
* `TauCeti.map_polynomialAction_polynomialTensorStringMap` and
  `TauCeti.map_polynomialAction_polynomialTensorString`: the action of matrices on the strings.
* `TauCeti.linearIndependent_polynomialTensorString`: the strings are linearly independent.
* `TauCeti.injOn_polynomialTensorStringMap` and `TauCeti.polynomialTensorStringMap_mem_range`: the
  string map is injective on the forms of degree `N`, with values in the tensor product of the forms
  of degrees `m` and `n`.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, arXiv:2201.09397v5, §11.4, pp. 62–65: the
  representations of `SL₂` on binary forms and the decomposition of their tensor products.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

namespace TauCeti

section Ladder

variable {R : Type*} [CommRing R] {m n r : ℕ}

/-- The raising operator kills `v_r`. -/
@[simp]
theorem tensorPolynomialOperator_zero_one_polynomialTensorHighest :
    tensorPolynomialOperator R 0 1 (polynomialTensorHighest R m n r) = 0 := by
  by_cases h : r ≤ m ∧ r ≤ n
  · rw [polynomialTensorHighest_of_le h.1 h.2,
      ← pow_one (tensorPolynomialOperator R 0 1),
      Module.End.pow_apply_pow_mul_of_leibniz (tensorPolynomialOperator_mul R 0 1) (by simp)]
    simp [← polynomialMonomial_zero_right]
  · rw [polynomialTensorHighest_of_not_le h, map_zero]

/-- The diagonal operator `x ∂_x - y ∂_y` multiplies `v_r` by its weight `m + n - 2 r`. -/
theorem tensorPolynomialOperator_sub_polynomialTensorHighest :
    tensorPolynomialOperator R 0 0 (polynomialTensorHighest R m n r) -
        tensorPolynomialOperator R 1 1 (polynomialTensorHighest R m n r) =
      ((m + n - 2 * r : ℕ) : R) • polynomialTensorHighest R m n r := by
  by_cases h : r ≤ m ∧ r ≤ n
  · rw [← LinearMap.sub_apply, polynomialTensorHighest_of_le h.1 h.2,
      ← pow_one (tensorPolynomialOperator R 0 0 - tensorPolynomialOperator R 1 1),
      Module.End.pow_apply_pow_mul_of_leibniz
        (fun x y ↦ by simp only [LinearMap.sub_apply, tensorPolynomialOperator_mul]; ring)
        (by simp [LinearMap.sub_apply]),
      show m + n - 2 * r = (m - r) + (n - r) by omega, ← mul_smul_comm]
    simp [LinearMap.sub_apply, ← polynomialMonomial_zero_right, add_smul, TensorProduct.smul_tmul']
  · simp [polynomialTensorHighest_of_not_le h]

/-- **`v_r` is a primitive vector** of weight `m + n - 2 r`, for `r ≤ min m n`, for the
`sl₂`-triple `x ∂_x - y ∂_y`, `x ∂_y`, `y ∂_x` acting on the tensor product. -/
theorem hasPrimitiveVectorWith_polynomialTensorHighest [Nontrivial R] (hm : r ≤ m) (hn : r ≤ n) :
    (isSl2Triple_polynomialOperator R (show (0 : Fin 2) ≠ 1 by decide)).HasPrimitiveVectorWith
      (polynomialTensorHighest R m n r) ((m + n - 2 * r : ℕ) : R) where
  ne_zero := polynomialTensorHighest_ne_zero hm hn
  lie_h := by
    rw [← tensorPolynomialOperator_sub_polynomialTensorHighest, sub_lie]
    simp only [tensorPolynomialOperator_eq_toEnd, LieModule.toEnd_apply_apply]
  lie_e := by
    rw [← tensorPolynomialOperator_zero_one_polynomialTensorHighest (m := m) (n := n) (r := r),
      tensorPolynomialOperator_eq_toEnd, LieModule.toEnd_apply_apply]

/-- The lowerings of `v_r`: `(y ∂_x)ᵏ v_r` is `k!` times
`(x ⊗ y - y ⊗ x) ^ r * ∑_{i + j = k} (m - r choose i) (n - r choose j) e_i^(m-r) ⊗ e_j^(n-r)`. -/
theorem pow_tensorPolynomialOperator_polynomialTensorHighest (hm : r ≤ m) (hn : r ≤ n) (k : ℕ) :
    (tensorPolynomialOperator R 1 0 ^ k) (polynomialTensorHighest R m n r) =
      (k.factorial : R) • ((X 0 ⊗ₜ X 1 - X 1 ⊗ₜ X 0) ^ r *
        ∑ ij ∈ Finset.antidiagonal k, (((m - r).choose ij.1 * (n - r).choose ij.2 : ℕ) : R) •
          (polynomialMonomial R (m - r) ij.1 ⊗ₜ polynomialMonomial R (n - r) ij.2)) := by
  rw [polynomialTensorHighest_of_le hm hn, Module.End.pow_apply_pow_mul_of_leibniz
    (tensorPolynomialOperator_mul R 1 0) (by simp), pow_tensorPolynomialOperator_tmul,
    ← mul_smul_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← polynomialMonomial_zero_right, ← polynomialMonomial_zero_right,
    pow_polynomialOperator_one_zero_polynomialMonomial,
    pow_polynomialOperator_one_zero_polynomialMonomial, TensorProduct.smul_tmul_smul, smul_smul,
    ← Nat.cast_smul_eq_nsmul R, smul_smul]
  have hk : k.choose ij.1 * ((m - r).descFactorial ij.1 * (n - r).descFactorial ij.2) =
      k.factorial * ((m - r).choose ij.1 * (n - r).choose ij.2) := by
    obtain rfl := Finset.mem_antidiagonal.mp hij
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add]
    ring
  simp only [Nat.sub_zero, zero_add, ← Nat.cast_mul, hk]

/-- The string of lowerings of `v_r` stops after `m + n - 2 r` steps. -/
theorem pow_tensorPolynomialOperator_polynomialTensorHighest_eq_zero {k : ℕ}
    (hk : m + n - 2 * r < k) :
    (tensorPolynomialOperator R 1 0 ^ k) (polynomialTensorHighest R m n r) = 0 := by
  by_cases h : r ≤ m ∧ r ≤ n
  · rw [pow_tensorPolynomialOperator_polynomialTensorHighest h.1 h.2, Finset.sum_eq_zero,
      mul_zero, smul_zero]
    intro ij hij
    have hij := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge (m - r) ij.1 with h1 | h1
    · simp [h1]
    · simp [show n - r < ij.2 by omega]
  · rw [polynomialTensorHighest_of_not_le h, map_zero]

end Ladder

section String

variable (K : Type*) [Field K]

/-- The `k`-th vector of the **normalized string** of the highest weight vector `v_r` in the tensor
product of the binary forms of degrees `m` and `n`: with `N = m + n - 2 r`, it is the `k`-th
lowering `(y ∂_x)ᵏ v_r` divided by `N (N - 1) ⋯ (N - k + 1)`, and zero for `k > N`. Over a field of
characteristic zero it is `(N - k)! / N!` times this lowering
(`TauCeti.polynomialTensorString_eq_factorial_div_smul`), and it corresponds to the binary monomial
`e_k^N = x ^ (N - k) * y ^ k`. -/
noncomputable def polynomialTensorString (m n r k : ℕ) :
    MvPolynomial (Fin 2) K ⊗[K] MvPolynomial (Fin 2) K :=
  ((m + n - 2 * r).descFactorial k : K)⁻¹ •
    (tensorPolynomialOperator K 1 0 ^ k) (polynomialTensorHighest K m n r)

theorem polynomialTensorString_def (m n r k : ℕ) :
    polynomialTensorString K m n r k = ((m + n - 2 * r).descFactorial k : K)⁻¹ •
      (tensorPolynomialOperator K 1 0 ^ k) (polynomialTensorHighest K m n r) :=
  (rfl)

/-- The string starts at the highest weight vector. -/
@[simp]
theorem polynomialTensorString_zero (m n r : ℕ) :
    polynomialTensorString K m n r 0 = polynomialTensorHighest K m n r := by
  simp [polynomialTensorString_def]

variable {K} {m n r k : ℕ}

/-- The string vanishes past its last vector, of index `m + n - 2 r`. -/
@[simp]
theorem polynomialTensorString_of_lt (hk : m + n - 2 * r < k) :
    polynomialTensorString K m n r k = 0 := by
  rw [polynomialTensorString_def, pow_tensorPolynomialOperator_polynomialTensorHighest_eq_zero hk,
    smul_zero]

theorem polynomialTensorString_of_not_le (h : ¬(r ≤ m ∧ r ≤ n)) :
    polynomialTensorString K m n r k = 0 := by
  rw [polynomialTensorString_def, polynomialTensorHighest_of_not_le h, map_zero, smul_zero]

/-- **The weights of the string**: `x ∂_x - y ∂_y` multiplies the `k`-th vector by `N - 2 k`,
where `N = m + n - 2 r`. -/
theorem tensorPolynomialOperator_sub_polynomialTensorString :
    tensorPolynomialOperator K 0 0 (polynomialTensorString K m n r k) -
        tensorPolynomialOperator K 1 1 (polynomialTensorString K m n r k) =
      (((m + n - 2 * r : ℕ) : K) - 2 * k) • polynomialTensorString K m n r k := by
  by_cases h : r ≤ m ∧ r ≤ n
  swap
  · simp [polynomialTensorString_of_not_le h]
  have hlie := (hasPrimitiveVectorWith_polynomialTensorHighest (R := K) h.1
    h.2).lie_h_pow_toEnd_f k
  rw [sub_lie, ← LieModule.toEnd_apply_apply K, ← LieModule.toEnd_apply_apply K,
    ← tensorPolynomialOperator_eq_toEnd, ← tensorPolynomialOperator_eq_toEnd,
    ← tensorPolynomialOperator_eq_toEnd] at hlie
  rw [polynomialTensorString_def, ← LinearMap.sub_apply, map_smul, LinearMap.sub_apply, hlie,
    smul_comm]

/-- The string lies in the tensor product of the forms of degree `m` with those of degree `n`. -/
theorem polynomialTensorString_mem_range :
    polynomialTensorString K m n r k ∈ LinearMap.range (TensorProduct.map
      (homogeneousSubmodule (Fin 2) K m).subtype (homogeneousSubmodule (Fin 2) K n).subtype) := by
  rw [polynomialTensorString_def]
  refine Submodule.smul_mem _ _ ?_
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact polynomialTensorHighest_mem_range
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact tensorPolynomialOperator_mem_range_map_subtype 1 0 ih

variable (K m n r) in
/-- The linear map from the binary forms of degree `N = m + n - 2 r` to the tensor product that
sends the binary monomial `e_k^N` to the `k`-th vector of the string of `v_r`. On all polynomials it
reads the coefficients of degree `N` only. Over a field of characteristic zero it intertwines the
substitutions of standard vectors up to the factor `det ^ r`
(`TauCeti.map_polynomialAction_polynomialTensorStringMap`). -/
noncomputable def polynomialTensorStringMap :
    MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K ⊗[K] MvPolynomial (Fin 2) K :=
  ∑ k ∈ Finset.range (m + n - 2 * r + 1),
    (lcoeff K (Finsupp.single 0 (m + n - 2 * r - k) + Finsupp.single 1 k)).smulRight
      (polynomialTensorString K m n r k)

theorem polynomialTensorStringMap_apply (p : MvPolynomial (Fin 2) K) :
    polynomialTensorStringMap K m n r p =
      ∑ k ∈ Finset.range (m + n - 2 * r + 1),
        p.coeff (Finsupp.single 0 (m + n - 2 * r - k) + Finsupp.single 1 k) •
          polynomialTensorString K m n r k := by
  simp [polynomialTensorStringMap, LinearMap.sum_apply]

/-- The string map sends the binary monomial `e_k^N`, where `N = m + n - 2 r`, to the `k`-th vector
of the string. -/
@[simp]
theorem polynomialTensorStringMap_polynomialMonomial :
    polynomialTensorStringMap K m n r (polynomialMonomial K (m + n - 2 * r) k) =
      polynomialTensorString K m n r k := by
  rcases le_or_gt k (m + n - 2 * r) with hk | hk
  · rw [polynomialTensorStringMap_apply, Finset.sum_eq_single_of_mem k
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), coeff_polynomialMonomial_self hk, one_smul]
    intro i _ hik
    rw [coeff_polynomialMonomial_of_ne, zero_smul]
    exact fun h ↦ hik (by simpa using congr($h 1))
  · rw [polynomialMonomial_of_lt hk, map_zero, polynomialTensorString_of_lt hk]

/-- The values of the string map lie in the tensor product of the forms of degree `m` with those of
degree `n`. -/
theorem polynomialTensorStringMap_mem_range (p : MvPolynomial (Fin 2) K) :
    polynomialTensorStringMap K m n r p ∈ LinearMap.range (TensorProduct.map
      (homogeneousSubmodule (Fin 2) K m).subtype (homogeneousSubmodule (Fin 2) K n).subtype) := by
  rw [polynomialTensorStringMap_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ polynomialTensorString_mem_range

/-- The string map only reads the homogeneous component of degree `m + n - 2 r`. -/
@[simp]
theorem polynomialTensorStringMap_homogeneousComponent (p : MvPolynomial (Fin 2) K) :
    polynomialTensorStringMap K m n r (homogeneousComponent (m + n - 2 * r) p) =
      polynomialTensorStringMap K m n r p := by
  simp only [polynomialTensorStringMap_apply, coeff_homogeneousComponent]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  rw [ite_eq_left]
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  omega

end String

section CharZero

variable {K : Type*} [Field K] [CharZero K] {m n r k : ℕ}

/-- The string with its factorial normalization `(N - k)! / N!`, where `N = m + n - 2 r`. -/
theorem polynomialTensorString_eq_factorial_div_smul :
    polynomialTensorString K m n r k =
      ((m + n - 2 * r - k).factorial / (m + n - 2 * r).factorial : K) •
        (tensorPolynomialOperator K 1 0 ^ k) (polynomialTensorHighest K m n r) := by
  rcases lt_or_ge (m + n - 2 * r) k with hk | hk
  · rw [polynomialTensorString_of_lt hk,
      pow_tensorPolynomialOperator_polynomialTensorHighest_eq_zero hk, smul_zero]
  rw [polynomialTensorString_def, ← Nat.factorial_mul_descFactorial hk]
  congr 1
  have := Nat.cast_ne_zero (R := K).mpr (m + n - 2 * r - k).factorial_ne_zero
  push_cast
  rw [div_mul_cancel_left₀ this]

/-- **The string in binary monomials**: for `r ≤ min m n`, with `N = m + n - 2 r`, the `k`-th vector
of the string is
`(x ⊗ y - y ⊗ x) ^ r * ∑_{i + j = k} (m - r choose i) (n - r choose j) e_i^(m-r) ⊗ e_j^(n-r)`
divided by `N choose k`. -/
theorem polynomialTensorString_eq_sum (hm : r ≤ m) (hn : r ≤ n) (k : ℕ) :
    polynomialTensorString K m n r k =
      ((m + n - 2 * r).choose k : K)⁻¹ • ((X 0 ⊗ₜ X 1 - X 1 ⊗ₜ X 0) ^ r *
        ∑ ij ∈ Finset.antidiagonal k, (((m - r).choose ij.1 * (n - r).choose ij.2 : ℕ) : K) •
          (polynomialMonomial K (m - r) ij.1 ⊗ₜ polynomialMonomial K (n - r) ij.2)) := by
  rw [polynomialTensorString_def, pow_tensorPolynomialOperator_polynomialTensorHighest hm hn,
    smul_smul, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_inv, mul_comm _ (_)⁻¹,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-! ### The `sl₂`-ladder -/

/-- **The lowering operator on the string**: `y ∂_x` sends the `k`-th vector to `N - k` times the
next one, where `N = m + n - 2 r`. -/
@[simp]
theorem tensorPolynomialOperator_one_zero_polynomialTensorString :
    tensorPolynomialOperator K 1 0 (polynomialTensorString K m n r k) =
      ((m + n - 2 * r - k : ℕ) : K) • polynomialTensorString K m n r (k + 1) := by
  rw [polynomialTensorString_def, polynomialTensorString_def, map_smul, ← mul_apply_eq_comp,
    ← pow_succ']
  rcases lt_or_ge k (m + n - 2 * r) with hk | hk
  · rw [Nat.descFactorial_succ, Nat.cast_mul, mul_inv, smul_smul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [pow_tensorPolynomialOperator_polynomialTensorHighest_eq_zero (by omega), smul_zero,
      smul_zero, smul_zero]

/-- **The raising operator on the string**: `x ∂_y` sends the `k`-th vector to `k` times the
previous one, for `k ≤ m + n - 2 r`; in particular it kills the highest weight vector. -/
@[simp]
theorem tensorPolynomialOperator_zero_one_polynomialTensorString (hk : k ≤ m + n - 2 * r) :
    tensorPolynomialOperator K 0 1 (polynomialTensorString K m n r k) =
      (k : K) • polynomialTensorString K m n r (k - 1) := by
  by_cases h : r ≤ m ∧ r ≤ n
  swap
  · rw [polynomialTensorString_of_not_le h, polynomialTensorString_of_not_le h, map_zero,
      smul_zero]
  rcases k with _ | k
  · simp
  have hlie := (hasPrimitiveVectorWith_polynomialTensorHighest (R := K) h.1
    h.2).lie_e_pow_succ_toEnd_f k
  rw [← LieModule.toEnd_apply_apply K, ← tensorPolynomialOperator_eq_toEnd,
    ← tensorPolynomialOperator_eq_toEnd] at hlie
  rw [polynomialTensorString_def, polynomialTensorString_def, map_smul, hlie, smul_smul,
    smul_smul, Nat.add_sub_cancel, Nat.descFactorial_succ, Nat.cast_mul, mul_inv,
    ← Nat.cast_sub (by omega)]
  congr 1
  have : ((m + n - 2 * r - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-! ### Equivariance -/

/-- **The string map on powers of linear forms**: for `r ≤ min m n`, the `N`-th power of
`ℓ = u x + v y`, where `N = m + n - 2 r`, goes to
`(x ⊗ y - y ⊗ x) ^ r * (ℓ ^ (m - r) ⊗ ℓ ^ (n - r))`. -/
theorem polynomialTensorStringMap_smul_X_add_smul_X_pow (hm : r ≤ m) (hn : r ≤ n) (u v : K) :
    polynomialTensorStringMap K m n r ((u • X 0 + v • X 1) ^ (m + n - 2 * r)) =
      (X 0 ⊗ₜ X 1 - X 1 ⊗ₜ X 0) ^ r *
        ((u • X 0 + v • X 1) ^ (m - r)) ⊗ₜ ((u • X 0 + v • X 1) ^ (n - r)) := by
  rw [← sum_smul_sum_antidiagonal_polynomialMonomial_tmul, smul_X_zero_add_smul_X_one_pow,
    map_sum, Finset.mul_sum,
    show m - r + (n - r) = m + n - 2 * r by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : ((m + n - 2 * r).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'
  rw [map_smul, polynomialTensorStringMap_polynomialMonomial, polynomialTensorString_eq_sum hm hn,
    smul_smul, mul_right_comm, mul_inv_cancel₀ hk, one_mul, mul_smul_comm]

/-- **Equivariance of the string map**: the substitution of standard vectors by `g` in both
factors of the tensor product corresponds to `det g ^ r` times the substitution by `g` in the
binary forms of degree `m + n - 2 r`. So for invertible `g` the string map is an intertwining map
from `det ^ r ⊗ Sym^(m + n - 2 r)(K²)` to `Symᵐ(K²) ⊗ Symⁿ(K²)`. -/
theorem map_polynomialAction_polynomialTensorStringMap (g : Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) :
    Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g)
        (polynomialTensorStringMap K m n r p) =
      g.det ^ r • polynomialTensorStringMap K m n r (polynomialAction g p) := by
  by_cases h : r ≤ m ∧ r ≤ n
  swap
  · simp [polynomialTensorStringMap_apply, polynomialTensorString_of_not_le h]
  obtain ⟨hm, hn⟩ := h
  rw [← polynomialTensorStringMap_homogeneousComponent,
    ← polynomialTensorStringMap_homogeneousComponent (polynomialAction g p),
    homogeneousComponent_polynomialAction]
  have hp : homogeneousComponent (m + n - 2 * r) p ∈ Submodule.span K
      (Set.range fun v : Fin 2 → K ↦
        (∑ i, v i • X i : MvPolynomial (Fin 2) K) ^ (m + n - 2 * r)) := by
    rw [MvPolynomial.span_range_sum_smul_X_pow_eq_homogeneousSubmodule]
    exact homogeneousComponent_mem _ p
  generalize homogeneousComponent (m + n - 2 * r) p = q at hp ⊢
  -- Both sides are linear, and the powers of linear forms span.
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨v, rfl⟩ := hq
    have hv : polynomialAction g (v 0 • X 0 + v 1 • X 1) =
        (g *ᵥ v) 0 • X 0 + (g *ᵥ v) 1 • X 1 := by
      simpa only [smul_eq_C_mul, Fin.sum_univ_two] using polynomialAction_sum_C_mul_X g v
    simp only [Fin.sum_univ_two, map_pow, hv,
      polynomialTensorStringMap_smul_X_add_smul_X_pow hm hn, map_mul,
      map_polynomialAction_tmul_sub_tmul, Algebra.TensorProduct.map_tmul, smul_pow, smul_mul_assoc]
  | zero => simp
  | add q q' _ _ hq hq' => simp [hq, hq']
  | smul c q _ hq => simp [hq, smul_comm c]

/-- **The `GL₂`-action on the string**: the substitution of standard vectors by `g` in both factors
acts on the string of `v_r` by `det g ^ r` times the matrix of the substitution by `g` on the
binary monomials of degree `N = m + n - 2 r`. -/
theorem map_polynomialAction_polynomialTensorString (g : Matrix (Fin 2) (Fin 2) K) :
    Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g)
        (polynomialTensorString K m n r k) =
      g.det ^ r • ∑ i ∈ Finset.range (m + n - 2 * r + 1),
        (polynomialAction g (polynomialMonomial K (m + n - 2 * r) k)).coeff
          (Finsupp.single 0 (m + n - 2 * r - i) + Finsupp.single 1 i) •
            polynomialTensorString K m n r i := by
  rw [← polynomialTensorStringMap_polynomialMonomial,
    map_polynomialAction_polynomialTensorStringMap, polynomialTensorStringMap_apply]

/-! ### The string basis -/

/-- The vectors of all the strings of `v_0, …, v_(min m n)` are linearly independent. -/
theorem linearIndependent_polynomialTensorString (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    LinearIndependent K fun a : Σ r : Fin (min m n + 1), Fin (m + n - 2 * r + 1) ↦
      polynomialTensorString K m n a.1 a.2 := by
  have P (r : Fin (min m n + 1)) := hasPrimitiveVectorWith_polynomialTensorHighest (R := K)
    (m := m) (n := n) (r := r) (by omega) (by omega)
  -- The highest weight vectors have distinct weights, so they are independent.
  have hv : LinearIndependent K fun r : Fin (min m n + 1) ↦ polynomialTensorHighest K m n r := by
    refine (LieModule.toEnd K (Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) _
      (polynomialOperator K 0 0 - polynomialOperator K 1 1)).eigenvectors_linearIndependent'
      (fun r : Fin (min m n + 1) ↦ ((m + n - 2 * r : ℕ) : K)) (fun r s hrs ↦ ?_) _
      fun r ↦ ⟨?_, (P r).ne_zero⟩
    · have := Nat.cast_injective hrs
      omega
    · rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
      exact (P r).lie_h
  have h := linearIndependent_sigma_pow_toEnd_f P hv
  rw [← tensorPolynomialOperator_eq_toEnd] at h
  have hc (a : Σ r : Fin (min m n + 1), Fin (m + n - 2 * r + 1)) :
      ((m + n - 2 * a.1).descFactorial a.2 : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp a.2.isLt)).ne'
  have h := h.smul_of_isRightRegular fun a ↦ (IsRegular.of_ne_zero (inv_ne_zero (hc a))).right
  convert h using 2 with a
  rw [Pi.smul_apply', polynomialTensorString_def]

/-- For `r ≤ min m n` the string map is injective on the forms of degree `m + n - 2 r`. -/
theorem injOn_polynomialTensorStringMap (hm : r ≤ m) (hn : r ≤ n) :
    Set.InjOn (polynomialTensorStringMap K m n r)
      (homogeneousSubmodule (Fin 2) K (m + n - 2 * r)) := by
  have h := (linearIndependent_polynomialTensorString K m n).comp
    (Sigma.mk (⟨r, by omega⟩ : Fin (min m n + 1))) sigma_mk_injective
  refine LinearMap.injOn_of_disjoint_ker subset_rfl (Submodule.disjoint_def.mpr fun p hp hp0 ↦ ?_)
  rw [LinearMap.mem_ker, polynomialTensorStringMap_apply, ← Fin.sum_univ_eq_sum_range fun k ↦
    p.coeff (Finsupp.single 0 (m + n - 2 * r - k) + Finsupp.single 1 k) •
      polynomialTensorString K m n r k] at hp0
  have hc := Fintype.linearIndependent_iff.mp h _ hp0
  rw [← sum_coeff_smul_polynomialMonomial ((mem_homogeneousSubmodule _ _).mp hp)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [show p.coeff (Finsupp.single 0 (m + n - 2 * r - k) + Finsupp.single 1 k) = 0 from
    hc ⟨k, Finset.mem_range.mp hk⟩, zero_smul]

/-- **The normalized string basis** of the tensor product of the binary forms of degrees `m` and
`n`: its vectors are those of the strings of the highest weight vectors `v_0, …, v_(min m n)`. -/
noncomputable def polynomialTensorStringBasis (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    Module.Basis (Σ r : Fin (min m n + 1), Fin (m + n - 2 * r + 1)) K
      (homogeneousSubmodule (Fin 2) K m ⊗[K] homogeneousSubmodule (Fin 2) K n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun a ↦ (LinearMap.mem_range.mp (polynomialTensorString_mem_range (m := m) (n := n)
      (r := a.1) (k := a.2))).choose)
    (.of_comp (TensorProduct.map (homogeneousSubmodule (Fin 2) K m).subtype
      (homogeneousSubmodule (Fin 2) K n).subtype) <| by
        convert linearIndependent_polynomialTensorString K m n using 2 with a
        exact (LinearMap.mem_range.mp (polynomialTensorString_mem_range (m := m) (n := n)
          (r := a.1) (k := a.2))).choose_spec)
    (by
      have h := Finset.sum_range_min_add_one_sub_two_mul m n
      rw [← Fin.sum_univ_eq_sum_range fun r ↦ m + n - 2 * r + 1] at h
      simp [Module.finrank_tensorProduct, h])

/-- The vectors of the string basis are the vectors of the normalized strings. -/
@[simp]
theorem map_subtype_polynomialTensorStringBasis
    (a : Σ r : Fin (min m n + 1), Fin (m + n - 2 * r + 1)) :
    TensorProduct.map (homogeneousSubmodule (Fin 2) K m).subtype
        (homogeneousSubmodule (Fin 2) K n).subtype (polynomialTensorStringBasis K m n a) =
      polynomialTensorString K m n a.1 a.2 := by
  rw [polynomialTensorStringBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (LinearMap.mem_range.mp (polynomialTensorString_mem_range (m := m) (n := n) (r := a.1)
    (k := a.2))).choose_spec

end CharZero

end TauCeti
