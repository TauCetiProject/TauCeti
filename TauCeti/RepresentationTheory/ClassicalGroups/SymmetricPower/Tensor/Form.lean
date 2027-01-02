/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Form
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Tensor.String
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Orthogonality of the strings in tensor products of binary forms

Over `𝕜 = ℝ` or `ℂ`, the forms of degree `d` carry the invariant Hermitian form
`TauCeti.polynomialForm d`. The tensor product of the forms of degree `m` with those of degree `n`
carries the tensor product `(polynomialForm m).sesqTmul (polynomialForm n)` of the two Hermitian
forms. In two variables, with `e_i^d = x ^ (d - i) * y ^ i`, the tensors `e_i^m ⊗ e_j^n` are
orthogonal for it, with squared norms `1 / (choose m i * choose n j)`.

The adjoint of the substitution by a matrix `g` in both factors is the substitution by `gᴴ`, so the
form is invariant under unitary matrices, and the adjoint of the lowering operator `y ∂_x` is the
raising operator `x ∂_y`. Hence two lowered highest weight vectors `(y ∂_x)ᵏ v_r` and
`(y ∂_x)ˡ v_s` are orthogonal unless `k = l` and `r = s`: moving the operators across the form
raises one of the vectors past the top of its string, or leaves a multiple of `⟨v_r, v_s⟩`, which
is zero for `r ≠ s`. So the strings `TauCeti.polynomialTensorString` are an orthogonal basis of
the tensor product, and their Gram matrix is explicit: for `r ≤ min m n` and `k ≤ N = m + n - 2 r`,
the `k`-th vector of the string of `v_r` has squared norm

`r! (m - r)! (n - r)! (m + n - r + 1)! / (m! n! (N + 1)! choose N k)`.

Up to the factor for `k = 0` this is `1 / choose N k`, the squared norm of the binary monomial
`e_k^N` to which the vector corresponds under the map `TauCeti.polynomialTensorStringMap`.

## Main results

* `TauCeti.sesqTmul_polynomialForm_map_polynomialAction_left`: contravariance, and
  `TauCeti.sesqTmul_polynomialForm_map_polynomialAction_map_polynomialAction`: unitary invariance.
* `TauCeti.sesqTmul_polynomialForm_tensorPolynomialOperator_left`: the actions of `X a ∂_b` and
  `X b ∂_a` on the tensor product are adjoint, and so are their powers
  (`TauCeti.sesqTmul_polynomialForm_pow_tensorPolynomialOperator_left`).
* `TauCeti.sesqTmul_polynomialForm_self_pos`: the form is positive definite on the tensor product
  of the forms of degrees `m` and `n`.
* `TauCeti.sesqTmul_polynomialForm_polynomialTensorHighest`: the highest weight vectors are
  orthogonal, with their norms.
* `TauCeti.sesqTmul_polynomialForm_pow_tensorPolynomialOperator_polynomialTensorHighest`: the
  lowered highest weight vectors are orthogonal, with their norms.
* `TauCeti.sesqTmul_polynomialForm_polynomialTensorString`: the Gram matrix of the normalized
  strings, and `TauCeti.sesqTmul_polynomialForm_polynomialTensorStringBasis`: the Gram matrix of the
  string basis.

## References

* P. Etingof, *Lie Groups and Lie Algebras*, arXiv:2201.09397v5, §11.4, pp. 62–65: the
  representations of `SL₂` on binary forms and the decomposition of their tensor products.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct ComplexOrder

namespace TauCeti

section Form

variable {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ] [RCLike 𝕜] {m n : ℕ}

/-- **Contravariance on the tensor product**: the adjoint of the substitution of standard vectors
by a matrix `g` in both factors is the substitution by its conjugate transpose `gᴴ`. -/
theorem sesqTmul_polynomialForm_map_polynomialAction_left (g : Matrix σ σ 𝕜)
    (x y : MvPolynomial σ 𝕜 ⊗[𝕜] MvPolynomial σ 𝕜) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        (Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g) x) y =
      (polynomialForm m).sesqTmul (polynomialForm n) x
        (Algebra.TensorProduct.map (polynomialAction gᴴ) (polynomialAction gᴴ) y) := by
  have h (g : Matrix σ σ 𝕜) (z : MvPolynomial σ 𝕜 ⊗[𝕜] MvPolynomial σ 𝕜) :
      Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g) z =
        TensorProduct.map (polynomialAction g).toLinearMap (polynomialAction g).toLinearMap z := by
    rw [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
      TensorProduct.AlgebraTensorModule.map_eq]
  rw [h, h]
  exact LinearMap.sesqTmul_map_left (f := (polynomialAction g).toLinearMap)
    (f' := (polynomialAction gᴴ).toLinearMap) (g := (polynomialAction g).toLinearMap)
    (g' := (polynomialAction gᴴ).toLinearMap) (polynomialForm_polynomialAction_left g m)
    (polynomialForm_polynomialAction_left g n) x y

/-- **Unitary invariance on the tensor product**: substitution of standard vectors by a unitary
matrix in both factors preserves the tensor product of the invariant forms. -/
theorem sesqTmul_polynomialForm_map_polynomialAction_map_polynomialAction {g : Matrix σ σ 𝕜}
    (hg : g ∈ unitaryGroup σ 𝕜) (x y : MvPolynomial σ 𝕜 ⊗[𝕜] MvPolynomial σ 𝕜) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        (Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g) x)
        (Algebra.TensorProduct.map (polynomialAction g) (polynomialAction g) y) =
      (polynomialForm m).sesqTmul (polynomialForm n) x y := by
  rw [sesqTmul_polynomialForm_map_polynomialAction_left, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← polynomialAction_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp hg, polynomialAction_one, Algebra.TensorProduct.map_id,
    AlgHom.id_apply]

/-- **The adjoint of `X a ∂_b` on the tensor product is `X b ∂_a`.** -/
theorem sesqTmul_polynomialForm_tensorPolynomialOperator_left (a b : σ)
    (x y : MvPolynomial σ 𝕜 ⊗[𝕜] MvPolynomial σ 𝕜) :
    (polynomialForm m).sesqTmul (polynomialForm n) (tensorPolynomialOperator 𝕜 a b x) y =
      (polynomialForm m).sesqTmul (polynomialForm n) x (tensorPolynomialOperator 𝕜 b a y) := by
  have h (d : ℕ) := polynomialForm_polynomialOperator_left (𝕜 := 𝕜) a b d
  simp only [tensorPolynomialOperator_def, LinearMap.rTensor_def, LinearMap.lTensor_def,
    LinearMap.add_apply, map_add]
  rw [LinearMap.sesqTmul_map_left (h₂ := polynomialForm n)
      (f' := (polynomialOperator 𝕜 b a).toLinearMap) (g' := .id) (h m)
      fun _ _ ↦ by simp only [LinearMap.id_apply],
    LinearMap.sesqTmul_map_left (h₁ := polynomialForm m) (f' := .id)
      (g' := (polynomialOperator 𝕜 b a).toLinearMap)
      (fun _ _ ↦ by simp only [LinearMap.id_apply]) (h n)]

/-- **The adjoint of `(X a ∂_b) ^ k` on the tensor product is `(X b ∂_a) ^ k`.** -/
theorem sesqTmul_polynomialForm_pow_tensorPolynomialOperator_left (a b : σ) (k : ℕ)
    (x y : MvPolynomial σ 𝕜 ⊗[𝕜] MvPolynomial σ 𝕜) :
    (polynomialForm m).sesqTmul (polynomialForm n) ((tensorPolynomialOperator 𝕜 a b ^ k) x) y =
      (polynomialForm m).sesqTmul (polynomialForm n) x
        ((tensorPolynomialOperator 𝕜 b a ^ k) y) := by
  simpa using LinearMap.apply_aeval_apply_eq_apply_aeval_map _
    (sesqTmul_polynomialForm_tensorPolynomialOperator_left a b) (Polynomial.X ^ k) x y

/-- The tensor product of the invariant forms is positive definite on the tensor product of the
forms of degree `m` with those of degree `n`. -/
theorem sesqTmul_polynomialForm_self_pos
    {x : homogeneousSubmodule σ 𝕜 m ⊗[𝕜] homogeneousSubmodule σ 𝕜 n} (hx : x ≠ 0) :
    0 < (polynomialForm m).sesqTmul (polynomialForm n)
      (TensorProduct.map (homogeneousSubmodule σ 𝕜 m).subtype
        (homogeneousSubmodule σ 𝕜 n).subtype x)
      (TensorProduct.map (homogeneousSubmodule σ 𝕜 m).subtype
        (homogeneousSubmodule σ 𝕜 n).subtype x) := by
  have hpos (d : ℕ) (p : homogeneousSubmodule σ 𝕜 d) (hp : p ≠ 0) :
      0 < (polynomialForm d).domRestrict₁₂ (homogeneousSubmodule σ 𝕜 d)
        (homogeneousSubmodule σ 𝕜 d) p p := by
    rw [LinearMap.domRestrict₁₂_apply]
    exact polynomialForm_self_pos ((mem_homogeneousSubmodule _ _).mp p.property) (by simpa using hp)
  have h := apply_self_pos_of_apply_tmul_tmul
    (H := (((polynomialForm m).sesqTmul (polynomialForm n)).comp (TensorProduct.map
      (homogeneousSubmodule σ 𝕜 m).subtype (homogeneousSubmodule σ 𝕜 n).subtype)).compl₂
        (TensorProduct.map (homogeneousSubmodule σ 𝕜 m).subtype
          (homogeneousSubmodule σ 𝕜 n).subtype))
    (fun p q p' q' ↦ by simp [LinearMap.domRestrict₁₂_apply])
    ((isSymm_polynomialForm m).domRestrict _) ((isSymm_polynomialForm n).domRestrict _)
    (hpos m) (hpos n) hx
  rwa [LinearMap.compl₂_apply, LinearMap.comp_apply] at h

end Form

section String

variable {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}

/-- **Orthogonality and norms of the highest weight vectors**: for the invariant Hermitian form on
the tensor product of the binary forms of degrees `m` and `n`, the vectors `v_r` are orthogonal
and, for `r ≤ min m n`, the squared norm of `v_r` is
`r! (m - r)! (n - r)! (m + n - r + 1)! / (m! n! (m + n - 2 r + 1)!)`. -/
theorem sesqTmul_polynomialForm_polynomialTensorHighest (hm : r ≤ m) (hn : r ≤ n) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        (polynomialTensorHighest 𝕜 m n r) (polynomialTensorHighest 𝕜 m n s) =
      if r = s then
        ((r.factorial : 𝕜) * (m - r).factorial * (n - r).factorial * (m + n - r + 1).factorial) /
          (m.factorial * n.factorial * (m + n - 2 * r + 1).factorial)
      else 0 := by
  by_cases hs : s ≤ m ∧ s ≤ n
  swap
  · rw [polynomialTensorHighest_of_not_le hs, map_zero, ite_eq_right]
    rintro rfl
    exact hs ⟨hm, hn⟩
  rw [polynomialTensorHighest_eq_sum hm hn, polynomialTensorHighest_eq_sum hs.1 hs.2]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
    LinearMap.sesqTmul_tmul_tmul, polynomialForm_polynomialMonomial]
  -- Two monomials `e_j^m ⊗ e_(r-j)^n` and `e_i^m ⊗ e_(s-i)^n` pair to zero unless `i = j` and
  -- `r = s`.
  split_ifs with hrs
  · subst hrs
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := Nat.sum_antidiagonal_choose_sq_div_choose_mul_choose 𝕜 a b r
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    rw [show a + r - r = a by omega, show b + r - r = b by omega,
      show a + r + (b + r) - r + 1 = a + b + r + 1 by omega,
      show a + r + (b + r) - 2 * r + 1 = a + b + 1 by omega, ← h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)) fun i _ hij ↦ by
      simp [hij]]
    have key : (-1 : 𝕜) ^ j * r.choose j * ((-1) ^ j * r.choose j *
        (((a + r).choose j : 𝕜)⁻¹ * ((b + r).choose (r - j) : 𝕜)⁻¹)) =
        (r.choose j) ^ 2 / ((a + r).choose j * (b + r).choose (r - j)) := by
      rw [div_eq_mul_inv, mul_inv]
      linear_combination (r.choose j : 𝕜) ^ 2 *
        (((a + r).choose j : 𝕜)⁻¹ * ((b + r).choose (r - j) : 𝕜)⁻¹) *
          neg_one_pow_mul_neg_one_pow (α := 𝕜) j
    simpa [show j ≤ a + r by omega, show r ≤ b + r + j by omega] using key
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.sum_eq_zero, smul_zero]
    intro i hi
    have hj := Finset.mem_range.mp hj
    have hi := Finset.mem_range.mp hi
    by_cases hij : i = j
    · simp [hij, show r - j ≠ s - j by omega]
    · simp [hij]

/-- **Orthogonality and norms of the lowered highest weight vectors**: with `N = m + n - 2 r`, the
vectors `(y ∂_x)ᵏ v_r` are orthogonal, also when their weights agree, and the squared norm of
`(y ∂_x)ᵏ v_r` is `k! N (N - 1) ⋯ (N - k + 1)` times that of `v_r`. -/
theorem sesqTmul_polynomialForm_pow_tensorPolynomialOperator_polynomialTensorHighest (k l : ℕ) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        ((tensorPolynomialOperator 𝕜 1 0 ^ k) (polynomialTensorHighest 𝕜 m n r))
        ((tensorPolynomialOperator 𝕜 1 0 ^ l) (polynomialTensorHighest 𝕜 m n s)) =
      if r = s ∧ k = l then
        ((k.factorial : 𝕜) * (m + n - 2 * r).descFactorial k) *
          (polynomialForm m).sesqTmul (polynomialForm n)
            (polynomialTensorHighest 𝕜 m n r) (polynomialTensorHighest 𝕜 m n r)
      else 0 := by
  -- Raising a vector lowered fewer than `k` times by `(x ∂_y)ᵏ` gives zero.
  have hzero {p q i j : ℕ} (hp : p ≤ m ∧ p ≤ n) (hij : i < j) :
      (polynomialForm m).sesqTmul (polynomialForm n)
        ((tensorPolynomialOperator 𝕜 1 0 ^ j) (polynomialTensorHighest 𝕜 m n q))
        ((tensorPolynomialOperator 𝕜 1 0 ^ i) (polynomialTensorHighest 𝕜 m n p)) = 0 := by
    have h := pow_toEnd_e_pow_toEnd_f_eq_zero
      (hasPrimitiveVectorWith_polynomialTensorHighest (R := 𝕜) hp.1 hp.2) hij
    rw [← tensorPolynomialOperator_eq_toEnd, ← tensorPolynomialOperator_eq_toEnd] at h
    rw [sesqTmul_polynomialForm_pow_tensorPolynomialOperator_left, h, map_zero]
  by_cases hr : r ≤ m ∧ r ≤ n
  swap
  · simp [polynomialTensorHighest_of_not_le hr]
  by_cases hs : s ≤ m ∧ s ≤ n
  swap
  · rw [polynomialTensorHighest_of_not_le hs, map_zero, map_zero, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hs hr
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · rw [← ((isSymm_polynomialForm m).sesqTmul (isSymm_polynomialForm n)).eq, hzero hr hkl,
      map_zero, ite_eq_right fun h ↦ hkl.ne h.2]
  · have h := pow_toEnd_e_pow_toEnd_f_self_descFactorial
      (hasPrimitiveVectorWith_polynomialTensorHighest (R := 𝕜) hs.1 hs.2) k
    rw [← tensorPolynomialOperator_eq_toEnd, ← tensorPolynomialOperator_eq_toEnd] at h
    rw [sesqTmul_polynomialForm_pow_tensorPolynomialOperator_left, h, map_nsmul, nsmul_eq_mul,
      Nat.cast_mul]
    by_cases hrs : r = s
    · simp [hrs]
    · simp [hrs, sesqTmul_polynomialForm_polynomialTensorHighest hr.1 hr.2]
  · rw [hzero hs hkl, ite_eq_right fun h ↦ hkl.ne' h.2]

/-- **The Gram matrix of the normalized strings is diagonal**: for `r ≤ min m n`, with
`N = m + n - 2 r`, the squared norm of the `k`-th vector of the string of `v_r` is
`r! (m - r)! (n - r)! (m + n - r + 1)! / (m! n! (N + 1)! (N choose k))`, and the vectors of all
strings are orthogonal. -/
theorem sesqTmul_polynomialForm_polynomialTensorString (hm : r ≤ m) (hn : r ≤ n) (k l : ℕ) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        (polynomialTensorString 𝕜 m n r k) (polynomialTensorString 𝕜 m n s l) =
      if r = s ∧ k = l then
        ((r.factorial : 𝕜) * (m - r).factorial * (n - r).factorial * (m + n - r + 1).factorial) /
          (m.factorial * n.factorial * (m + n - 2 * r + 1).factorial *
            (m + n - 2 * r).choose k)
      else 0 := by
  rw [polynomialTensorString_def, polynomialTensorString_def, map_smul, map_smulₛₗ,
    LinearMap.smul_apply,
    sesqTmul_polynomialForm_pow_tensorPolynomialOperator_polynomialTensorHighest,
    sesqTmul_polynomialForm_polynomialTensorHighest hm hn, ite_eq_left rfl]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hk : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    rcases eq_or_ne ((m + n - 2 * r).choose k : 𝕜) 0 with h0 | h0
    · simp [h0]
    · rw [Nat.cast_mul, map_inv₀, map_mul, map_natCast, map_natCast, smul_eq_mul, smul_eq_mul]
      field_simp
  · rw [smul_zero, smul_zero]

/-- **The Gram matrix of the normalized string basis.** The basis is orthogonal, and the squared
norm of its vector of index `(r, k)` is
`r! (m - r)! (n - r)! (m + n - r + 1)! / (m! n! (N + 1)! (N choose k))`, with `N = m + n - 2 r`. -/
theorem sesqTmul_polynomialForm_polynomialTensorStringBasis
    (a b : Σ r : Fin (min m n + 1), Fin (m + n - 2 * r + 1)) :
    (polynomialForm m).sesqTmul (polynomialForm n)
        (TensorProduct.map (homogeneousSubmodule (Fin 2) 𝕜 m).subtype
          (homogeneousSubmodule (Fin 2) 𝕜 n).subtype (polynomialTensorStringBasis 𝕜 m n a))
        (TensorProduct.map (homogeneousSubmodule (Fin 2) 𝕜 m).subtype
          (homogeneousSubmodule (Fin 2) 𝕜 n).subtype (polynomialTensorStringBasis 𝕜 m n b)) =
      if a = b then
        (((a.1 : ℕ).factorial : 𝕜) * (m - a.1).factorial * (n - a.1).factorial *
            (m + n - a.1 + 1).factorial) /
          (m.factorial * n.factorial * (m + n - 2 * a.1 + 1).factorial *
            (m + n - 2 * a.1).choose a.2)
      else 0 := by
  have hab : a = b ↔ (a.1 : ℕ) = b.1 ∧ (a.2 : ℕ) = b.2 := by
    obtain ⟨r, k⟩ := a
    obtain ⟨s, l⟩ := b
    refine ⟨by rintro ⟨⟩; exact ⟨rfl, rfl⟩, fun ⟨hrs, hkl⟩ ↦ ?_⟩
    obtain rfl := Fin.ext hrs
    obtain rfl := Fin.ext hkl
    rfl
  rw [map_subtype_polynomialTensorStringBasis, map_subtype_polynomialTensorStringBasis,
    sesqTmul_polynomialForm_polynomialTensorString (by omega) (by omega)]
  simp only [hab]

end String

end TauCeti
