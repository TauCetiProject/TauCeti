/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.LinearAlgebra.Matrix.ScalarMulMul
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Scalar compression of C⋆-matrices

This file defines scalar compression `CStarMatrix.compress` of a matrix over a non-unital
C⋆-algebra by families of scalar vectors, and proves its norm, positivity, and unitary-conjugation
properties.

## Main declarations

* `WithCStarModule.norm_equiv_symm_pi_smul`: the vector `(vᵢ a)ᵢ` of the Hilbert `A`-module `Aᵐ`
  has norm `‖v‖ ‖a‖`.
* `WithCStarModule.norm_sq_eq_sum`: `‖v‖ ^ 2 = ∑ i, ‖vᵢ‖ ^ 2` for `v` in the Hilbert space `ℂᵐ`.
* `WithCStarModule.norm_equiv_symm_sum_smul_le`: multiplying by pairwise orthogonal scalar columns
  of norm at most `1` is a contraction `Aⁿ → Aᵐ` of Hilbert `A`-modules.
* `CStarMatrix.norm_sum_smul_le`: compressing `x ∈ M_{m,n}(A)` by scalar vectors `v`, `w` gives
  `‖∑ i j, (vᵢ wⱼ*) xᵢⱼ‖ ≤ ‖v‖ ‖x‖ ‖w‖`. The proof tests `x` against the vectors `(vᵢ a)ᵢ` and
  `(wⱼ b)ⱼ` of `Aᵐ` and `Aⁿ`, which bounds `‖a z b*‖` for the compression `z`, and takes `a = z*`,
  `b = z* z`; no unit is needed.
* `CStarMatrix.compress`, `CStarMatrix.norm_compress_le`: compressing `x ∈ M_{m,n}(A)` by pairwise
  orthogonal scalar vectors of norm at most `1` does not increase norms. The compression is the
  two-sided product `e x f⋆` of `Matrix.scalarMulMul`.
* `CStarMatrix.compress_self_nonneg`: compressing a positive matrix by the same scalar vectors on
  both sides gives a positive matrix, `0 ≤ e x e⋆`.
* `CStarMatrix.star_compress_one_mul_self`, `CStarMatrix.compress_one_mul_star_self`: for
  `z = R u⋆ = compress 1 u R` with `R ∈ M_n(A)` and `u ∈ M_n(ℂ)`, `z⋆z = u (R⋆R) u⋆`, and
  `zz⋆ = RR⋆` when `u⋆u = 1`.
-/

public section

open Matrix

namespace CStarMatrix

section Compression

open WithCStarModule CStarModule
open scoped InnerProductSpace ComplexOrder

variable {m n A : Type*} [Fintype m] [Fintype n] [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A]

/-- The vector `(v i • a)ᵢ` of the Hilbert `A`-module `Aᵐ` has norm `‖v‖ ‖a‖`, for a vector `v`
of the Hilbert space `ℂᵐ` and `a ∈ A`. -/
theorem _root_.WithCStarModule.norm_equiv_symm_pi_smul (v : C⋆ᵐᵒᵈ(ℂ, m → ℂ)) (a : A) :
    ‖(equiv A (m → A)).symm fun i => v i • a‖ = ‖v‖ * ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq A, norm_sq_eq ℂ,
    pi_inner, pi_inner]
  simp only [equiv_symm_pi_apply, inner_def, smul_mul_smul_comm, star_smul, ← Finset.sum_smul,
    norm_smul, CStarRing.norm_self_mul_star, sq]

/-- For a vector `v` of the Hilbert space `ℂᵐ`, `‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2`. -/
theorem _root_.WithCStarModule.norm_sq_eq_sum (v : C⋆ᵐᵒᵈ(ℂ, m → ℂ)) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [pi_norm_sq]
  simp only [inner_def, RCLike.star_def, RCLike.mul_conj]
  norm_cast
  exact Real.norm_of_nonneg (by positivity)

/-- The vector `(∑ t, e t i • a t)ᵢ` of the Hilbert `A`-module `Aᵐ`, for pairwise orthogonal
scalar vectors `e t ∈ ℂᵐ` of norm at most `1`, has norm at most `‖a‖`: the map `a ↦ (∑ t, e t i •
a t)ᵢ` is a contraction `Aⁿ → Aᵐ`. -/
theorem _root_.WithCStarModule.norm_equiv_symm_sum_smul_le {e : n → m → ℂ}
    (he : ∀ t t', t ≠ t' → ∑ i, e t i * star (e t' i) = 0) (he₁ : ∀ t, ∑ i, ‖e t i‖ ^ 2 ≤ 1)
    (a : C⋆ᵐᵒᵈ(A, n → A)) :
    ‖(equiv A (m → A)).symm fun i => ∑ t, e t i • a t‖ ≤ ‖a‖ := by
  have key : ∑ i, (∑ t, e t i • a t) * star (∑ t, e t i • a t) =
      ∑ t, (∑ i, ‖e t i‖ ^ 2) • (a t * star (a t)) := by
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single t]
    · rw [← Finset.sum_smul, ← Complex.coe_smul]
      congr 1
      push_cast
      exact Finset.sum_congr rfl fun i _ => by simp [RCLike.star_def, RCLike.mul_conj]
    · exact fun t' _ h => by rw [← Finset.sum_smul, he t' t h, zero_smul]
    · simp
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pi_norm_sq, pi_norm_sq]
  simp only [equiv_symm_pi_apply, inner_def]
  rw [key]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (Finset.sum_le_sum fun t _ => smul_le_of_le_one_left (mul_star_self_nonneg _) (he₁ t))
    (Finset.sum_nonneg fun t _ => smul_nonneg (by positivity) (mul_star_self_nonneg _))

/-- Compressing a matrix over a C⋆-algebra by scalar vectors does not increase norms:
`‖∑ i j, (vᵢ wⱼ*) xᵢⱼ‖ ≤ ‖v‖ ‖x‖ ‖w‖`. -/
theorem norm_sum_smul_le (x : CStarMatrix m n A) (v : C⋆ᵐᵒᵈ(ℂ, m → ℂ))
    (w : C⋆ᵐᵒᵈ(ℂ, n → ℂ)) :
    ‖∑ i, ∑ j, (v i * star (w j)) • x i j‖ ≤ ‖v‖ * ‖x‖ * ‖w‖ := by
  set z := ∑ i, ∑ j, (v i * star (w j)) • x i j
  set K := ‖v‖ * ‖x‖ * ‖w‖
  have key (a b : A) : ‖a * z * star b‖ ≤ K * (‖a‖ * ‖b‖) := by
    let V : C⋆ᵐᵒᵈ(A, m → A) := (equiv A (m → A)).symm fun i => v i • a
    let W : C⋆ᵐᵒᵈ(A, n → A) := (equiv A (n → A)).symm fun j => w j • b
    have hz : ⟪W, toCLM x V⟫_A = a * z * star b := by
      simp only [pi_inner, toCLM_apply_eq_sum, equiv_symm_pi_apply, inner_def, V, W, z,
        Finset.sum_mul, Finset.mul_sum, star_smul, smul_mul_assoc, mul_smul_comm,
        Finset.smul_sum, smul_smul, mul_comm (star (w _))]
      exact Finset.sum_comm
    rw [← hz]
    calc ‖⟪W, toCLM x V⟫_A‖ ≤ ‖W‖ * ‖toCLM x V‖ := norm_inner_le _
      _ ≤ ‖W‖ * (‖x‖ * ‖V‖) := by gcongr; exact (toCLM x).le_opNorm V
      _ = K * (‖a‖ * ‖b‖) := by
        rw [norm_equiv_symm_pi_smul, norm_equiv_symm_pi_smul]; simp only [K]; ring
  have hs : star (star z * z) = star z * z := by simp
  have h := key (star z) (star z * z)
  have e : ‖star z * z * (star z * z)‖ = ‖star z * z‖ * ‖star z * z‖ := by
    nth_rw 1 [← hs]
    exact CStarRing.norm_star_mul_self (x := star z * z)
  rw [hs, ← mul_assoc, mul_assoc (star z * z), norm_star, e, CStarRing.norm_star_mul_self] at h
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have h3 : 0 < ‖z‖ * (‖z‖ * ‖z‖) := by positivity
  nlinarith

/-- The compression `[∑ k l, (e t k * star (f t' l)) • x k l]_{t t'}` of `x ∈ M_{m,n}(A)` to
`M_{ι,ι'}(A)` by the scalar vectors `e t ∈ ℂᵐ` and `f t' ∈ ℂⁿ`: the two-sided product
`e x f⋆` of `Matrix.scalarMulMul`. -/
def compress {ι ι' : Type*} (e : ι → m → ℂ) (f : ι' → n → ℂ) (x : CStarMatrix m n A) :
    CStarMatrix ι ι' A :=
  ofMatrix (scalarMulMul (Matrix.of e) (ofMatrix.symm x) (Matrix.of f)ᴴ)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp]
theorem compress_apply {ι ι' : Type*} (e : ι → m → ℂ) (f : ι' → n → ℂ) (x : CStarMatrix m n A)
    (t : ι) (t' : ι') : compress e f x t t' = ∑ k, ∑ l, (e t k * star (f t' l)) • x k l := by
  simp [compress]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Compressing by the standard basis on the left multiplies by `f⋆` on the right:
`compress 1 f x = x f⋆`. -/
theorem compress_one_apply [DecidableEq m] {ι' : Type*} (f : ι' → n → ℂ) (x : CStarMatrix m n A)
    (k : m) (t' : ι') : compress (1 : CStarMatrix m m ℂ) f x k t' = ∑ l, star (f t' l) • x k l := by
  simp [compress_apply (1 : CStarMatrix m m ℂ) f, one_apply, ite_smul]

omit [PartialOrder A] [StarOrderedRing A] in
/-- For `R ∈ M_n(A)` and `u ∈ M_n(ℂ)`, the product `z = R u⋆ = compress 1 u R` satisfies
`z⋆z = u (R⋆R) u⋆ = compress u u (R⋆R)`. -/
theorem star_compress_one_mul_self [DecidableEq n] (u : CStarMatrix n n ℂ)
    (R : CStarMatrix n n A) :
    star (compress (1 : CStarMatrix n n ℂ) u R) * compress (1 : CStarMatrix n n ℂ) u R =
      compress u u (star R * R) := by
  ext t t'
  simp only [mul_apply, star_apply, compress_one_apply u, compress_apply u u, star_sum, star_smul,
    star_star, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum]
  -- Reorder `∑ k, ∑ l, ∑ j` to `∑ j, ∑ l, ∑ k`.
  exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

omit [PartialOrder A] [StarOrderedRing A] in
/-- For `R ∈ M_n(A)` and `u ∈ M_n(ℂ)` with `u⋆u = 1`, the product `z = R u⋆ = compress 1 u R`
satisfies `zz⋆ = RR⋆`. -/
theorem compress_one_mul_star_self [DecidableEq n] {u : CStarMatrix n n ℂ} (hu : star u * u = 1)
    (R : CStarMatrix n n A) :
    compress (1 : CStarMatrix n n ℂ) u R * star (compress (1 : CStarMatrix n n ℂ) u R) =
      R * star R := by
  have h (k l : n) : ∑ t, star (u t k) * u t l = if k = l then 1 else 0 := by
    simpa [mul_apply, star_apply, one_apply] using CStarMatrix.ext_iff.mpr hu k l
  ext i j
  simp only [mul_apply, star_apply, compress_one_apply u, star_sum, star_smul, star_star,
    Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  -- Reorder `∑ t, ∑ k, ∑ l` to `∑ l, ∑ k, ∑ t` and use `u⋆u = 1`.
  rw [← Finset.sum_comm_cycle]
  simp_rw [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **Compression preserves positivity**: `0 ≤ x` gives `0 ≤ compress e e x` for any scalar
vectors `e t ∈ ℂⁿ`, i.e. `0 ≤ e x e⋆`. -/
theorem compress_self_nonneg {ι : Type*} [Fintype ι] (e : ι → n → ℂ) {x : CStarMatrix n n A}
    (hx : 0 ≤ x) : 0 ≤ compress e e x := by
  refine nonneg_iff_forall_sum_nonneg.mpr fun y => ?_
  -- The quadratic form at `y` is that of `x` at `w l = ∑ t, star (e t l) • y t`.
  convert nonneg_iff_forall_sum_nonneg.mp hx fun l => ∑ t, star (e t l) • y t using 1
  simp only [compress_apply, star_sum, star_smul, star_star, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  -- reindex `(t, t', k, l) ↦ (k, l, t', t)`
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1), fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by
    dsimp only [Equiv.coe_fn_mk]
    rw [mul_comm (e _ _)]

omit [PartialOrder A] [StarOrderedRing A] in
/-- The scalar matrix whose rows are pairwise orthogonal vectors of norm at most `1` has norm at
most `1`: its product with its conjugate transpose is diagonal with entries at most `1`. -/
private theorem norm_ofMatrix_of_le_one {ι : Type*} [Fintype ι] {e : ι → m → ℂ}
    (he : ∀ t t', t ≠ t' → ∑ k, e t k * star (e t' k) = 0) (he₁ : ∀ t, ∑ k, ‖e t k‖ ^ 2 ≤ 1) :
    ‖ofMatrix (Matrix.of e)‖ ≤ 1 := by
  classical
  have h : (ofMatrix (Matrix.of e)).conjTranspose.conjTranspose *
      (ofMatrix (Matrix.of e)).conjTranspose =
      ofMatrix (diagonal fun t ↦ ((∑ k, ‖e t k‖ ^ 2 : ℝ) : ℂ)) := by
    ext t t'
    rcases eq_or_ne t t' with rfl | htt'
    · simp [mul_apply, RCLike.mul_conj]
    · simpa [mul_apply, htt'] using he t t' htt'
  rw [← norm_conjTranspose, ← sq_le_one_iff₀ (norm_nonneg _), sq, ← norm_conjTranspose_mul_self, h,
    norm_ofMatrix_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact he₁ t

/-- Compressing a matrix over a C⋆-algebra by pairwise orthogonal scalar vectors of norm at most
`1` does not increase norms: `‖compress e f x‖ ≤ ‖x‖`. This is the case `‖e‖, ‖f⋆‖ ≤ 1` of
`CStarMatrix.norm_ofMatrix_scalarMulMul_le`. -/
theorem norm_compress_le {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → m → ℂ}
    {f : ι' → n → ℂ} (he : ∀ t t', t ≠ t' → ∑ k, e t k * star (e t' k) = 0)
    (he₁ : ∀ t, ∑ k, ‖e t k‖ ^ 2 ≤ 1) (hf : ∀ t t', t ≠ t' → ∑ l, f t l * star (f t' l) = 0)
    (hf₁ : ∀ t, ∑ l, ‖f t l‖ ^ 2 ≤ 1) (x : CStarMatrix m n A) : ‖compress e f x‖ ≤ ‖x‖ := by
  have h := norm_ofMatrix_scalarMulMul_le (Matrix.of e) (ofMatrix.symm x) (Matrix.of f)ᴴ
  rw [Equiv.apply_symm_apply] at h
  refine h.trans (norm_ofMatrix_mul_mul_norm_ofMatrix_le_of_le_one
    (norm_ofMatrix_of_le_one he he₁) ?_ (norm_nonneg x))
  rw [← Equiv.symm_apply_apply ofMatrix (Matrix.of f), ← ofMatrix_symm_conjTranspose,
    Equiv.apply_symm_apply, norm_conjTranspose]
  exact norm_ofMatrix_of_le_one hf hf₁

end Compression

end CStarMatrix
