/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
public import TauCeti.NumberTheory.Height.Local.Tuple

/-!
# Local heights of an invertible matrix

For `g ∈ GL_ι(F)` over a normed field `F`, let `Matrix.GeneralLinearGroup.entriesAndInv g` be the
tuple of the entries of `g` followed by the entries of `g⁻¹`. The local heights of this tuple are
submultiplicative (`Matrix.GeneralLinearGroup.supLocalHeight_entriesAndInv_mul_le`,
`Matrix.GeneralLinearGroup.euclideanLocalHeight_entriesAndInv_mul_le`), and they do not change when
`g` is replaced by `g⁻¹`. For a nonempty index type the lower bound `1` in the definition of the
local heights has no effect: the entries of `g` and `g⁻¹` have maximal absolute value at least `1`
over an ultrametric ring, and the sum of the squares of their absolute values is at least
`2 * card ι` over every normed field, since `g * g⁻¹ = 1`.

## Main results

* `Matrix.GeneralLinearGroup.supLocalHeight_entriesAndInv`,
  `Matrix.GeneralLinearGroup.euclideanLocalHeight_entriesAndInv`: in positive rank, the local
  heights are the largest absolute value of an entry of `g` or `g⁻¹`, and the square root of the sum
  of the squares of these absolute values.
* `Matrix.GeneralLinearGroup.sqrt_two_mul_card_le_euclideanLocalHeight`: the Euclidean local height
  is at least `√(2 * card ι)`, its value at the identity.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70.
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section SeminormedCommRing

variable {F : Type*} [SeminormedCommRing F]

theorem supLocalHeight_entriesAndInv_inv (g : GL ι F) :
    supLocalHeight g⁻¹.entriesAndInv = supLocalHeight g.entriesAndInv := by
  rw [entriesAndInv_inv, supLocalHeight_comp_equiv]

theorem euclideanLocalHeight_entriesAndInv_inv (g : GL ι F) :
    euclideanLocalHeight g⁻¹.entriesAndInv = euclideanLocalHeight g.entriesAndInv := by
  rw [entriesAndInv_inv, euclideanLocalHeight_comp_equiv]

/-- **The sup local height is submultiplicative** over an ultrametric ring. -/
theorem supLocalHeight_entriesAndInv_mul_le [IsUltrametricDist F] (g h : GL ι F) :
    supLocalHeight (g * h).entriesAndInv ≤
      supLocalHeight g.entriesAndInv * supLocalHeight h.entriesAndInv := by
  have hg := one_le_supLocalHeight g.entriesAndInv
  have hh := one_le_supLocalHeight h.entriesAndInv
  have hl (x : GL ι F) (i j : ι) : ‖(x : Matrix ι ι F) i j‖ ≤ supLocalHeight x.entriesAndInv :=
    (congrArg _ (x.entriesAndInv_inl (i, j))).ge.trans (norm_apply_le_supLocalHeight _ _)
  have hr (x : GL ι F) (i j : ι) : ‖(↑x⁻¹ : Matrix ι ι F) i j‖ ≤ supLocalHeight x.entriesAndInv :=
    (congrArg _ (x.entriesAndInv_inr (i, j))).ge.trans (norm_apply_le_supLocalHeight _ _)
  refine (supLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hg hh)).2 ?_
  rintro (p | p)
  · rw [entriesAndInv_inl, coe_mul, Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
      (norm_mul_le _ _).trans <| mul_le_mul (hl g _ _) (hl h _ _) (norm_nonneg _) (by positivity)
  · rw [entriesAndInv_inr, _root_.mul_inv_rev, coe_mul, Matrix.mul_apply,
      mul_comm (supLocalHeight g.entriesAndInv)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
      (norm_mul_le _ _).trans <| mul_le_mul (hr h _ _) (hr g _ _) (norm_nonneg _) (by positivity)

omit [DecidableEq ι] in
/-- The sum of the squares of the entries is submultiplicative, by the Cauchy–Schwarz inequality.
Mathlib's `Matrix.frobenius_norm_mul` needs an `RCLike` field. -/
private theorem sum_norm_sq_mul_le (M N : Matrix ι ι F) :
    ∑ p : ι × ι, ‖(M * N) p.1 p.2‖ ^ 2 ≤
      (∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2) * ∑ p : ι × ι, ‖N p.1 p.2‖ ^ 2 := by
  have h (p : ι × ι) : ‖(M * N) p.1 p.2‖ ^ 2 ≤
      (∑ k, ‖M p.1 k‖ ^ 2) * ∑ k, ‖N k p.2‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    gcongr
    rw [Matrix.mul_apply]
    exact norm_sum_le_of_le _ fun k _ ↦ norm_mul_le _ _
  refine (Finset.sum_le_sum fun p _ ↦ h p).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
    Finset.sum_mul_sum]

/-- **The Euclidean local height is submultiplicative.** -/
theorem euclideanLocalHeight_entriesAndInv_mul_le (g h : GL ι F) :
    euclideanLocalHeight (g * h).entriesAndInv ≤
      euclideanLocalHeight g.entriesAndInv * euclideanLocalHeight h.entriesAndInv := by
  refine (euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le
    (one_le_euclideanLocalHeight _) (one_le_euclideanLocalHeight _))).2 ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul (sum_norm_sq_le_euclideanLocalHeight_sq _)
    (sum_norm_sq_le_euclideanLocalHeight_sq _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_nonneg _))
  simp only [Fintype.sum_sum_type, entriesAndInv_inl, entriesAndInv_inr, _root_.mul_inv_rev,
    coe_mul]
  have h₁ := sum_norm_sq_mul_le (g : Matrix ι ι F) (h : Matrix ι ι F)
  have h₂ := sum_norm_sq_mul_le (↑h⁻¹ : Matrix ι ι F) (↑g⁻¹ : Matrix ι ι F)
  have hn (M : Matrix ι ι F) : 0 ≤ ∑ p : ι × ι, ‖M p.1 p.2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [mul_nonneg (hn g) (hn ↑h⁻¹), mul_nonneg (hn ↑g⁻¹) (hn h)]

variable [NormOneClass F]

/-- The sum of the squares of the absolute values of the entries of `g` and `g⁻¹` is at least twice
the size of the matrices, because `g * g⁻¹` has trace `card ι`. -/
theorem two_mul_card_le_sum_norm_sq_entriesAndInv (g : GL ι F) :
    2 * (Fintype.card ι : ℝ) ≤ ∑ s, ‖g.entriesAndInv s‖ ^ 2 := by
  have hdiag (i : ι) : (1 : ℝ) ≤ ∑ k, ‖(g : Matrix ι ι F) i k‖ * ‖(↑g⁻¹ : Matrix ι ι F) k i‖ := by
    have h1 : (∑ k, (g : Matrix ι ι F) i k * (↑g⁻¹ : Matrix ι ι F) k i) = 1 := by
      rw [← Matrix.mul_apply, ← coe_mul, mul_inv_cancel, coe_one, one_apply_eq]
    rw [← norm_one (α := F), ← h1]
    exact norm_sum_le_of_le _ fun k _ ↦ norm_mul_le _ _
  have hsum : (Fintype.card ι : ℝ) ≤
      ∑ p : ι × ι, ‖(g : Matrix ι ι F) p.1 p.2‖ * ‖(↑g⁻¹ : Matrix ι ι F) p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hdiag i
  have hswap : ∑ p : ι × ι, ‖(↑g⁻¹ : Matrix ι ι F) p.1 p.2‖ ^ 2 =
      ∑ p : ι × ι, ‖(↑g⁻¹ : Matrix ι ι F) p.2 p.1‖ ^ 2 :=
    ((Equiv.prodComm ι ι).sum_comp fun p ↦ ‖(↑g⁻¹ : Matrix ι ι F) p.1 p.2‖ ^ 2).symm
  simp only [Fintype.sum_sum_type, entriesAndInv_inl, entriesAndInv_inr]
  rw [hswap, ← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left hsum zero_le_two).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ by rw [← mul_assoc]; exact two_mul_le_add_sq _ _

/-- The Euclidean local height of an invertible matrix is at least `√(2 * card ι)`. -/
theorem sqrt_two_mul_card_le_euclideanLocalHeight (g : GL ι F) :
    √(2 * Fintype.card ι) ≤ euclideanLocalHeight g.entriesAndInv :=
  (Real.sqrt_le_sqrt g.two_mul_card_le_sum_norm_sq_entriesAndInv).trans
    (sqrt_sum_norm_sq_le_euclideanLocalHeight _)

/-- The sup local height of the identity matrix is `1`. -/
@[simp]
theorem supLocalHeight_entriesAndInv_one : supLocalHeight (1 : GL ι F).entriesAndInv = 1 := by
  refine supLocalHeight_eq_one_iff.2 ?_
  rintro (p | p) <;> obtain h | h := eq_or_ne p.1 p.2 <;> simp [h]

variable [Nonempty ι]

/-- In positive rank, the sup local height over an ultrametric ring is the largest absolute value
of an entry of `g` or `g⁻¹`. -/
theorem supLocalHeight_entriesAndInv [IsUltrametricDist F] (g : GL ι F) :
    supLocalHeight g.entriesAndInv = ‖g.entriesAndInv‖ := by
  refine supLocalHeight_eq_norm ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : (∑ k, (g : Matrix ι ι F) i k * (↑g⁻¹ : Matrix ι ι F) k i) = 1 := by
    rw [← Matrix.mul_apply, ← coe_mul, mul_inv_cancel, coe_one, one_apply_eq]
  have h2 : ‖∑ k, (g : Matrix ι ι F) i k * (↑g⁻¹ : Matrix ι ι F) k i‖ ≤ ‖g.entriesAndInv‖ ^ 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
    rw [sq]
    have hl := norm_le_pi_norm g.entriesAndInv (.inl (i, k))
    have hr := norm_le_pi_norm g.entriesAndInv (.inr (k, i))
    rw [entriesAndInv_inl] at hl
    rw [entriesAndInv_inr] at hr
    exact (norm_mul_le _ _).trans <| mul_le_mul hl hr (norm_nonneg _) (norm_nonneg _)
  rw [h1, norm_one] at h2
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 h2

/-- In positive rank, the Euclidean local height is the square root of the sum of the squares of
the absolute values of the entries of `g` and `g⁻¹`. -/
theorem euclideanLocalHeight_entriesAndInv (g : GL ι F) :
    euclideanLocalHeight g.entriesAndInv = √(∑ s, ‖g.entriesAndInv s‖ ^ 2) := by
  refine euclideanLocalHeight_eq_sqrt (le_trans ?_ g.two_mul_card_le_sum_norm_sq_entriesAndInv)
  have : (1 : ℝ) ≤ Fintype.card ι := mod_cast Fintype.card_pos
  linarith

/-- The Euclidean local height of the identity matrix is `√(2 * card ι)`. -/
@[simp]
theorem euclideanLocalHeight_entriesAndInv_one :
    euclideanLocalHeight (1 : GL ι F).entriesAndInv = √(2 * Fintype.card ι) := by
  have h (i j : ι) : ‖(1 : Matrix ι ι F) i j‖ ^ 2 = if i = j then 1 else 0 := by
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  rw [euclideanLocalHeight_entriesAndInv]
  simp only [Fintype.sum_sum_type, entriesAndInv_inl, entriesAndInv_inr, inv_one, coe_one, h,
    Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, two_mul]

end SeminormedCommRing

end Matrix.GeneralLinearGroup
