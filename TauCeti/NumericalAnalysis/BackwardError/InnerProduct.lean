/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.SumTree
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normed

/-!
# Rounding errors in inner products and matrix products

A computed inner product of `x, y : Fin n → ℝ` rounds the `n` products `xᵢ yᵢ` and adds them on
a summation tree, in any order. Under the standard model of floating-point arithmetic with unit
roundoff `u` and `n u < 1`, the computed value is `∑ xᵢ yᵢ (1 + θᵢ)` with `|θᵢ| ≤ γₙ`, where
`γₙ = n u / (1 - n u)`: one rounding for the product and at most `n - 1` for the additions. This
gives the backward and forward error bounds for inner products, and, entry by entry, for
matrix-vector and matrix products.

## Main definitions

* `TauCeti.IsComputedDot rnd u x y s`: `s` is a computed inner product of `x` and `y`.
* `TauCeti.IsComputedMulVec rnd u A x y`: `y` is a computed product `A x`.
* `TauCeti.IsComputedMul rnd u A B C`: `C` is a computed product `A B`.

## Main results

* `TauCeti.IsComputedDot.exists_eq_sum_mul_one_add`: `s = ∑ xᵢ yᵢ (1 + θᵢ)` with `|θᵢ| ≤ γₙ`.
* `TauCeti.IsComputedDot.exists_eq_sum_mul_perturbed`: **backward error**,
  `s = (x + Δx)ᵀ y = xᵀ (y + Δy)` with `|Δx| ≤ γₙ |x|` and `|Δy| ≤ γₙ |y|`.
* `TauCeti.IsComputedDot.abs_sub_le`: **forward error**, `|s - xᵀ y| ≤ γₙ |x|ᵀ |y|`.
* `TauCeti.IsComputedMulVec.exists_eq`: `y = (A + ΔA) x` with `|ΔA| ≤ γₙ |A|`, and
  `|y - A x| ≤ γₙ |A| |x|`.
* `TauCeti.IsComputedMul.abs_sub_le`: each column of `C` is `(A + ΔA) bⱼ` with `|ΔA| ≤ γₙ |A|`,
  and `|A B - C| ≤ γₙ |A| |B|` entrywise.
* `TauCeti.IsComputedMul.norm_sub_le_linfty`, `TauCeti.IsComputedMul.norm_sub_le_frobenius`:
  `‖A B - C‖ ≤ γₙ ‖A‖ ‖B‖` in the `∞`-norm, in the `1`-norm (stated for the transposes) and in
  the Frobenius norm.

The bound does not hold in the spectral norm, which is not monotone in the entrywise absolute
value.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  (3.4)–(3.5), p. 69, (3.10)–(3.11), p. 76, and (3.12) with the following display, p. 78.
-/

public section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u s : ℝ} {m n p : ℕ}

/-- `s` is a computed inner product of `x` and `y` under the standard model with unit roundoff
`u`: the products `xᵢ yᵢ` are rounded with relative error at most `u` and added on a summation
tree whose leaves are `0, …, n - 1` in some order, each addition with relative error at most `u`.
The empty inner product is `0`. -/
def IsComputedDot (rnd : ℝ → ℝ) (u : ℝ) {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) : Prop :=
  (n = 0 ∧ s = 0) ∨ ∃ t : FreeAddMagma (Fin n), t.leaves.Perm (List.finRange n) ∧
    (∀ i, HasRelativeError u (x i * y i) (rnd (x i * y i))) ∧
    t.HasStableEvaluation rnd (fun i ↦ rnd (x i * y i)) u ∧
    s = t.roundedEval rnd (fun i ↦ rnd (x i * y i))

/-- `y` is a computed product `A x`: every entry is a computed inner product of a row of `A`
with `x`. -/
def IsComputedMulVec (rnd : ℝ → ℝ) (u : ℝ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ i, IsComputedDot rnd u (A i) x (y i)

/-- `C` is a computed product `A B`: every entry is a computed inner product of a row of `A`
with a column of `B`. -/
def IsComputedMul (rnd : ℝ → ℝ) (u : ℝ) {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ i j, IsComputedDot rnd u (A i) (Bᵀ j) (C i j)

/-- Unfolding `IsComputedDot`. -/
theorem isComputedDot_iff {x y : Fin n → ℝ} :
    IsComputedDot rnd u x y s ↔ (n = 0 ∧ s = 0) ∨ ∃ t : FreeAddMagma (Fin n),
      t.leaves.Perm (List.finRange n) ∧ (∀ i, HasRelativeError u (x i * y i) (rnd (x i * y i))) ∧
      t.HasStableEvaluation rnd (fun i ↦ rnd (x i * y i)) u ∧
      s = t.roundedEval rnd (fun i ↦ rnd (x i * y i)) := Iff.rfl

/-- Unfolding `IsComputedMulVec`. -/
theorem isComputedMulVec_iff {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} :
    IsComputedMulVec rnd u A x y ↔ ∀ i, IsComputedDot rnd u (A i) x (y i) := Iff.rfl

/-- Unfolding `IsComputedMul`. -/
theorem isComputedMul_iff {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin m) (Fin p) ℝ} :
    IsComputedMul rnd u A B C ↔ ∀ i j, IsComputedDot rnd u (A i) (Bᵀ j) (C i j) := Iff.rfl

/-- The empty inner product is computed as `0`. -/
theorem isComputedDot_zero (rnd : ℝ → ℝ) (u : ℝ) (x y : Fin 0 → ℝ) :
    IsComputedDot rnd u x y 0 :=
  isComputedDot_iff.2 (.inl ⟨rfl, rfl⟩)

/-- Each column of a computed matrix product is a computed matrix-vector product. -/
theorem IsComputedMul.isComputedMulVec {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (j : Fin p) : IsComputedMulVec rnd u A (Bᵀ j) (Cᵀ j) :=
  fun i ↦ h i j

namespace IsComputedDot

variable {x y : Fin n → ℝ}

/-- A nonempty computed inner product has a nonnegative unit roundoff. -/
theorem nonneg (h : IsComputedDot rnd u x y s) (hn : n ≠ 0) : 0 ≤ u := by
  rcases isComputedDot_iff.1 h with ⟨rfl, -⟩ | ⟨t, -, hprod, -⟩
  · exact absurd rfl hn
  · exact (hprod ⟨0, Nat.pos_of_ne_zero hn⟩).nonneg

/-- **Relative perturbation form of a computed inner product.** For `n u < 1` the computed inner
product is `∑ xᵢ yᵢ (1 + θᵢ)` with `|θᵢ| ≤ γₙ`: the rounding of the product contributes one
factor `1 + δ` and the at most `n - 1` additions above a leaf contribute a factor within
`γ_{n-1}` of `1`. -/
theorem exists_eq_sum_mul_one_add (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    ∃ θ : Fin n → ℝ, (∀ i, |θ i| ≤ roundingGamma u n) ∧ s = ∑ i, x i * y i * (1 + θ i) := by
  rcases isComputedDot_iff.1 h with ⟨rfl, rfl⟩ | ⟨t, hperm, hprod, hstable, rfl⟩
  · exact ⟨0, fun i ↦ i.elim0, by simp⟩
  have hn1 : 1 + (n - 1) = n := by
    have := t.depth_lt_length
    rw [← FreeAddMagma.length_leaves, hperm.length_eq, List.length_finRange] at this
    omega
  have hu : 0 ≤ u := h.nonneg (by omega)
  have hn' : ((n - 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le (Nat.sub_le n 1) hn
  have hu1 : u < 1 := by
    have := natCast_mul_lt_one_of_le (j := 1) (by omega) hn
    simpa using this
  obtain ⟨hdepth, ε, heval, hε⟩ := t.exists_roundedEval_eq_sum_mul hperm hn' hstable
  choose δ hδ hδeq using hprod
  have hθ (i : Fin n) : HasRelativeError (roundingGamma u n) 1 ((1 + δ i) * (1 + ε i)) := by
    have := hasRelativeError_mul_of_roundingGamma (u := u) (k := 1) (j := n - 1)
      (by rwa [hn1]) ((hδ i).trans (le_roundingGamma_one hu1))
      ((hε i).trans (roundingGamma_mono hu hdepth hn'))
    rwa [hn1] at this
  choose θ hθ hθeq using hθ
  refine ⟨θ, hθ, heval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [hδeq i, mul_assoc, hθeq i, one_mul]

/-- **Backward error of an inner product.** For `n u < 1` the computed inner product is the
exact inner product `(x + Δx)ᵀ y` with `|Δx| ≤ γₙ |x|`, and also `xᵀ (y + Δy)` with
`|Δy| ≤ γₙ |y|`, for every order of the additions. -/
theorem exists_eq_sum_mul_perturbed (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    (∃ Δx : Fin n → ℝ, (∀ i, |Δx i| ≤ roundingGamma u n * |x i|) ∧
        s = ∑ i, (x i + Δx i) * y i) ∧
      ∃ Δy : Fin n → ℝ, (∀ i, |Δy i| ≤ roundingGamma u n * |y i|) ∧
        s = ∑ i, x i * (y i + Δy i) := by
  obtain ⟨θ, hθ, rfl⟩ := h.exists_eq_sum_mul_one_add hn
  refine ⟨⟨fun i ↦ x i * θ i, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ by ring⟩,
    fun i ↦ y i * θ i, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ by ring⟩
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)

/-- **Forward error of an inner product.** For `n u < 1`,
`|s - xᵀ y| ≤ γₙ |x|ᵀ |y|`. -/
theorem abs_sub_le (h : IsComputedDot rnd u x y s) (hn : (n : ℝ) * u < 1) :
    |s - ∑ i, x i * y i| ≤ roundingGamma u n * ∑ i, |x i| * |y i| := by
  obtain ⟨θ, hθ, rfl⟩ := h.exists_eq_sum_mul_one_add hn
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [show x i * y i * (1 + θ i) - x i * y i = θ i * (x i * y i) by ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hθ i) (by positivity)

end IsComputedDot

/-- **Backward and forward error of a matrix-vector product.** For `n u < 1` the computed
product is `(A + ΔA) x` with `|ΔA| ≤ γₙ |A|` entrywise, and `|y - A x| ≤ γₙ |A| |x|`. -/
theorem IsComputedMulVec.exists_eq {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ}
    {y : Fin m → ℝ} (h : IsComputedMulVec rnd u A x y) (hn : (n : ℝ) * u < 1) :
    (∃ ΔA : Matrix (Fin m) (Fin n) ℝ, y = (A + ΔA) *ᵥ x ∧
        ∀ i j, |ΔA i j| ≤ roundingGamma u n * |A i j|) ∧
      ∀ i, |y i - (A *ᵥ x) i| ≤ roundingGamma u n * (A.map abs *ᵥ |x|) i := by
  refine ⟨?_, fun i ↦ ?_⟩
  · choose Δ hΔ hΔeq using fun i ↦ ((h i).exists_eq_sum_mul_perturbed hn).1
    refine ⟨Matrix.of Δ, funext fun i ↦ ?_, hΔ⟩
    simp only [hΔeq i, mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply]
  · simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.abs_apply] using (h i).abs_sub_le hn

namespace IsComputedMul

variable {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin m) (Fin p) ℝ}

/-- **Entrywise error of a matrix product.** For `n u < 1` each computed column is
`(A + ΔA) bⱼ` with `|ΔA| ≤ γₙ |A|` entrywise, the perturbation depending on the column, and
`|A B - C| ≤ γₙ |A| |B|` entrywise. -/
theorem abs_sub_le (h : IsComputedMul rnd u A B C) (hn : (n : ℝ) * u < 1) :
    (∀ j, ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, Cᵀ j = (A + ΔA) *ᵥ Bᵀ j ∧
        ∀ i k, |ΔA i k| ≤ roundingGamma u n * |A i k|) ∧
      ∀ i j, |(A * B) i j - C i j| ≤ roundingGamma u n * (A.map abs * B.map abs) i j := by
  refine ⟨fun j ↦ ((h.isComputedMulVec j).exists_eq hn).1, fun i j ↦ ?_⟩
  rw [abs_sub_comm]
  simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply] using
    (h i j).abs_sub_le hn

/-- The constant `γₙ` of a computed matrix product with at least one entry is nonnegative. -/
private theorem roundingGamma_nonneg (h : IsComputedMul rnd u A B C) (hn : (n : ℝ) * u < 1)
    (hm : m ≠ 0) (hp : p ≠ 0) : 0 ≤ roundingGamma u n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [roundingGamma_zero]
  · exact TauCeti.roundingGamma_nonneg
      ((h ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hp⟩).nonneg h0.ne') hn

end IsComputedMul

/-- The entries of a product of entrywise absolute values are nonnegative. -/
private theorem mul_map_abs_apply_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    0 ≤ (A.map abs * B.map abs) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)

section LinftyNorm

open scoped Matrix.Norms.Operator

/-- A matrix bounded entrywise by `c |A| |B|` has `∞`-norm at most `c ‖A‖ ‖B‖`. The constant
need not be nonnegative when the matrix has no entries. -/
private theorem linfty_opNorm_le_of_abs_le_mul_map_abs {M : Matrix (Fin m) (Fin p) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ} {c : ℝ}
    (hc : m ≠ 0 → p ≠ 0 → 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c * (A.map abs * B.map abs) i j) : ‖M‖ ≤ c * ‖A‖ * ‖B‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim M 0, Subsingleton.elim A 0, norm_zero, norm_zero, mul_zero, zero_mul]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Subsingleton.elim M 0, Subsingleton.elim B 0, norm_zero, norm_zero, mul_zero]
  have hc := hc hm.ne' hp.ne'
  refine linfty_opNorm_le_of_sum_norm_le (by positivity) fun i ↦ ?_
  calc ∑ j, ‖M i j‖ ≤ ∑ j, c * ‖(A.map abs * B.map abs) i j‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_map_abs_apply_nonneg A B i j)]
          exact h i j
    _ = c * ∑ j, ‖(A.map abs * B.map abs) i j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ c * ‖A.map abs * B.map abs‖ :=
        mul_le_mul_of_nonneg_left (sum_norm_le_linfty_opNorm _ i) hc
    _ ≤ c * (‖A.map abs‖ * ‖B.map abs‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mul _ _) hc
    _ = c * ‖A‖ * ‖B‖ := by
        rw [linfty_opNorm_map_eq A _ fun a ↦ by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs],
          linfty_opNorm_map_eq B _ fun a ↦ by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs],
          mul_assoc]

/-- **Error of a matrix product in the `∞`- and `1`-norms.** For `n u < 1`,
`‖A B - C‖ ≤ γₙ ‖A‖ ‖B‖` in the `∞`-norm, the maximal absolute row sum, and the same bound holds
for the transposes, which is the bound in the `1`-norm, the maximal absolute column sum. -/
theorem IsComputedMul.norm_sub_le_linfty {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (hn : (n : ℝ) * u < 1) :
    ‖A * B - C‖ ≤ roundingGamma u n * ‖A‖ * ‖B‖ ∧
      ‖(A * B - C)ᵀ‖ ≤ roundingGamma u n * ‖Aᵀ‖ * ‖Bᵀ‖ := by
  have hent := (h.abs_sub_le hn).2
  refine ⟨linfty_opNorm_le_of_abs_le_mul_map_abs (h.roundingGamma_nonneg hn) fun i j ↦ hent i j,
    ?_⟩
  rw [mul_right_comm]
  refine linfty_opNorm_le_of_abs_le_mul_map_abs
    (fun hp hm ↦ h.roundingGamma_nonneg hn hm hp) fun j i ↦ ?_
  rw [Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul, Matrix.transpose_apply,
    Matrix.transpose_apply]
  exact hent i j

end LinftyNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- **Error of a matrix product in the Frobenius norm.** For `n u < 1`,
`‖A B - C‖ ≤ γₙ ‖A‖ ‖B‖` in the Frobenius norm. -/
theorem IsComputedMul.norm_sub_le_frobenius {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin m) (Fin p) ℝ} (h : IsComputedMul rnd u A B C)
    (hn : (n : ℝ) * u < 1) :
    ‖A * B - C‖ ≤ roundingGamma u n * ‖A‖ * ‖B‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (A * B - C) 0, Subsingleton.elim A 0, norm_zero, norm_zero, mul_zero,
      zero_mul]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Subsingleton.elim (A * B - C) 0, Subsingleton.elim B 0, norm_zero, norm_zero, mul_zero]
  have hγ := h.roundingGamma_nonneg hn hm.ne' hp.ne'
  have hent := (h.abs_sub_le hn).2
  calc ‖A * B - C‖ ≤ ‖roundingGamma u n • (A.map abs * B.map abs)‖ :=
        frobenius_norm_le_of_norm_le fun i j ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg
            (mul_nonneg hγ (mul_map_abs_apply_nonneg A B i j))]
          exact hent i j
    _ = roundingGamma u n * ‖A.map abs * B.map abs‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ]
    _ ≤ roundingGamma u n * (‖A.map abs‖ * ‖B.map abs‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) hγ
    _ = roundingGamma u n * ‖A‖ * ‖B‖ := by
        rw [frobenius_norm_map_eq A _ fun a ↦ by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs],
          frobenius_norm_map_eq B _ fun a ↦ by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs],
          mul_assoc]

end FrobeniusNorm

end TauCeti
