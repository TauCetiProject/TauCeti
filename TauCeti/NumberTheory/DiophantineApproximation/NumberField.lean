/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.House
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.NumberField.House
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Dirichlet's approximation theorem in a number field

Let `K` be a number field of degree `d`. An element `x` of `K` is approximated by fractions `p / q`
of algebraic integers, uniformly at all complex embeddings: there is a constant `B` depending only
on `K` such that for every `Q > 1` some `q ≠ 0` has all conjugates at most `B Q`, and `q x - p` has
all conjugates at most `B / Q`. This is Dirichlet's theorem for the `d` linear forms in `d`
variables that give the coordinates of `q x` in an integral basis.

Taking norms gives a substitute for the Euclidean algorithm. For `z, w ∈ 𝓞 K` with `w ≠ 0` there is
a nonzero vector `(p, q)` with `|N(q)| < |N(w)|` such that the determinant `z q - p w` has norm
bounded in terms of `K` alone. For `K = ℚ` this is a weak form of the step from a fraction `z / w`
to a neighbour of smaller denominator in the Farey graph, where the determinant is `±1`.

## Main results

* `NumberField.exists_house_mul_sub_le`: Dirichlet's approximation theorem in `K`.
* `NumberField.exists_natAbs_norm_lt_and_natAbs_norm_mul_sub_mul_le`: the consequence for norms.
-/

public section

open Module

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- An integral linear combination of the integral basis of `K`, or more generally a rational one,
has house at most `C` times a bound for the coefficients. -/
private theorem exists_house_sum_le : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c : Free.ChooseBasisIndex ℤ (𝓞 K) → ℚ) (t : ℝ), (∀ i, |(c i : ℝ)| ≤ t) →
      house (∑ i, c i • integralBasis K i) ≤ C * t := by
  refine ⟨1 + ∑ i, house (integralBasis K i),
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ house_nonneg _), fun c t hc ↦ ?_⟩
  obtain ⟨i₀⟩ : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 K)) := inferInstance
  have ht : 0 ≤ t := (abs_nonneg _).trans (hc i₀)
  calc house (∑ i, c i • integralBasis K i)
      ≤ ∑ i, house (c i • integralBasis K i) := house_sum_le_sum_house _ _
    _ ≤ ∑ i, t * house (integralBasis K i) := Finset.sum_le_sum fun i _ ↦ by
        refine house_le_of_forall_norm_embedding_le fun σ ↦ ?_
        rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
        exact mul_le_mul (hc i) (norm_embedding_le_house _ σ) (norm_nonneg _) ht
    _ ≤ (1 + ∑ i, house (integralBasis K i)) * t := by
        rw [← Finset.mul_sum, mul_comm, add_mul, one_mul]
        exact le_add_of_nonneg_left ht

/-- **Dirichlet's approximation theorem in a number field.** There is a constant `B`, depending only
on `K`, such that every `x ∈ K` has, for every `Q > 1`, an approximation `p / q` by algebraic
integers with `q ≠ 0`, in which every conjugate of `q` is at most `B Q` and every conjugate of
`q x - p` is at most `B / Q`. -/
theorem exists_house_mul_sub_le : ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : K) {Q : ℝ}, 1 < Q →
    ∃ p q : 𝓞 K, q ≠ 0 ∧ house (q : K) ≤ B * Q ∧ house (q * x - p : K) ≤ B / Q := by
  obtain ⟨B, hB, h⟩ := exists_house_sum_le K
  refine ⟨B, hB, fun x Q hQ ↦ ?_⟩
  let b := integralBasis K
  let A : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ :=
    Algebra.leftMulMatrix b x
  obtain ⟨y, u, hy, hyQ, hu⟩ := Matrix.dirichlet_linearForms (A.map (Rat.cast : ℚ → ℝ)) hQ
  -- `q` has coordinates `y`, and `p` has coordinates `u`.
  let e := RingOfIntegers.basis K
  have he (c : Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :
      ((∑ i, c i • e i : 𝓞 K) : K) = ∑ i, (c i : ℚ) • b i := by
    simp [b, e, integralBasis_apply, Rat.smul_def]
  have hx : ((∑ i, y i • e i : 𝓞 K) : K) * x - (∑ i, u i • e i : 𝓞 K) =
      ∑ i, ((∑ j, A i j * y j) - u i) • b i := by
    simp only [he, sub_smul, Finset.sum_sub_distrib]
    congr 1
    refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h₁ := congrFun (Algebra.leftMulMatrix_mulVec_repr b x (∑ i, (y i : ℚ) • b i)) i
    have h₂ : ⇑(b.repr (∑ i, (y i : ℚ) • b i)) = fun i ↦ (y i : ℚ) := by
      ext i; rw [b.repr_sum_self]
    rw [mul_comm, ← h₁, h₂, b.repr_sum_self, Matrix.mulVec, dotProduct]
  refine ⟨∑ i, u i • e i, ∑ i, y i • e i, fun h0 ↦ hy ?_, ?_, ?_⟩
  · exact funext (Fintype.linearIndependent_iff.1 e.linearIndependent y h0)
  · rw [he]
    exact h _ _ fun i ↦ by simpa using hyQ i
  · rw [hx, div_eq_mul_inv]
    refine h _ _ fun i ↦ ?_
    have hd : (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) : ℝ) ≠ 0 := by simp
    have := hu i
    rw [neg_div, div_self hd, Real.rpow_neg_one] at this
    simpa using this

variable {K} in
/-- The norm of the determinant `z q - p w`, in terms of the error `q (z / w) - p` of `p / q` as an
approximation of `z / w`. -/
private theorem norm_mul_sub_mul_eq {w : 𝓞 K} (hw : w ≠ 0) (z p q : 𝓞 K) :
    (Algebra.norm ℤ (z * q - p * w) : ℝ) =
      Algebra.norm ℤ w * (Algebra.norm ℚ (q * (z / w) - p : K) : ℝ) := by
  have hwK : (w : K) ≠ 0 := by simpa using hw
  have h : (Algebra.norm ℤ (z * q - p * w) : ℚ) =
      Algebra.norm ℤ w * Algebra.norm ℚ (q * (z / w) - p : K) := by
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, ← map_mul]
    congr 1
    push_cast
    field_simp
  exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h

/-- **A substitute for the Euclidean algorithm in a number field.** There is a constant `C`,
depending only on `K`, such that for all `z, w ∈ 𝓞 K` with `w ≠ 0` some nonzero `(p, q)` satisfies
`|N(q)| < |N(w)|` and `|N(z q - p w)| ≤ C`. -/
theorem exists_natAbs_norm_lt_and_natAbs_norm_mul_sub_mul_le : ∃ C : ℕ, ∀ z w : 𝓞 K, w ≠ 0 →
    ∃ p q : 𝓞 K, (p ≠ 0 ∨ q ≠ 0) ∧
      (Algebra.norm ℤ q).natAbs < (Algebra.norm ℤ w).natAbs ∧
      (Algebra.norm ℤ (z * q - p * w)).natAbs ≤ C := by
  obtain ⟨B, hB, h⟩ := exists_house_mul_sub_le K
  have : 0 < B := zero_lt_one.trans_le hB
  set d := finrank ℚ K
  have hd0 : d ≠ 0 := finrank_pos.ne'
  refine ⟨⌈(2 * B ^ 2) ^ d⌉₊, fun z w hw ↦ ?_⟩
  have hN : 0 < |(Algebra.norm ℤ w : ℝ)| := by
    simpa [Algebra.norm_eq_zero_iff] using hw
  have hle {a : 𝓞 K} (ha : |(Algebra.norm ℤ a : ℝ)| ≤ (2 * B ^ 2) ^ d) :
      (Algebra.norm ℤ a).natAbs ≤ ⌈(2 * B ^ 2) ^ d⌉₊ := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    exact ha.trans (Nat.le_ceil _)
  have hlt {a b : 𝓞 K} (hab : |(Algebra.norm ℤ a : ℝ)| < |(Algebra.norm ℤ b : ℝ)|) :
      (Algebra.norm ℤ a).natAbs < (Algebra.norm ℤ b).natAbs := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact hab
  -- `Q` is chosen with `(2 B Q) ^ d = |N(w)|`.
  set Q : ℝ := |(Algebra.norm ℤ w : ℝ)| ^ (d⁻¹ : ℝ) / (2 * B) with hQdef
  have hQ0 : 0 < Q := by positivity
  have hQ : (2 * B * Q) ^ d = |(Algebra.norm ℤ w : ℝ)| := by
    rw [hQdef, mul_div_cancel₀ _ (by positivity), Real.rpow_inv_natCast_pow hN.le hd0]
  rcases le_or_gt Q 1 with hQ1 | hQ1
  · -- `w` has bounded norm, and `(p, q) = (-1, 0)` works
    refine ⟨-1, 0, .inl (neg_ne_zero.2 one_ne_zero), hlt (by simpa [Algebra.norm_zero] using hw),
      hle ?_⟩
    rw [mul_zero, neg_one_mul, sub_neg_eq_add, zero_add, ← hQ]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  · obtain ⟨p, q, hq, hqQ, hpq⟩ := h (z / w : K) hQ1
    refine ⟨p, q, .inr hq, hlt ?_, hle ?_⟩
    · calc |(Algebra.norm ℤ q : ℝ)| ≤ (B * Q) ^ d :=
            RingOfIntegers.abs_norm_le_pow q fun σ ↦ (norm_embedding_le_house _ σ).trans hqQ
        _ < (2 * B * Q) ^ d := by gcongr; linarith
        _ = _ := hQ
    · calc |(Algebra.norm ℤ (z * q - p * w) : ℝ)|
          ≤ (2 * B * Q) ^ d * (B / Q) ^ d := by
            rw [norm_mul_sub_mul_eq hw, abs_mul, hQ]
            gcongr
            exact abs_norm_le_pow _ fun σ ↦ (norm_embedding_le_house _ σ).trans hpq
        _ = (2 * B ^ 2) ^ d := by
            rw [← mul_pow]
            field_simp

end NumberField
