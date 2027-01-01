/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Fourier.LargeSieve.CosecantForm
import TauCeti.Analysis.Normed.Group.AddCircle.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.FourierChar

/-!
# Montgomery and Vaughan's weighted large sieve

Let `x₁, …, x_R` be points of the circle `UnitAddCircle = ℝ / ℤ` and let `δᵢ > 0` be at most the
distance from `xᵢ` to every other point. For every integer `M`, every `N : ℕ` and all complex
coefficients `aₙ`, the exponential sum `S(t) = ∑_{M ≤ n < M + N} aₙ e(n t)` satisfies

`∑ᵢ (N + (3 / 2) δᵢ⁻¹)⁻¹ |S(xᵢ)|² ≤ ∑ₙ |aₙ|²`.

Unlike the large sieve with a uniform spacing, the weights keep the spacing of each point, which is
what makes the inequality effective at unevenly spaced points such as the Farey fractions: it is
the analytic input of Montgomery and Vaughan's Brun–Titchmarsh inequality with constant `2` and of
the weighted arithmetic large sieve.

The proof is by duality. Expanding the dual sum `∑ₙ |∑ᵢ bᵢ e(n xᵢ)|²` gives the diagonal
`N ∑ᵢ |bᵢ|²` plus, for `i ≠ j`, the geometric sums `∑ₙ e(n (xᵢ - xⱼ))`. Multiplied by
`2i sin (π (xᵢ - xⱼ))` each of them telescopes into two boundary terms
(`TauCeti.sum_Ico_fourierChar_mul_two_mul_I_mul_sin`), so the off-diagonal part is the difference
of two cosecant forms with unimodular phases on the coefficients, each bounded by Montgomery and
Vaughan's weighted cosecant inequality `TauCeti.norm_sum_div_sin_le`.

## Main results

* `Finset.sum_Ico_norm_sum_fourierChar_sq_le`: the dual inequality
  `∑ₙ |∑ᵢ bᵢ e(n xᵢ)|² ≤ ∑ᵢ (N + (3 / 2) δᵢ⁻¹) |bᵢ|²`.
* `Finset.sum_inv_mul_norm_sum_Ico_fourierChar_sq_le`: **the weighted large sieve** displayed
  above.

## References

* H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) **8**
  (1974), 73–82, (1.3) and Corollary 3.
-/

public section

open Complex
open scoped ComplexConjugate Real

namespace Finset

open TauCeti

variable {ι : Type*}

/-- The weighted cosecant inequality `TauCeti.norm_sum_div_sin_le` for points indexed by a
finite set. -/
private theorem norm_sum_sum_div_sin_le (s : Finset ι) {x δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) (u : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s, u i * conj (u j) / (Real.sin (π * (x i - x j)) : ℂ)‖ ≤
      3 / 2 * ∑ i ∈ s, ‖u i‖ ^ 2 / δ i := by
  have h := norm_sum_div_sin_le (ι := s) (x := fun i ↦ x i) (δ := fun i ↦ δ i)
    (fun i ↦ hδ i i.property)
    (fun i j hij ↦ hsep i i.property j j.property (Subtype.coe_ne_coe.mpr hij)) (fun i ↦ u i)
  rw [sum_coe_sort s (fun i ↦ ‖u i‖ ^ 2 / δ i)] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_coe_sort s]
  rfl

/-- The off-diagonal term of the dual sum: if `sin (π (y - z)) ≠ 0`, then
`∑_{M ≤ n < M + N} u e(n y) conj (v e(n z))` is `(2i)⁻¹` times the difference of the cosecant
terms of `u e(c y) conj (v e(c z))` at `c = M + N - 1 / 2` and at `c = M - 1 / 2`. -/
private theorem sum_Ico_mul_fourierChar_mul_conj (M : ℤ) (N : ℕ) (u v : ℂ) {y z : ℝ}
    (hs : Real.sin (π * (y - z)) ≠ 0) :
    ∑ n ∈ Ico M (M + N), (u * Real.fourierChar (n * y)) * conj (v * Real.fourierChar (n * z)) =
      ((u * Real.fourierChar ((M + N - 1 / 2) * y)) *
          conj (v * Real.fourierChar ((M + N - 1 / 2) * z)) / (Real.sin (π * (y - z)) : ℂ) -
        (u * Real.fourierChar ((M - 1 / 2) * y)) *
          conj (v * Real.fourierChar ((M - 1 / 2) * z)) / (Real.sin (π * (y - z)) : ℂ)) /
        (2 * I) := by
  have hterm (c : ℝ) : (u * Real.fourierChar (c * y)) * conj (v * Real.fourierChar (c * z)) =
      u * conj v * Real.fourierChar (c * (y - z)) := by
    have h : (Real.fourierChar (c * y) : ℂ) * conj (Real.fourierChar (c * z) : ℂ) =
        Real.fourierChar (c * (y - z)) := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← AddChar.map_neg_eq_inv,
        ← AddChar.map_add_eq_mul]
      congr 3
      ring
    rw [(starRingEnd ℂ).map_mul, ← h]
    ring
  have hs' : (Real.sin (π * (y - z)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hG : ∑ n ∈ Ico M (M + N), (Real.fourierChar (n * (y - z)) : ℂ) =
      (Real.fourierChar ((M + N - 1 / 2) * (y - z)) - Real.fourierChar ((M - 1 / 2) * (y - z))) /
        (2 * I * Real.sin (π * (y - z))) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs'),
      sum_Ico_fourierChar_mul_two_mul_I_mul_sin]
  simp_rw [hterm, ← mul_sum, hG]
  ring

/-- The expansion of the dual sum: for points `xᵢ` with `sin (π (xᵢ - xⱼ)) ≠ 0` for `i ≠ j`,
`∑ₙ |∑ᵢ bᵢ e(n xᵢ)|²` is the diagonal `N ∑ᵢ |bᵢ|²` plus `(2i)⁻¹` times the difference of the
cosecant forms of `bᵢ e((M + N - 1 / 2) xᵢ)` and `bᵢ e((M - 1 / 2) xᵢ)`. -/
private theorem ofReal_sum_Ico_norm_sum_fourierChar_sq (s : Finset ι) (M : ℤ) (N : ℕ)
    (b : ι → ℂ) {x : ι → ℝ}
    (hsin : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Real.sin (π * (x i - x j)) ≠ 0) :
    ((∑ n ∈ Ico M (M + N), ‖∑ i ∈ s, b i * Real.fourierChar (n * x i)‖ ^ 2 : ℝ) : ℂ) =
      N * ∑ i ∈ s, ‖b i‖ ^ 2 +
        ((∑ i ∈ s, ∑ j ∈ s, (b i * Real.fourierChar ((M + N - 1 / 2) * x i)) *
            conj (b j * Real.fourierChar ((M + N - 1 / 2) * x j)) /
              (Real.sin (π * (x i - x j)) : ℂ)) -
          ∑ i ∈ s, ∑ j ∈ s, (b i * Real.fourierChar ((M - 1 / 2) * x i)) *
            conj (b j * Real.fourierChar ((M - 1 / 2) * x j)) /
              (Real.sin (π * (x i - x j)) : ℂ)) / (2 * I) := by
  classical
  -- The pair `(i, j)` contributes its diagonal term and its two boundary terms; on the diagonal
  -- the cosecant terms vanish by totalized division.
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ∑ n ∈ Ico M (M + N), (b i * Real.fourierChar (n * x i)) *
          conj (b j * Real.fourierChar (n * x j)) =
        (if i = j then (N : ℂ) * ‖b i‖ ^ 2 else 0) +
          ((b i * Real.fourierChar ((M + N - 1 / 2) * x i)) *
              conj (b j * Real.fourierChar ((M + N - 1 / 2) * x j)) /
                (Real.sin (π * (x i - x j)) : ℂ) -
            (b i * Real.fourierChar ((M - 1 / 2) * x i)) *
              conj (b j * Real.fourierChar ((M - 1 / 2) * x j)) /
                (Real.sin (π * (x i - x j)) : ℂ)) / (2 * I) := by
    split_ifs with hij
    · subst hij
      simp only [mul_conj', sub_self, mul_zero, Real.sin_zero, ofReal_zero, div_zero, zero_div,
        add_zero, sum_const, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul,
        Circle.norm_coe, norm_mul, mul_one]
    · rw [zero_add, sum_Ico_mul_fourierChar_mul_conj M N _ _ (hsin i hi j hj hij)]
  have hexp : ((∑ n ∈ Ico M (M + N), ‖∑ i ∈ s, b i * Real.fourierChar (n * x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ n ∈ Ico M (M + N), (b i * Real.fourierChar (n * x i)) *
        conj (b j * Real.fourierChar (n * x j)) := by
    push_cast
    refine (sum_congr rfl fun n _ ↦ (mul_conj' _).symm).trans ?_
    simp_rw [map_sum, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_comm
  rw [hexp, sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ hpair i hi j hj]
  simp only [sum_add_distrib, sum_ite_eq, ← sum_div, sum_sub_distrib]
  congr 1
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ ite_eq_left hi

/-- **The dual form of the weighted large sieve.** Let `δ i > 0` be at most the circular distance
from `x i` to every other point of `s`. Then for every integer `M`, every `N : ℕ` and all complex
`bᵢ`, `∑_{M ≤ n < M + N} |∑ᵢ bᵢ e(n xᵢ)|² ≤ ∑ᵢ (N + (3 / 2) δᵢ⁻¹) |bᵢ|²`.

This is the dual form of Corollary 3 of H. L. Montgomery and R. C. Vaughan, *Hilbert's
inequality*, J. London Math. Soc. (2) **8** (1974), 73–82, with the constant `3 / 2` of their
weighted cosecant inequality (1.3). -/
theorem sum_Ico_norm_sum_fourierChar_sq_le (s : Finset ι) (M : ℤ) (N : ℕ) (b : ι → ℂ)
    {x δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) :
    ∑ n ∈ Ico M (M + N), ‖∑ i ∈ s, b i * Real.fourierChar (n * x i)‖ ^ 2 ≤
      ∑ i ∈ s, (N + 3 / 2 * (δ i)⁻¹) * ‖b i‖ ^ 2 := by
  have hsin : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Real.sin (π * (x i - x j)) ≠ 0 := by
    intro i hi j hj hij h0
    have h := Real.two_mul_norm_unitAddCircle_le_abs_sin (x i - x j)
    rw [h0, abs_zero] at h
    linarith [hδ i hi, hsep i hi j hj hij]
  -- The two cosecant forms have coefficients `bᵢ e(c xᵢ)` of modulus `|bᵢ|`.
  have hform (c : ℝ) : ‖∑ i ∈ s, ∑ j ∈ s, (b i * Real.fourierChar (c * x i)) *
      conj (b j * Real.fourierChar (c * x j)) / (Real.sin (π * (x i - x j)) : ℂ)‖ ≤
        3 / 2 * ∑ i ∈ s, ‖b i‖ ^ 2 / δ i := by
    simpa only [norm_mul, Circle.norm_coe, mul_one] using
      s.norm_sum_sum_div_sin_le hδ hsep fun i ↦ b i * Real.fourierChar (c * x i)
  have h := congrArg norm (s.ofReal_sum_Ico_norm_sum_fourierChar_sq M N b hsin)
  rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun n _ ↦ sq_nonneg _)] at h
  have hdiag : (N : ℂ) * ((∑ i ∈ s, ‖b i‖ ^ 2 : ℝ) : ℂ) =
      ((N * ∑ i ∈ s, ‖b i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have key (A : ℝ) (C₁ C₀ : ℂ) (hA : 0 ≤ A) :
      ‖(A : ℂ) + (C₁ - C₀) / (2 * I)‖ ≤ A + (‖C₁‖ + ‖C₀‖) / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hA, norm_div, norm_mul, Complex.norm_two,
      Complex.norm_I, mul_one]
    gcongr
    exact norm_sub_le _ _
  have hrhs : ∑ i ∈ s, (N + 3 / 2 * (δ i)⁻¹) * ‖b i‖ ^ 2 =
      N * ∑ i ∈ s, ‖b i‖ ^ 2 + 3 / 2 * ∑ i ∈ s, ‖b i‖ ^ 2 / δ i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h, hdiag, hrhs]
  refine (key _ _ _ (mul_nonneg N.cast_nonneg (sum_nonneg fun i _ ↦ sq_nonneg ‖b i‖))).trans ?_
  linarith [hform ((M : ℝ) + N - 1 / 2), hform ((M : ℝ) - 1 / 2)]

/-- **Montgomery and Vaughan's weighted large sieve.** Let `δ i > 0` be at most the circular
distance from `x i` to every other point of `s`. Then for every integer `M`, every `N : ℕ` and all
complex coefficients `aₙ`, the exponential sum `S(t) = ∑_{M ≤ n < M + N} aₙ e(n t)` satisfies
`∑ᵢ (N + (3 / 2) δᵢ⁻¹)⁻¹ |S(xᵢ)|² ≤ ∑ₙ |aₙ|²`.

This is Corollary 3 of H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London
Math. Soc. (2) **8** (1974), 73–82. -/
theorem sum_inv_mul_norm_sum_Ico_fourierChar_sq_le (s : Finset ι) (M : ℤ) (N : ℕ) (a : ℤ → ℂ)
    {x δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) :
    ∑ i ∈ s, (N + 3 / 2 * (δ i)⁻¹)⁻¹ *
        ‖∑ n ∈ Ico M (M + N), a n * Real.fourierChar (n * x i)‖ ^ 2 ≤
      ∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2 := by
  -- Duality: with `cᵢ = wᵢ conj (S(xᵢ))`, the weighted sum `A` is `∑ₙ aₙ Tₙ`, where `Tₙ` is the
  -- dual sum `∑ᵢ cᵢ e(n xᵢ)`, and the dual inequality bounds `∑ₙ |Tₙ|²` by `A`.
  set S : ι → ℂ := fun i ↦ ∑ n ∈ Ico M (M + N), a n * Real.fourierChar (n * x i) with hS
  set w : ι → ℝ := fun i ↦ ((N : ℝ) + 3 / 2 * (δ i)⁻¹)⁻¹ with hw
  set A := ∑ i ∈ s, w i * ‖S i‖ ^ 2 with hA
  set c : ι → ℂ := fun i ↦ (w i : ℂ) * conj (S i) with hc
  set T : ℤ → ℂ := fun n ↦ ∑ i ∈ s, c i * Real.fourierChar (n * x i) with hT
  have hw0 (i : ι) (hi : i ∈ s) : 0 < (N : ℝ) + 3 / 2 * (δ i)⁻¹ := by
    have := hδ i hi
    positivity
  have hAT : (A : ℂ) = ∑ n ∈ Ico M (M + N), a n * T n := by
    simp only [hA, hT, hc, hS, mul_sum, ofReal_sum, ofReal_mul, ofReal_pow, ← mul_conj']
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  have hTA : ∑ n ∈ Ico M (M + N), ‖T n‖ ^ 2 ≤ A := by
    refine (s.sum_Ico_norm_sum_fourierChar_sq_le M N c hδ hsep).trans (le_of_eq ?_)
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hc, norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (inv_nonneg.2 (hw0 i hi).le), mul_pow, ← mul_assoc, sq (w i),
      ← mul_assoc, hw, mul_inv_cancel₀ (hw0 i hi).ne', one_mul]
  have hA0 : 0 ≤ A := sum_nonneg fun i hi ↦ mul_nonneg (inv_nonneg.2 (hw0 i hi).le) (sq_nonneg _)
  have hAle : A ≤ ∑ n ∈ Ico M (M + N), ‖a n‖ * ‖T n‖ := by
    rw [← Real.norm_of_nonneg hA0, ← Complex.norm_real, hAT]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ ↦ norm_mul _ _))
  rcases hA0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact sum_nonneg fun n _ ↦ sq_nonneg _
  have hsq : A * A ≤ (∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2) * A := by
    calc A * A ≤ (∑ n ∈ Ico M (M + N), ‖a n‖ * ‖T n‖) ^ 2 := by
          rw [← sq]
          exact pow_le_pow_left₀ hA0 hAle 2
      _ ≤ (∑ n ∈ Ico M (M + N), ‖a n‖ ^ 2) * ∑ n ∈ Ico M (M + N), ‖T n‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hTA (sum_nonneg fun n _ ↦ sq_nonneg _)
  exact le_of_mul_le_mul_right hsq hpos

end Finset
