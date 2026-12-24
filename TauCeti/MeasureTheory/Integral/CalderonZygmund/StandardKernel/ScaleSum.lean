/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Standard kernels as sums over dyadic scales

A Calderón–Zygmund operator is often built scale by scale, as a sum over `j ∈ ℤ` of kernels `k j`
which at the scale `2 ^ (-j)` look like a smooth bump with decay: for exponents `n, δ > 0` and
`t > n + δ`, up to a common constant, `k j x y` is at most `(2 ^ j) ^ n`, and its difference in
either variable, at a distance `d` with `2 * d < dist x y`, is at most `(2 ^ j) ^ (n + δ) * d ^ δ`,
both times the factor `(1 + 2 ^ j * dist x y) ^ (-t)`. This file shows that the sum is a standard
kernel with growth exponent `n` and smoothness exponent `δ`
(`TauCeti.exists_isStandardKernel_tsum_of_dyadic`).

The paraproduct of a function of bounded mean oscillation, which David and Journé use in the proof
of the `T(1)` theorem (see also Stein, Ch. VII, §3), is of this form: its kernel, cut at the scales
`2 ^ (-j)`, is a sum of such pieces, with `δ = 1`. This file contains the summation step only, not
the paraproduct.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
-/

public section

open scoped NNReal

namespace TauCeti

variable {X G : Type*} [MetricSpace X] [SeminormedAddCommGroup G] [CompleteSpace G]

/-- **A sum of decaying bump kernels over the dyadic scales is a standard kernel.** For `n > 0`,
`δ > 0` and `t > n + δ` there is a constant `C` with the following property. Let the kernels `k j`,
`j ∈ ℤ`, on a metric space, with values in a complete seminormed group, satisfy
for some `A ≥ 0`

* `‖k j x y‖ ≤ A * (2 ^ j) ^ n * (1 + 2 ^ j * dist x y) ^ (-t)` if `x ≠ y`;
* `‖k j x y - k j x y'‖ ≤ A * dist y y' ^ δ * (2 ^ j) ^ (n + δ) * (1 + 2 ^ j * dist x y) ^ (-t)`
  if `2 * dist y y' < dist x y`, and the same for `‖k j y x - k j y' x‖`.

Then `∑ j, k j` is a standard kernel of growth exponent `n`, with constant `C * A` and smoothness
exponent `δ`. -/
theorem exists_isStandardKernel_tsum_of_dyadic {n δ t : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (ht : n + δ < t) :
    ∃ C : ℝ≥0, ∀ {A : ℝ≥0} {k : ℤ → X → X → G},
      (∀ j x y, x ≠ y →
        ‖k j x y‖ ≤ A * ((2 : ℝ) ^ j) ^ n * (1 + 2 ^ j * dist x y) ^ (-t)) →
      (∀ j (x y y' : X), 2 * dist y y' < dist x y → ‖k j x y - k j x y'‖ ≤
        A * dist y y' ^ δ * ((2 : ℝ) ^ j) ^ (n + δ) * (1 + 2 ^ j * dist x y) ^ (-t)) →
      (∀ j (x y y' : X), 2 * dist y y' < dist x y → ‖k j y x - k j y' x‖ ≤
        A * dist y y' ^ δ * ((2 : ℝ) ^ j) ^ (n + δ) * (1 + 2 ^ j * dist x y) ^ (-t)) →
      IsStandardKernel (fun x y ↦ ∑' j, k j x y) n (C * A) δ := by
  obtain ⟨C₁, -, h₁⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le hn (by linarith : n < t)
  obtain ⟨C₂, -, h₂⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le (add_pos hn hδ) ht
  refine ⟨(max C₁ (2 * C₂)).toNNReal, fun {A k} hsize hsnd hfst ↦ ?_⟩
  have hsum {x y : X} (hxy : 0 < dist x y) : Summable fun j ↦ k j x y :=
    .of_norm_bounded ((h₁ _ hxy).1.mul_left (A : ℝ)) fun j ↦
      (hsize j x y (dist_pos.1 hxy)).trans_eq (mul_assoc _ _ _)
  refine ⟨hδ, fun x y hxy ↦ ?_, fun x y y' hy ↦ ?_⟩
  · have hd := dist_pos.2 hxy
    have h := tsum_of_norm_bounded (f := fun j ↦ k j x y)
      ((h₁ _ hd).1.mul_left (A : ℝ)).hasSum fun j ↦
        (hsize j x y hxy).trans_eq (mul_assoc _ _ _)
    rw [tsum_mul_left] at h
    calc _ ≤ _ := h
      _ ≤ A * (C₁ * dist x y ^ (-n)) := mul_le_mul_of_nonneg_left (h₁ _ hd).2 A.coe_nonneg
      _ = C₁ * A / dist x y ^ n := by rw [Real.rpow_neg hd.le]; ring
      _ ≤ _ := by
        push_cast
        gcongr
        exact (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  · have hd : 0 < dist x y := (by positivity : 0 ≤ 2 * dist y y').trans_lt hy
    have hd' : 0 < dist x y' := by
      linarith [dist_triangle_right x y y', dist_nonneg (x := y) (y := y')]
    have hdiff {f : ℤ → G} (hf : ∀ j, ‖f j‖ ≤ A * dist y y' ^ δ * ((2 : ℝ) ^ j) ^ (n + δ) *
        (1 + 2 ^ j * dist x y) ^ (-t)) :
        ‖∑' j, f j‖ ≤ A * dist y y' ^ δ * (C₂ * dist x y ^ (-(n + δ))) := by
      have h := tsum_of_norm_bounded (f := f)
        ((h₂ _ hd).1.mul_left (A * dist y y' ^ δ)).hasSum fun j ↦ (hf j).trans_eq (mul_assoc _ _ _)
      rw [tsum_mul_left] at h
      exact h.trans (mul_le_mul_of_nonneg_left (h₂ _ hd).2 (by positivity))
    have e₁ := hdiff (f := fun j ↦ k j x y - k j x y') fun j ↦ hsnd j x y y' hy
    have e₂ := hdiff (f := fun j ↦ k j y x - k j y' x) fun j ↦ hfst j x y y' hy
    have hnorm {f g : ℤ → G} (hf : Summable f) (hg : Summable g) :
        ‖∑' j, (f j - g j)‖ = ‖(∑' j, f j) - ∑' j, g j‖ := by
      have hd : ‖(∑' j, (f j - g j)) - ((∑' j, f j) - ∑' j, g j)‖ = 0 := by
        rw [← dist_eq_norm, dist_comm]
        have hc₁ : HasSum (f - g) (∑' j, (f j - g j)) := (hf.sub hg).hasSum
        have hc₂ : HasSum (f - g) ((∑' j, f j) - ∑' j, g j) := hf.hasSum.sub hg.hasSum
        unfold HasSum at hc₁ hc₂
        simp only [Pi.sub_apply] at hc₁ hc₂
        exact tendsto_nhds_unique_dist hc₂ hc₁
      have h := abs_norm_sub_norm_le (∑' j, (f j - g j)) ((∑' j, f j) - ∑' j, g j)
      rw [hd] at h
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
    rw [hnorm (hsum hd) (hsum hd')] at e₁
    rw [hnorm (hsum (dist_comm x y ▸ hd)) (hsum (dist_comm x y' ▸ hd'))] at e₂
    calc _ ≤ _ := add_le_add e₁ e₂
      _ = 2 * C₂ * A * dist y y' ^ δ / dist x y ^ (n + δ) := by
        rw [Real.rpow_neg hd.le]; ring
      _ ≤ _ := by
        push_cast
        gcongr
        exact (le_max_right _ _).trans (Real.le_coe_toNNReal _)

end TauCeti
