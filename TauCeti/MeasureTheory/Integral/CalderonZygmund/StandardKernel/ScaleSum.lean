/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

If the size estimate holds, `f` and `g` are integrable, `dist x y ≥ d > 0` whenever `g x ≠ 0` and
`f y ≠ 0`, and the functions `k j x y * f y * g x` are integrable on the product, then their
integrals sum to the integral with the kernel `∑ j, k j`
(`TauCeti.hasSum_integral_prod_mul_mul_of_dyadic`).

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

open MeasureTheory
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
    have hdiff {f g : ℤ → G} (hf : Summable f) (hg : Summable g)
        (h : ∀ j, ‖f j - g j‖ ≤ A * dist y y' ^ δ * ((2 : ℝ) ^ j) ^ (n + δ) *
          (1 + 2 ^ j * dist x y) ^ (-t)) :
        ‖∑' j, f j - ∑' j, g j‖ ≤ A * dist y y' ^ δ * (C₂ * dist x y ^ (-(n + δ))) := by
      have h := (hf.hasSum.sub hg.hasSum).norm_le_of_bounded
        ((h₂ _ hd).1.mul_left (A * dist y y' ^ δ)).hasSum fun j ↦ (h j).trans_eq (mul_assoc _ _ _)
      rw [tsum_mul_left] at h
      exact h.trans (mul_le_mul_of_nonneg_left (h₂ _ hd).2 (by positivity))
    have e₁ := hdiff (hsum hd) (hsum hd') fun j ↦ hsnd j x y y' hy
    have e₂ := hdiff (hsum (dist_comm x y ▸ hd)) (hsum (dist_comm x y' ▸ hd'))
      fun j ↦ hfst j x y y' hy
    calc _ ≤ _ := add_le_add e₁ e₂
      _ = 2 * C₂ * A * dist y y' ^ δ / dist x y ^ (n + δ) := by
        rw [Real.rpow_neg hd.le]; ring
      _ ≤ _ := by
        push_cast
        gcongr
        exact (le_max_right _ _).trans (Real.le_coe_toNNReal _)

/-- **Integration of a sum of kernels over the dyadic scales.** Let `n > 0`, `t > n` and `d > 0`,
and let the kernels `k j`, `j ∈ ℤ`, satisfy
`‖k j x y‖ ≤ A * (2 ^ j) ^ n * (1 + 2 ^ j * dist x y) ^ (-t)` if `x ≠ y`. Let `f` and `g` be
integrable, with `d ≤ dist x y` whenever `g x ≠ 0` and `f y ≠ 0`. If the functions
`k j x y * f y * g x` are integrable on the product, their integrals sum to the integral of
`(∑ j, k j x y) * f y * g x`. -/
theorem hasSum_integral_prod_mul_mul_of_dyadic {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ ν : Measure X} {n t d : ℝ} (hn : 0 < n) (ht : n < t) (hd : 0 < d) {A : ℝ≥0}
    {k : ℤ → X → X → 𝕜} {f g : X → 𝕜}
    (hk : ∀ j x y, x ≠ y → ‖k j x y‖ ≤ A * ((2 : ℝ) ^ j) ^ n * (1 + 2 ^ j * dist x y) ^ (-t))
    (hf : Integrable f ν) (hg : Integrable g μ) (hfg : ∀ x y, g x ≠ 0 → f y ≠ 0 → d ≤ dist x y)
    (hF : ∀ j, Integrable (fun p : X × X ↦ k j p.1 p.2 * f p.2 * g p.1) (μ.prod ν)) :
    HasSum (fun j ↦ ∫ p, k j p.1 p.2 * f p.2 * g p.1 ∂μ.prod ν)
      (∫ p, (∑' j, k j p.1 p.2) * f p.2 * g p.1 ∂μ.prod ν) := by
  -- Where `g p.1 * f p.2 ≠ 0` the kernel `k j` is at most `m j`, and `∑ j, m j` converges.
  obtain ⟨m, hm⟩ : ∃ m : ℤ → ℝ, ∀ j,
      m j = (A : ℝ) * (((2 : ℝ) ^ j) ^ n * (1 + 2 ^ j * d) ^ (-t)) := ⟨_, fun _ ↦ rfl⟩
  have hms : Summable m := by
    obtain ⟨C, -, h⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le hn ht
    rw [funext hm]
    exact (h d hd).1.mul_left (A : ℝ)
  have hle (j : ℤ) (p : X × X) : ‖k j p.1 p.2 * f p.2 * g p.1‖ ≤ m j * ‖g p.1 * f p.2‖ := by
    rw [mul_assoc, mul_comm (f p.2), norm_mul]
    by_cases h0 : g p.1 * f p.2 = 0
    · simp [h0]
    have hdp : d ≤ dist p.1 p.2 := hfg _ _ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    have hdec : (1 + 2 ^ j * dist p.1 p.2) ^ (-t) ≤ (1 + 2 ^ j * d) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (hk j _ _ (dist_pos.1 (hd.trans_le hdp))).trans ?_
    rw [hm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec (by positivity)) A.coe_nonneg
  have hs := hasSum_integral_of_summable_integral_norm hF
    (.of_nonneg_of_le (fun j ↦ integral_nonneg fun p ↦ norm_nonneg _)
      (fun j ↦ (integral_mono (hF j).norm ((hg.mul_prod hf).norm.const_mul _) (hle j)).trans_eq
        (integral_const_mul _ _)) (hms.mul_right _))
  simpa only [tsum_mul_right] using hs

end TauCeti
