/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
import Mathlib.Analysis.MeanInequalities

/-!
# Restricted `ℓᵖ` quantities and Stechkin's bound

For `x : EuclideanSpace ℝ ι`, a real `p` and a finite set `S` of coordinates, this file defines
the restricted `ℓᵖ` quantity `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}` and its value `lpNorm` on all coordinates.
For `1 ≤ p` these are the `ℓᵖ` norm of `x` restricted to `S` and the `ℓᵖ` norm of `x`, the norm
of `x` in `PiLp p` (`EuclideanSpace.lpNorm_eq_norm_toLp`); at `p = 1` they are main's restricted
`ℓ¹` norm and at `p = 2` the Euclidean norm.

Stechkin's bound estimates the tail of `x` off a set `S` of `s ≥ 1` largest coordinates of `|x|`:
`‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁` for `1 ≤ q`. Every coordinate off `S` is at most the average
`‖x_S‖₁ / s` of `|x|` on `S`, so `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / s)^{q - 1} ‖x_{Sᶜ}‖₁`, and the
weighted arithmetic-geometric mean inequality bounds
`‖x_S‖₁^{1 - 1/q} ‖x_{Sᶜ}‖₁^{1/q} ≤ ‖x_S‖₁ + ‖x_{Sᶜ}‖₁ = ‖x‖₁`.

## Main definitions

* `EuclideanSpace.restrictedLpNorm x p S`: the restricted `ℓᵖ` quantity
  `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}`.
* `EuclideanSpace.lpNorm x p`: its value on all coordinates.

## Main results

* `EuclideanSpace.restrictedLpNorm_one`, `EuclideanSpace.lpNorm_two`,
  `EuclideanSpace.lpNorm_eq_norm_toLp`: the `ℓ¹` case is `restrictedL1Norm`, the `ℓ²` case is
  the Euclidean norm, and for `0 < p` the value on all coordinates is the norm in `PiLp p`.
* `EuclideanSpace.card_mul_abs_le_restrictedL1Norm`: a coordinate dominated by every coordinate
  of `S` is at most the average of `|x|` on `S`.
* `EuclideanSpace.sum_rpow_compl_le`: `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / #S)^{q - 1} ‖x_{Sᶜ}‖₁` for
  a set `S` of largest coordinates.
* `EuclideanSpace.restrictedLpNorm_compl_le`: Stechkin's bound
  `‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁` (Foucart–Rauhut, Proposition 2.3 with `p = 1`).

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, §2.1, Proposition 2.3, p. 42.
-/

public section

noncomputable section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

/-- The restricted `ℓᵖ` quantity `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}` of `x` on a finite set `S` of
coordinates; for `1 ≤ p` it is the `ℓᵖ` norm of `x` restricted to `S`. -/
def restrictedLpNorm (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) : ℝ :=
  (∑ j ∈ S, |x j| ^ p) ^ p⁻¹

/-- The restricted `ℓᵖ` quantity is `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}`. -/
theorem restrictedLpNorm_def (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    x.restrictedLpNorm p S = (∑ j ∈ S, |x j| ^ p) ^ p⁻¹ :=
  (rfl)

/-- The restricted `ℓᵖ` quantity is nonnegative. -/
theorem restrictedLpNorm_nonneg (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    0 ≤ x.restrictedLpNorm p S :=
  Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- On the empty set the restricted `ℓᵖ` quantity vanishes, for `p ≠ 0`. -/
theorem restrictedLpNorm_empty (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) :
    x.restrictedLpNorm p ∅ = 0 := by
  rw [restrictedLpNorm_def, sum_empty, Real.zero_rpow (inv_ne_zero hp)]

/-- The `p`-th power of the restricted `ℓᵖ` quantity is `∑_{j ∈ S} |xⱼ|ᵖ`, for `p ≠ 0`. -/
theorem restrictedLpNorm_rpow (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) (S : Finset ι) :
    x.restrictedLpNorm p S ^ p = ∑ j ∈ S, |x j| ^ p :=
  Real.rpow_inv_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp

/-- The restricted `ℓ¹` quantity is the restricted `ℓ¹` norm. -/
@[simp]
theorem restrictedLpNorm_one (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    x.restrictedLpNorm 1 S = x.restrictedL1Norm S := by
  simp [restrictedLpNorm_def, restrictedL1Norm_def]

/-- For `0 < p`, the restricted `ℓᵖ` quantity is monotone in the set of coordinates. -/
theorem restrictedLpNorm_mono (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : 0 < p) {S T : Finset ι}
    (h : S ⊆ T) : x.restrictedLpNorm p S ≤ x.restrictedLpNorm p T :=
  Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (inv_nonneg.mpr hp.le)

/-- A coordinate `xⱼ` with `|xⱼ| ≤ |xᵢ|` for every `i ∈ S` satisfies
`#S |xⱼ| ≤ ‖x_S‖₁`: it is at most the average of `|x|` on `S`. -/
theorem card_mul_abs_le_restrictedL1Norm (x : EuclideanSpace ℝ ι) {S : Finset ι} {j : ι}
    (h : ∀ i ∈ S, |x j| ≤ |x i|) : (#S : ℝ) * |x j| ≤ x.restrictedL1Norm S := by
  rw [restrictedL1Norm_def, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

variable [Fintype ι]

/-- The `ℓᵖ` quantity `(∑ⱼ |xⱼ|ᵖ)^{1/p}`, the restricted `ℓᵖ` quantity on all coordinates; for
`1 ≤ p` it is the `ℓᵖ` norm of `x`. -/
def lpNorm (x : EuclideanSpace ℝ ι) (p : ℝ) : ℝ :=
  x.restrictedLpNorm p univ

/-- The `ℓᵖ` quantity is the restricted `ℓᵖ` quantity on all coordinates. -/
theorem lpNorm_def (x : EuclideanSpace ℝ ι) (p : ℝ) : x.lpNorm p = x.restrictedLpNorm p univ :=
  (rfl)

/-- The `ℓ¹` quantity is the `ℓ¹` norm `restrictedL1Norm univ`. -/
@[simp]
theorem lpNorm_one (x : EuclideanSpace ℝ ι) : x.lpNorm 1 = x.restrictedL1Norm univ :=
  restrictedLpNorm_one x univ

/-- For `0 < p`, the `ℓᵖ` quantity is the norm of `x` in `PiLp p`. -/
theorem lpNorm_eq_norm_toLp (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : 0 < p) :
    x.lpNorm p = ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖ := by
  rw [PiLp.norm_eq_sum (by rwa [ENNReal.toReal_ofReal hp.le]), ENNReal.toReal_ofReal hp.le,
    lpNorm_def, restrictedLpNorm_def, one_div]
  simp

/-- The `ℓ²` quantity is the Euclidean norm. -/
theorem lpNorm_two (x : EuclideanSpace ℝ ι) : x.lpNorm 2 = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, lpNorm_def, restrictedLpNorm_def, one_div]
  norm_num [Real.norm_eq_abs]

variable [DecidableEq ι]

/-- If every coordinate of `|x|` on a nonempty set `S` dominates every coordinate off `S`, then
for `1 ≤ q`, `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / #S)^{q - 1} ‖x_{Sᶜ}‖₁`: each coordinate off `S` is
at most the average of `|x|` on `S`. -/
theorem sum_rpow_compl_le (x : EuclideanSpace ℝ ι) {q : ℝ} (hq : 1 ≤ q) {S : Finset ι}
    (hS : S.Nonempty) (hmax : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    ∑ j ∈ Sᶜ, |x j| ^ q ≤ (x.restrictedL1Norm S / #S) ^ (q - 1) * x.restrictedL1Norm Sᶜ := by
  have hc (j : ι) (hj : j ∈ Sᶜ) : |x j| ≤ x.restrictedL1Norm S / #S :=
    (le_div_iff₀' (Nat.cast_pos.mpr hS.card_pos)).mpr
      (card_mul_abs_le_restrictedL1Norm x fun i hi ↦ hmax i hi j (mem_compl.mp hj))
  calc ∑ j ∈ Sᶜ, |x j| ^ q = ∑ j ∈ Sᶜ, |x j| ^ (q - 1) * |x j| :=
        sum_congr rfl fun j _ ↦ by
          rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith), sub_add_cancel]
    _ ≤ ∑ j ∈ Sᶜ, (x.restrictedL1Norm S / #S) ^ (q - 1) * |x j| :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hc j hj) (by linarith)) (abs_nonneg _)
    _ = (x.restrictedL1Norm S / #S) ^ (q - 1) * x.restrictedL1Norm Sᶜ := by
        rw [← mul_sum, restrictedL1Norm_def x Sᶜ]

/-- **Stechkin's bound** (Foucart–Rauhut, Proposition 2.3 with `p = 1`). If `S` is a set of
`s ≥ 1` largest coordinates of `|x|`, then for `1 ≤ q` the tail of `x` off `S` satisfies
`‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁`. -/
theorem restrictedLpNorm_compl_le {q : ℝ} (hq : 1 ≤ q) {s : ℕ} (hs : 1 ≤ s)
    (x : EuclideanSpace ℝ ι) (S : Finset ι) (hS : #S = s)
    (hmax : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    x.restrictedLpNorm q Sᶜ ≤ (s : ℝ) ^ (q⁻¹ - 1) * x.restrictedL1Norm univ := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hA := x.restrictedL1Norm_nonneg S
  have hB := x.restrictedL1Norm_nonneg Sᶜ
  have ht0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have ht1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have h1 : x.restrictedLpNorm q Sᶜ ≤
      ((x.restrictedL1Norm S / s) ^ (q - 1) * x.restrictedL1Norm Sᶜ) ^ q⁻¹ :=
    Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hS ▸ sum_rpow_compl_le x hq (card_pos.mp (hS ▸ hs)) hmax) ht0.le
  have h2 : ((x.restrictedL1Norm S / s) ^ (q - 1) * x.restrictedL1Norm Sᶜ) ^ q⁻¹ =
      (s : ℝ) ^ (q⁻¹ - 1) *
        (x.restrictedL1Norm S ^ (1 - q⁻¹) * x.restrictedL1Norm Sᶜ ^ q⁻¹) := by
    have hexp : (q - 1) * q⁻¹ = 1 - q⁻¹ := by field_simp
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hA hs'.le) _) hB,
      ← Real.rpow_mul (div_nonneg hA hs'.le), hexp, Real.div_rpow hA hs'.le,
      show q⁻¹ - 1 = -(1 - q⁻¹) by ring, Real.rpow_neg hs'.le]
    ring
  have h3 : x.restrictedL1Norm S ^ (1 - q⁻¹) * x.restrictedL1Norm Sᶜ ^ q⁻¹ ≤
      x.restrictedL1Norm S + x.restrictedL1Norm Sᶜ := by
    refine (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0.le hA hB
      (by ring)).trans ?_
    nlinarith
  rw [← restrictedL1Norm_add_restrictedL1Norm_compl x S]
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hs'.le _))

end EuclideanSpace
