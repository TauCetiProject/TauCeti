/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Kummer's twenty-four solutions of the hypergeometric equation

The hypergeometric equation has six distinguished solutions `w₁, …, w₆`, two at each of its
singular points `0`, `1` and `∞`, and Euler's and Pfaff's transformations write each of them in four
ways (DLMF 15.10.11–15.10.16). This file proves that the four expressions of each solution agree,
with principal powers and with `F = Complex.gaussHypergeometric` or
`𝐅 = Complex.regularizedGaussHypergeometric` the principal branch on the cut plane
`1 - z ∈ slitPlane`:

* the expressions of `w₁` and `w₂` agree for `1 - z ∈ slitPlane`;
* the expressions of `w₃` and `w₄` agree everywhere; for `z ≤ 0`, where their arguments `1 - z` and
  `1 - 1/z` are on the cut or at its end, all of them are `0`;
* the expressions of `w₅` and `w₆`, with the phase factors `e^{aπi}`, `e^{(c-b)πi}` and
  `e^{(c-1)πi}` (and the same with `a` and `b` interchanged) printed in DLMF, agree on the upper
  half-plane. On the lower half-plane they agree with `i` replaced by `-i` in these factors;
* with powers of `-z` instead of the phase factors and powers of `z`, the expressions of `w₅` agree
  for `-z ∈ slitPlane`.

No condition on the parameters is needed. Where the third parameter is a pole of `Γ`, both sides
of an identity between values of `F` are `0`, while the identities for `𝐅` keep their content.

## Main results

* `Complex.regularizedGaussHypergeometric_kummer_w1`, `..._w2`, `..._w3`, `..._w4`, `..._w5`:
  the four expressions of `w₁, …, w₅` for `𝐅`. The one of `w₅` is for `-z ∈ slitPlane`, and that of
  `w₆` is obtained from it by interchanging `a` and `b`.
* `Complex.gaussHypergeometric_kummer_w1`, `..._w2`, `..._w3`, `..._w4`: DLMF 15.10.11–15.10.14.
* `Complex.gaussHypergeometric_kummer_w5_of_im_pos`,
  `Complex.gaussHypergeometric_kummer_w6_of_im_pos`: DLMF 15.10.15 and 15.10.16 on the upper
  half-plane.
* `Complex.gaussHypergeometric_kummer_w5_of_im_neg`,
  `Complex.gaussHypergeometric_kummer_w6_of_im_neg`: their counterparts on the lower half-plane.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.11–15.10.16,
  <https://dlmf.nist.gov/15.10.ii>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§14.3–14.4, pp. 283–286.

Counterparts for Mathlib's series, on overlaps of its disks of convergence and off the poles of the
third parameter, are the `*_representations` theorems of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Kummer.lean`. The proofs here,
by Euler's and Pfaff's transformations of the principal branch, follow `expression_eq_first` in the
file `DLMF/Hypergeometric/KummerSeedForms.lean` of the same project.
-/

public section

open scoped Real

namespace Complex

/-! ### The regularized function -/

/-- The four expressions of Kummer's solution `w₁`, the regularized form of **DLMF 15.10.11**: the
transformations of Euler and Pfaff, and Pfaff's transformation with the first two parameters
interchanged. -/
theorem regularizedGaussHypergeometric_kummer_w1 (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z =
        (1 - z) ^ (c - a - b) * regularizedGaussHypergeometric (c - a) (c - b) c z ∧
      regularizedGaussHypergeometric a b c z =
        (1 - z) ^ (-a) * regularizedGaussHypergeometric a (c - b) c (z / (z - 1)) ∧
      regularizedGaussHypergeometric a b c z =
        (1 - z) ^ (-b) * regularizedGaussHypergeometric (c - a) b c (z / (z - 1)) := by
  refine ⟨regularizedGaussHypergeometric_euler a b c z,
    regularizedGaussHypergeometric_pfaff a b c hz, ?_⟩
  rw [regularizedGaussHypergeometric_comm, regularizedGaussHypergeometric_pfaff b a c hz,
    regularizedGaussHypergeometric_comm b]

/-- The four expressions of Kummer's solution `w₂`, the second solution at `0`: the regularized form
of **DLMF 15.10.12**. -/
theorem regularizedGaussHypergeometric_kummer_w2 (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (1 - a) (1 - b) (2 - c) z ∧
      z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - a - 1) *
          regularizedGaussHypergeometric (a - c + 1) (1 - b) (2 - c) (z / (z - 1)) ∧
      z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - b - 1) *
          regularizedGaussHypergeometric (1 - a) (b - c + 1) (2 - c) (z / (z - 1)) := by
  have h := regularizedGaussHypergeometric_kummer_w1 (a - c + 1) (b - c + 1) (2 - c) hz
  rw [show 2 - c - (a - c + 1) = 1 - a by ring, show 2 - c - (b - c + 1) = 1 - b by ring,
    show 1 - a - (b - c + 1) = c - a - b by ring, show -(a - c + 1) = c - a - 1 by ring,
    show -(b - c + 1) = c - b - 1 by ring] at h
  simp only [mul_assoc]
  exact h.imp (congrArg _) (.imp (congrArg _) (congrArg _))

/-- The expressions of `w₁` for the parameters `a`, `b`, `c` at the argument `1 - z`. Off the slit
plane, that is for `z ≤ 0`, all are `0`. -/
private theorem regularizedGaussHypergeometric_one_sub (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c (1 - z) =
        z ^ (c - a - b) * regularizedGaussHypergeometric (c - b) (c - a) c (1 - z) ∧
      regularizedGaussHypergeometric a b c (1 - z) =
        z ^ (-a) * regularizedGaussHypergeometric a (c - b) c (1 - z⁻¹) ∧
      regularizedGaussHypergeometric a b c (1 - z) =
        z ^ (-b) * regularizedGaussHypergeometric b (c - a) c (1 - z⁻¹) := by
  by_cases hz : z ∈ slitPlane
  · have harg : (1 - z) / (1 - z - 1) = 1 - z⁻¹ := by
      rw [sub_sub_cancel_left, div_neg, sub_div, div_self (slitPlane_ne_zero hz), one_div, neg_sub]
    simpa only [sub_sub_cancel, harg, regularizedGaussHypergeometric_comm (c - a)] using
      regularizedGaussHypergeometric_kummer_w1 a b c (z := 1 - z) (by simpa using hz)
  · have h₁ (a b : ℂ) : regularizedGaussHypergeometric a b c (1 - z) = 0 :=
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (by simpa using hz)
    have h₂ (a b : ℂ) : regularizedGaussHypergeometric a b c (1 - z⁻¹) = 0 :=
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (by simpa using hz)
    simp only [h₁, h₂, mul_zero, and_self]

/-- The four expressions of Kummer's solution `w₃`, the first solution at `1`: the regularized form
of **DLMF 15.10.13**. Off the slit plane, that is for `z ≤ 0`, all are `0`. -/
theorem regularizedGaussHypergeometric_kummer_w3 (a b c z : ℂ) :
    regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (a + b - c + 1) (1 - z) ∧
      regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a + b - c + 1) (1 - z⁻¹) ∧
      regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (-b) * regularizedGaussHypergeometric b (b - c + 1) (a + b - c + 1) (1 - z⁻¹) := by
  have h := regularizedGaussHypergeometric_one_sub a b (a + b - c + 1) z
  rwa [show a + b - c + 1 - a - b = 1 - c by ring, show a + b - c + 1 - b = a - c + 1 by ring,
    show a + b - c + 1 - a = b - c + 1 by ring] at h

/-- The four expressions of Kummer's solution `w₄`, the second solution at `1`: the regularized form
of **DLMF 15.10.14**. Off the slit plane, that is for `z ≤ 0`, all are `0`. -/
theorem regularizedGaussHypergeometric_kummer_w4 (a b c z : ℂ) :
    (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (1 - c) * (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (1 - a) (1 - b) (c - a - b + 1) (1 - z) ∧
      (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (a - c) * (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (1 - a) (c - a - b + 1) (1 - z⁻¹) ∧
      (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (b - c) * (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - b) (1 - b) (c - a - b + 1) (1 - z⁻¹) := by
  have h := regularizedGaussHypergeometric_one_sub (c - a) (c - b) (c - a - b + 1) z
  rw [show c - a - b + 1 - (c - a) = 1 - b by ring, show c - a - b + 1 - (c - b) = 1 - a by ring,
    show 1 - b - (c - b) = 1 - c by ring, neg_sub, neg_sub] at h
  exact ⟨by linear_combination (1 - z) ^ (c - a - b) * h.1,
    by linear_combination (1 - z) ^ (c - a - b) * h.2.1,
    by linear_combination (1 - z) ^ (c - a - b) * h.2.2⟩

/-- The four expressions of Kummer's solution `w₅`, the first solution at `∞`: the regularized form
of **DLMF 15.10.15** for `-z` in the slit plane, normalized by the powers of `-z` in place of the
phase factors and the powers of `z`. The expressions of `w₆` are obtained by interchanging `a` and
`b`. -/
theorem regularizedGaussHypergeometric_kummer_w5 (a b c : ℂ) {z : ℂ} (hz : -z ∈ slitPlane) :
    (-z) ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
        (-z) ^ (b - c) * (1 - z) ^ (c - a - b) *
          regularizedGaussHypergeometric (1 - b) (c - b) (a - b + 1) z⁻¹ ∧
      (-z) ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
        (1 - z) ^ (-a) * regularizedGaussHypergeometric a (c - b) (a - b + 1) (1 - z)⁻¹ ∧
      (-z) ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
        (-z) ^ (1 - c) * (1 - z) ^ (c - a - 1) *
          regularizedGaussHypergeometric (1 - b) (a - c + 1) (a - b + 1) (1 - z)⁻¹ := by
  have hz₀ : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have harg : z⁻¹ / (z⁻¹ - 1) = (1 - z)⁻¹ := by
    rw [← mul_div_mul_left _ _ hz₀, mul_sub, mul_inv_cancel₀ hz₀, mul_one, one_div]
  -- the powers of `1 - z⁻¹` in the expressions of `w₁` at `z⁻¹` split into powers of `-z` and
  -- `1 - z`
  have hpow {p q r : ℂ} (hr : r + p = q) :
      (-z) ^ q * (1 - z⁻¹) ^ p = (-z) ^ r * (1 - z) ^ p := by
    rw [← hr, cpow_add _ _ (slitPlane_ne_zero hz), mul_assoc, neg_cpow_mul_one_sub_inv_cpow hz]
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w1 a (a - c + 1) (a - b + 1)
    (one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz)
  rw [show a - b + 1 - a = 1 - b by ring, show a - b + 1 - (a - c + 1) = c - b by ring] at h₁
  rw [harg, show a - b + 1 - (a - c + 1) = c - b by ring] at h₂
  rw [harg, show a - b + 1 - a = 1 - b by ring] at h₃
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁, ← mul_assoc, hpow (r := b - c) (by ring), show 1 - b - (a - c + 1) = c - a - b by ring]
  · rw [h₂, ← mul_assoc, neg_cpow_mul_one_sub_inv_cpow hz]
  · rw [h₃, ← mul_assoc, hpow (r := 1 - c) (by ring), neg_add', neg_sub]

/-! ### The solutions `w₁` to `w₄` -/

/-- **DLMF 15.10.11**: the four expressions of Kummer's solution `w₁`. At a lower parameter
`c = 0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w1 (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b c z =
        (1 - z) ^ (c - a - b) * gaussHypergeometric (c - a) (c - b) c z ∧
      gaussHypergeometric a b c z =
        (1 - z) ^ (-a) * gaussHypergeometric a (c - b) c (z / (z - 1)) ∧
      gaussHypergeometric a b c z =
        (1 - z) ^ (-b) * gaussHypergeometric (c - a) b c (z / (z - 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w1 a b c hz
  simp only [gaussHypergeometric_def]
  exact ⟨by linear_combination Gamma c * h₁, by linear_combination Gamma c * h₂,
    by linear_combination Gamma c * h₃⟩

/-- **DLMF 15.10.12**: the four expressions of Kummer's solution `w₂`, the second solution at `0`.
Where `2 - c` is one of `0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w2 (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - a - b) * gaussHypergeometric (1 - a) (1 - b) (2 - c) z ∧
      z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - a - 1) *
          gaussHypergeometric (a - c + 1) (1 - b) (2 - c) (z / (z - 1)) ∧
      z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z =
        z ^ (1 - c) * (1 - z) ^ (c - b - 1) *
          gaussHypergeometric (1 - a) (b - c + 1) (2 - c) (z / (z - 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w2 a b c hz
  simp only [gaussHypergeometric_def]
  exact ⟨by linear_combination Gamma (2 - c) * h₁, by linear_combination Gamma (2 - c) * h₂,
    by linear_combination Gamma (2 - c) * h₃⟩

/-- **DLMF 15.10.13**: the four expressions of Kummer's solution `w₃`, the first solution at `1`.
Where `a + b - c + 1` is one of `0, -1, -2, …`, or `z ≤ 0`, all are `0`. -/
theorem gaussHypergeometric_kummer_w3 (a b c z : ℂ) :
    gaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (a + b - c + 1) (1 - z) ∧
      gaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (-a) * gaussHypergeometric a (a - c + 1) (a + b - c + 1) (1 - z⁻¹) ∧
      gaussHypergeometric a b (a + b - c + 1) (1 - z) =
        z ^ (-b) * gaussHypergeometric b (b - c + 1) (a + b - c + 1) (1 - z⁻¹) := by
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w3 a b c z
  simp only [gaussHypergeometric_def]
  exact ⟨by linear_combination Gamma (a + b - c + 1) * h₁,
    by linear_combination Gamma (a + b - c + 1) * h₂,
    by linear_combination Gamma (a + b - c + 1) * h₃⟩

/-- **DLMF 15.10.14**: the four expressions of Kummer's solution `w₄`, the second solution at `1`.
Where `c - a - b + 1` is one of `0, -1, -2, …`, or `z ≤ 0`, all are `0`. -/
theorem gaussHypergeometric_kummer_w4 (a b c z : ℂ) :
    (1 - z) ^ (c - a - b) * gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (1 - c) * (1 - z) ^ (c - a - b) *
          gaussHypergeometric (1 - a) (1 - b) (c - a - b + 1) (1 - z) ∧
      (1 - z) ^ (c - a - b) * gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (a - c) * (1 - z) ^ (c - a - b) *
          gaussHypergeometric (c - a) (1 - a) (c - a - b + 1) (1 - z⁻¹) ∧
      (1 - z) ^ (c - a - b) * gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) =
        z ^ (b - c) * (1 - z) ^ (c - a - b) *
          gaussHypergeometric (c - b) (1 - b) (c - a - b + 1) (1 - z⁻¹) := by
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w4 a b c z
  simp only [gaussHypergeometric_def]
  exact ⟨by linear_combination Gamma (c - a - b + 1) * h₁,
    by linear_combination Gamma (c - a - b + 1) * h₂,
    by linear_combination Gamma (c - a - b + 1) * h₃⟩

/-! ### The solutions `w₅` and `w₆` in the two half-planes -/

/-- **DLMF 15.10.15**: the four expressions of Kummer's solution `w₅`, the first solution at `∞`,
agree on the upper half-plane. Where `a - b + 1` is one of `0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w5_of_im_pos (a b c : ℂ) {z : ℂ} (hz : 0 < z.im) :
    let w := exp (a * π * I) * z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹
    w = exp ((c - b) * π * I) * z ^ (b - c) * (1 - z) ^ (c - a - b) *
        gaussHypergeometric (1 - b) (c - b) (a - b + 1) z⁻¹ ∧
      w = (1 - z) ^ (-a) * gaussHypergeometric a (c - b) (a - b + 1) (1 - z)⁻¹ ∧
      w = exp ((c - 1) * π * I) * z ^ (1 - c) * (1 - z) ^ (c - a - 1) *
        gaussHypergeometric (1 - b) (a - c + 1) (a - b + 1) (1 - z)⁻¹ := by
  have hpow {p q : ℂ} (hpq : -q = p) : exp (p * π * I) * z ^ q = (-z) ^ q := by
    rw [TauCeti.neg_cpow_of_arg_pos (arg_pos_of_im_pos hz), ← hpq, neg_mul, neg_mul]
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w5 a b c (z := z)
    (mem_slitPlane_iff.mpr (.inr (by simpa using hz.ne')))
  simp only [gaussHypergeometric_def, hpow (neg_neg a), hpow (neg_sub b c), hpow (neg_sub 1 c)]
  exact ⟨by linear_combination Gamma (a - b + 1) * h₁,
    by linear_combination Gamma (a - b + 1) * h₂,
    by linear_combination Gamma (a - b + 1) * h₃⟩

/-- The counterpart of **DLMF 15.10.15** on the lower half-plane: the four expressions of Kummer's
solution `w₅` agree there when `i` is replaced by `-i` in the phase factors. Where `a - b + 1`
is one of `0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w5_of_im_neg (a b c : ℂ) {z : ℂ} (hz : z.im < 0) :
    let w := exp (-(a * π * I)) * z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹
    w = exp (-((c - b) * π * I)) * z ^ (b - c) * (1 - z) ^ (c - a - b) *
        gaussHypergeometric (1 - b) (c - b) (a - b + 1) z⁻¹ ∧
      w = (1 - z) ^ (-a) * gaussHypergeometric a (c - b) (a - b + 1) (1 - z)⁻¹ ∧
      w = exp (-((c - 1) * π * I)) * z ^ (1 - c) * (1 - z) ^ (c - a - 1) *
        gaussHypergeometric (1 - b) (a - c + 1) (a - b + 1) (1 - z)⁻¹ := by
  have hpow {p q : ℂ} (hpq : -q = p) : exp (-(p * π * I)) * z ^ q = (-z) ^ q := by
    rw [TauCeti.neg_cpow_of_arg_nonpos (arg_neg_iff.mpr hz).le, ← hpq, neg_mul, neg_mul, neg_neg]
  obtain ⟨h₁, h₂, h₃⟩ := regularizedGaussHypergeometric_kummer_w5 a b c (z := z)
    (mem_slitPlane_iff.mpr (.inr (by simpa using hz.ne)))
  simp only [gaussHypergeometric_def, hpow (neg_neg a), hpow (neg_sub b c), hpow (neg_sub 1 c)]
  exact ⟨by linear_combination Gamma (a - b + 1) * h₁,
    by linear_combination Gamma (a - b + 1) * h₂,
    by linear_combination Gamma (a - b + 1) * h₃⟩

/-- **DLMF 15.10.16**: the four expressions of Kummer's solution `w₆`, the second solution at `∞`,
agree on the upper half-plane. Where `b - a + 1` is one of `0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w6_of_im_pos (a b c : ℂ) {z : ℂ} (hz : 0 < z.im) :
    let w := exp (b * π * I) * z ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹
    w = exp ((c - a) * π * I) * z ^ (a - c) * (1 - z) ^ (c - a - b) *
        gaussHypergeometric (1 - a) (c - a) (b - a + 1) z⁻¹ ∧
      w = (1 - z) ^ (-b) * gaussHypergeometric b (c - a) (b - a + 1) (1 - z)⁻¹ ∧
      w = exp ((c - 1) * π * I) * z ^ (1 - c) * (1 - z) ^ (c - b - 1) *
        gaussHypergeometric (1 - a) (b - c + 1) (b - a + 1) (1 - z)⁻¹ := by
  rw [sub_right_comm c a b]
  exact gaussHypergeometric_kummer_w5_of_im_pos b a c hz

/-- The counterpart of **DLMF 15.10.16** on the lower half-plane: the four expressions of Kummer's
solution `w₆` agree there when `i` is replaced by `-i` in the phase factors. Where `b - a + 1`
is one of `0, -1, -2, …` all are `0`. -/
theorem gaussHypergeometric_kummer_w6_of_im_neg (a b c : ℂ) {z : ℂ} (hz : z.im < 0) :
    let w := exp (-(b * π * I)) * z ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹
    w = exp (-((c - a) * π * I)) * z ^ (a - c) * (1 - z) ^ (c - a - b) *
        gaussHypergeometric (1 - a) (c - a) (b - a + 1) z⁻¹ ∧
      w = (1 - z) ^ (-b) * gaussHypergeometric b (c - a) (b - a + 1) (1 - z)⁻¹ ∧
      w = exp (-((c - 1) * π * I)) * z ^ (1 - c) * (1 - z) ^ (c - b - 1) *
        gaussHypergeometric (1 - a) (b - c + 1) (b - a + 1) (1 - z)⁻¹ := by
  rw [sub_right_comm c a b]
  exact gaussHypergeometric_kummer_w5_of_im_neg b a c hz

end Complex
