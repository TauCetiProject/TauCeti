/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Hankel
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted

/-!
# Recurrences of the spherical Bessel functions

This file proves the recurrence relations of DLMF 10.51 for the seven spherical Bessel functions,
for `z ≠ 0`, and also at `z = 0` in the cases listed below. With `n ∈ ℕ` shifted so that no index
is negative, let `f_n` be any of `j_n`, `y_n`, `h⁽¹⁾_n`, `h⁽²⁾_n`. Then (DLMF 10.51.1–10.51.3)

`f_n(z) + f_{n+2}(z) = ((2n + 3)/z) f_{n+1}(z)`,
`(n + 1) f_n(z) − (n + 2) f_{n+2}(z) = (2n + 3) f′_{n+1}(z)`,
`f′_n(z) = (n/z) f_n(z) − f_{n+1}(z)`,   `f′_{n+1}(z) = f_n(z) − ((n + 2)/z) f_{n+1}(z)`,
`(z⁻¹ d/dz)ᵏ (z^{n+k+1} f_{n+k}(z)) = z^{n+1} f_n(z)`,
`(z⁻¹ d/dz)ᵏ (z^{−n} f_n(z)) = (−1)ᵏ z^{−n−k} f_{n+k}(z)`.

For `g_n` any of `i⁽¹⁾_n`, `i⁽²⁾_n`, `(−1)ⁿ k_n` the same holds with the signs of DLMF
10.51.4–10.51.6: `g_n − g_{n+2} = ((2n + 3)/z) g_{n+1}`,
`(n + 1) g_n + (n + 2) g_{n+2} = (2n + 3) g′_{n+1}`, `g′_n = (n/z) g_n + g_{n+1}`,
`g′_{n+1} = g_n − ((n + 2)/z) g_{n+1}`, and the factor `(−1)ᵏ` disappears from the second ladder
relation. For `k_n` itself the factor `(−1)ⁿ` is absorbed into the statements.

The ladder relations are the form in which the closed forms of the spherical Bessel functions
are obtained from those of order zero (Rayleigh's formulas, DLMF 10.49.14–10.49.16), and the
three-term recurrences carry the explicit finite sums of DLMF 10.49 from `n` to `n + 1`. As for
`J_ν` (`Complex.iterate_inv_mul_deriv_cpow_mul_besselJ`), the operator `z⁻¹ d/dz` is written
`fun f w => w⁻¹ * deriv f w`, and its `k`-th power is a `Nat.iterate`.

The hypothesis `z ≠ 0` is dropped in the following cases: the ladder relations hold at `0` through
the junk values of `0⁻¹` and of negative powers of `0`, the three-term recurrences of `y_n` and
`i⁽²⁾_n` hold there because all their values at `0` are `0`, and the second forms for the entire
functions `j_n` and `i⁽¹⁾_n` hold there by continuity.

## Implementation notes

The proofs work with the series directly. All four series-defined functions are, up to a
constant factor, of the form `G_m(z) = (z/2)^m 𝐅(m + 3/2, s (z/2)²)` with `m ∈ ℤ` and `s = ∓1`,
where `𝐅(b, x)` is the regularized `₀F₁(; b; x)`. Its derivative `𝐅′(b, ·) = 𝐅(b + 1, ·)` and the
contiguous relation `𝐅(b, x) = b 𝐅(b + 1, x) + x 𝐅(b + 2, x)` give, for `z ≠ 0`,

`G′_m(z) = (m/z) G_m(z) + s G_{m+1}(z)`,   `G_{m−1}(z) = ((2m + 1)/z) G_m(z) + s G_{m+1}(z)`.

With `m = n` this is the pair of recurrences for `j_n` and `i⁽¹⁾_n`, and with `m = −n − 1` the
pair for `y_n` and `i⁽²⁾_n`. Every other identity follows from such a pair, and the pairs pass to
the linear combinations `h⁽¹⁾_n`, `h⁽²⁾_n` and `(−1)ⁿ k_n`.

## Main results

* `Complex.sphericalBesselJ_add_sphericalBesselJ_add_two`,
  `Complex.mul_sphericalBesselJ_sub_mul_sphericalBesselJ_add_two`,
  `Complex.hasDerivAt_sphericalBesselJ`, `Complex.hasDerivAt_sphericalBesselJ'`,
  `Complex.iterate_inv_mul_deriv_pow_mul_sphericalBesselJ`,
  `Complex.iterate_inv_mul_deriv_zpow_neg_mul_sphericalBesselJ`: DLMF 10.51.1–10.51.3 for `j_n`,
  and the analogues for `y_n`, `h⁽¹⁾_n` and `h⁽²⁾_n`;
* `Complex.modifiedSphericalBesselI1_sub_modifiedSphericalBesselI1_add_two`,
  `Complex.mul_modifiedSphericalBesselI1_add_mul_modifiedSphericalBesselI1_add_two`,
  `Complex.hasDerivAt_modifiedSphericalBesselI1`, `Complex.hasDerivAt_modifiedSphericalBesselI1'`,
  `Complex.iterate_inv_mul_deriv_pow_mul_modifiedSphericalBesselI1`,
  `Complex.iterate_inv_mul_deriv_zpow_neg_mul_modifiedSphericalBesselI1`: DLMF 10.51.4–10.51.6
  for `i⁽¹⁾_n`, and the analogues for `i⁽²⁾_n` and `k_n`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.51, <https://dlmf.nist.gov/10.51>.
-/

public section

open scoped Real

namespace Complex

/-! ### The common series and its recurrences -/

/-- The series `G_m(z) = (z/2)^m 𝐅(m + 3/2, s (z/2)²)`, of which `j_n`, `y_n`, `i⁽¹⁾_n` and
`i⁽²⁾_n` are constant multiples, with `m = n` or `m = −n − 1` and `s = ∓1`. -/
private noncomputable def sphericalSeries (s : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (z / 2) ^ m * regularizedHGFun 0 {(m : ℂ) + 3 / 2} (s * (z / 2) ^ 2)

/-- `G′_m(z) = (m/z) G_m(z) + s G_{m+1}(z)` for `z ≠ 0`. -/
private theorem hasDerivAt_sphericalSeries (s : ℂ) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalSeries s m)
      (m / z * sphericalSeries s m z + s * sphericalSeries s (m + 1) z) z := by
  have h := hasDerivAt_mul_zpow_mul_regularizedHGFun 1 ((m : ℂ) + 3 / 2) s m hz
  rw [show (m : ℂ) + 3 / 2 + 1 = ((m + 1 : ℤ) : ℂ) + 3 / 2 by push_cast; ring] at h
  unfold sphericalSeries
  simpa only [one_mul] using h

/-- `G_{m−1}(z) = ((2m + 1)/z) G_m(z) + s G_{m+1}(z)` for `z ≠ 0`, the contiguous relation of
`₀F₁`. -/
private theorem sphericalSeries_sub_one (s : ℂ) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    sphericalSeries s (m - 1) z =
      (2 * m + 1) / z * sphericalSeries s m z + s * sphericalSeries s (m + 1) z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (((m - 1 : ℤ) : ℂ) + 3 / 2)
    (s * (z / 2) ^ 2)
  rw [show ((m - 1 : ℤ) : ℂ) + 3 / 2 + 1 = (m : ℂ) + 3 / 2 by push_cast; ring,
    show ((m - 1 : ℤ) : ℂ) + 3 / 2 + 2 = ((m + 1 : ℤ) : ℂ) + 3 / 2 by push_cast; ring] at hc
  simp only [sphericalSeries]
  rw [hc, zpow_sub_one₀ hz2, zpow_add_one₀ hz2]
  push_cast
  field_simp
  ring

/-! ### Families satisfying the spherical recurrences -/

/-- A family `f_n` satisfies the spherical recurrences with sign `σ` if, off `0`,
`f′_n = (n/z) f_n − σ f_{n+1}` and `f_n + σ f_{n+2} = ((2n + 3)/z) f_{n+1}`. The sign is `1` for
`j_n`, `y_n`, `h⁽¹⁾_n`, `h⁽²⁾_n`, and `−1` for `i⁽¹⁾_n`, `i⁽²⁾_n`, `(−1)ⁿ k_n`. -/
private structure IsSphericalFamily (f : ℕ → ℂ → ℂ) (σ : ℂ) : Prop where
  hasDerivAt : ∀ n, ∀ w ≠ 0, HasDerivAt (f n) (n / w * f n w - σ * f (n + 1) w) w
  recurrence : ∀ n, ∀ w ≠ 0, f n w + σ * f (n + 2) w = (2 * n + 3) / w * f (n + 1) w

namespace IsSphericalFamily

variable {f : ℕ → ℂ → ℂ} {σ : ℂ}

private theorem of_eq {g : ℕ → ℂ → ℂ} {τ : ℂ} (hf : IsSphericalFamily f σ)
    (hg : ∀ n w, g n w = f n w) (hτ : τ = σ) : IsSphericalFamily g τ := by
  obtain rfl : g = f := funext fun n => funext (hg n)
  exact hτ ▸ hf

/-- The spherical recurrences pass to linear combinations with constant coefficients. -/
private theorem linearCombination {g h : ℕ → ℂ → ℂ} (hf : IsSphericalFamily f σ)
    (hg : IsSphericalFamily g σ) (a b : ℂ) (hh : ∀ n w, h n w = a * f n w + b * g n w) :
    IsSphericalFamily h σ := by
  obtain rfl : h = fun n w => a * f n w + b * g n w := funext fun n => funext (hh n)
  refine ⟨fun n w hw => ?_, fun n w hw => ?_⟩
  · exact (((hf.hasDerivAt n w hw).const_mul a).add
      ((hg.hasDerivAt n w hw).const_mul b)).congr_deriv (by ring)
  · linear_combination a * hf.recurrence n w hw + b * hg.recurrence n w hw

/-- `f′_{n+1} = f_n − ((n + 2)/z) f_{n+1}`. -/
private theorem hasDerivAt_succ (hf : IsSphericalFamily f σ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (f (n + 1)) (f n z - (n + 2) / z * f (n + 1) z) z :=
  (hf.hasDerivAt (n + 1) z hz).congr_deriv (by push_cast; linear_combination -hf.recurrence n z hz)

/-- `(n + 1) f_n − σ (n + 2) f_{n+2} = (2n + 3) f′_{n+1}`. -/
private theorem mul_sub_mul (hf : IsSphericalFamily f σ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * f n z - σ * (n + 2) * f (n + 2) z = (2 * n + 3) * deriv (f (n + 1)) z := by
  rw [(hf.hasDerivAt_succ n hz).deriv]
  linear_combination -(n + 2 : ℂ) * hf.recurrence n z hz

/-- If every `f_n` is entire, then `(n + 1) f_n − σ (n + 2) f_{n+2} = (2n + 3) f′_{n+1}` also holds
at `0`, by continuity. -/
private theorem mul_sub_mul_of_analyticAt (hf : IsSphericalFamily f σ)
    (ha : ∀ m w, AnalyticAt ℂ (f m) w) (n : ℕ) (z : ℂ) :
    (n + 1) * f n z - σ * (n + 2) * f (n + 2) z = (2 * n + 3) * deriv (f (n + 1)) z := by
  have hc : ∀ m, Continuous (f m) := fun m =>
    continuous_iff_continuousAt.2 fun w => (ha m w).continuousAt
  have hc' : Continuous (deriv (f (n + 1))) :=
    continuous_iff_continuousAt.2 fun w => (ha (n + 1) w).deriv.continuousAt
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0)
    ((continuous_const.mul (hc n)).sub (continuous_const.mul (hc (n + 2))))
    (continuous_const.mul hc') fun w hw => hf.mul_sub_mul n hw) z

/-- `(z⁻¹ d/dz)ᵏ (z^{n+k+1} f_{n+k}) = z^{n+1} f_n`, at every `z`. -/
private theorem iterate_pow_mul (hf : IsSphericalFamily f σ) (n k : ℕ) (z : ℂ) :
    (fun (g : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv g w)^[k] (fun w => w ^ (n + k + 1) * f (n + k) w) z =
      z ^ (n + 1) * f n z := by
  induction k generalizing n z with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Function.iterate_succ_apply']
    have hidx : n + (k + 1) = n + 1 + k := by omega
    have hd : HasDerivAt (fun w => w ^ (n + 1 + 1) * f (n + 1) w) (z ^ (n + 1 + 1) * f n z) z := by
      refine ((hasDerivAt_pow (n + 1 + 1) z).mul (hf.hasDerivAt_succ n hz)).congr_deriv ?_
      simp only [add_tsub_cancel_right]
      push_cast
      field_simp
      ring
    have heq : (fun (g : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv g w)^[k]
        (fun w => w ^ (n + 1 + k + 1) * f (n + 1 + k) w) =
          fun w => w ^ (n + 1 + 1) * f (n + 1) w := funext fun w => ih (n + 1) w
    rw [Function.iterate_succ_apply', hidx, heq, hd.deriv]
    field_simp
    ring

/-- `(z⁻¹ d/dz)ᵏ (z^{−n} f_n) = (−σ)ᵏ z^{−n−k} f_{n+k}`, at every `z`. -/
private theorem iterate_zpow_neg_mul (hf : IsSphericalFamily f σ) (n k : ℕ) (z : ℂ) :
    (fun (g : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv g w)^[k] (fun w => w ^ (-(n : ℤ)) * f n w) z =
      (-σ) ^ k * z ^ (-(n : ℤ) - k) * f (n + k) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [zero_zpow _ (by omega)]
      simp [Function.iterate_succ_apply']
    have hd : HasDerivAt (fun w => (-σ) ^ k * w ^ (-(n : ℤ) - k) * f (n + k) w)
        ((-σ) ^ k * (-σ) * z ^ (-(n : ℤ) - k) * f (n + k + 1) z) z := by
      refine (((hasDerivAt_zpow (-(n : ℤ) - k) z (Or.inl hz)).const_mul ((-σ) ^ k)).mul
        (hf.hasDerivAt (n + k) z hz)).congr_deriv ?_
      rw [zpow_sub_one₀ hz]
      push_cast
      field_simp
      ring
    have heq : (fun (g : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv g w)^[k]
        (fun w => w ^ (-(n : ℤ)) * f n w) =
          fun w => (-σ) ^ k * w ^ (-(n : ℤ) - k) * f (n + k) w := funext ih
    rw [Function.iterate_succ_apply', heq, hd.deriv,
      show -(n : ℤ) - ((k + 1 : ℕ) : ℤ) = -(n : ℤ) - k - 1 by push_cast; ring,
      zpow_sub_one₀ hz, ← add_assoc, pow_succ]
    ring

end IsSphericalFamily

/-- The families `c G_n` satisfy the spherical recurrences with sign `−s`. -/
private theorem isSphericalFamily_sphericalSeries (c s : ℂ) :
    IsSphericalFamily (fun n w => c * sphericalSeries s n w) (-s) := by
  refine ⟨fun n w hw => ?_, fun n w hw => ?_⟩
  · refine ((hasDerivAt_sphericalSeries s n hw).const_mul c).congr_deriv ?_
    push_cast
    ring
  · have h := sphericalSeries_sub_one s ((n + 1 : ℕ) : ℤ) hw
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring] at h
    rw [h]
    push_cast
    ring

/-- The families `c sⁿ⁺¹ G_{−n−1}` satisfy the spherical recurrences with sign `−s`, when
`s² = 1`. -/
private theorem isSphericalFamily_sphericalSeries_neg (c s : ℂ) (hs : s ^ 2 = 1) :
    IsSphericalFamily (fun n w => c * s ^ (n + 1) * sphericalSeries s (-((n : ℤ) + 1)) w)
      (-s) := by
  refine ⟨fun n w hw => ?_, fun n w hw => ?_⟩
  · have h := sphericalSeries_sub_one s (-((n : ℤ) + 1)) hw
    rw [show -((n : ℤ) + 1) - 1 = -((n : ℤ) + 1 + 1) by ring,
      show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at h
    refine ((hasDerivAt_sphericalSeries s (-((n : ℤ) + 1)) hw).const_mul
      (c * s ^ (n + 1))).congr_deriv ?_
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring]
    push_cast at h ⊢
    linear_combination (-(c * s ^ (n + 1)) * ((-2 * (n : ℂ) - 1) / w *
      sphericalSeries s (-((n : ℤ) + 1)) w + s * sphericalSeries s (-(n : ℤ)) w)) * hs -
      c * s ^ (n + 3) * h
  · have h := sphericalSeries_sub_one s (-((n : ℤ) + 1 + 1)) hw
    rw [show -((n : ℤ) + 1 + 1) - 1 = -((n : ℤ) + 2 + 1) by ring,
      show -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) by ring] at h
    push_cast at h ⊢
    linear_combination (-(c * s ^ (n + 1) * (s ^ 2 + 1)) * sphericalSeries s (-((n : ℤ) + 1)) w +
      (2 * n + 3) / w * c * s ^ (n + 2) * sphericalSeries s (-((n : ℤ) + 1 + 1)) w) * hs -
      c * s ^ (n + 4) * h

/-! ### The seven spherical Bessel functions as families -/

private theorem isSphericalFamily_sphericalBesselJ : IsSphericalFamily sphericalBesselJ 1 :=
  (isSphericalFamily_sphericalSeries ((Real.sqrt Real.pi : ℂ) / 2) (-1)).of_eq
    (fun n w => by simp only [sphericalBesselJ_def, sphericalSeries, zpow_natCast,
      Int.cast_natCast, neg_one_mul]; ring) (neg_neg 1).symm

private theorem isSphericalFamily_sphericalBesselY : IsSphericalFamily sphericalBesselY 1 :=
  (isSphericalFamily_sphericalSeries_neg ((Real.sqrt Real.pi : ℂ) / 2) (-1) (by norm_num)).of_eq
    (fun n w => by
      rw [sphericalBesselY_def, sphericalSeries, neg_one_mul,
        show (((-((n : ℤ) + 1)) : ℤ) : ℂ) + 3 / 2 = 1 / 2 - n by push_cast; ring]
      ring) (neg_neg 1).symm

private theorem isSphericalFamily_modifiedSphericalBesselI1 :
    IsSphericalFamily modifiedSphericalBesselI1 (-1) :=
  (isSphericalFamily_sphericalSeries ((Real.sqrt Real.pi : ℂ) / 2) 1).of_eq
    (fun n w => by simp only [modifiedSphericalBesselI1_def, sphericalSeries, zpow_natCast,
      Int.cast_natCast, one_mul]; ring) rfl

private theorem isSphericalFamily_modifiedSphericalBesselI2 :
    IsSphericalFamily modifiedSphericalBesselI2 (-1) :=
  (isSphericalFamily_sphericalSeries_neg ((Real.sqrt Real.pi : ℂ) / 2) 1 (by norm_num)).of_eq
    (fun n w => by
      rw [modifiedSphericalBesselI2_def, sphericalSeries, one_mul, one_pow,
        show (((-((n : ℤ) + 1)) : ℤ) : ℂ) + 3 / 2 = 1 / 2 - n by push_cast; ring]
      ring) rfl

private theorem isSphericalFamily_sphericalHankelH1 : IsSphericalFamily sphericalHankelH1 1 :=
  isSphericalFamily_sphericalBesselJ.linearCombination isSphericalFamily_sphericalBesselY 1 I
    fun n w => by rw [sphericalHankelH1_def, one_mul]

private theorem isSphericalFamily_sphericalHankelH2 : IsSphericalFamily sphericalHankelH2 1 :=
  isSphericalFamily_sphericalBesselJ.linearCombination isSphericalFamily_sphericalBesselY 1 (-I)
    fun n w => by rw [sphericalHankelH2_def]; ring

/-- `(−1)ⁿ k_n = −(π/2) i⁽¹⁾_n + (π/2) i⁽²⁾_n` is a family with sign `−1`. -/
private theorem isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK :
    IsSphericalFamily (fun n w => (-1) ^ n * modifiedSphericalBesselK n w) (-1) :=
  isSphericalFamily_modifiedSphericalBesselI1.linearCombination
    isSphericalFamily_modifiedSphericalBesselI2 (-((π : ℂ) / 2)) ((π : ℂ) / 2) fun n w => by
      rw [modifiedSphericalBesselK_def]
      linear_combination (-((π : ℂ) / 2) * (modifiedSphericalBesselI1 n w -
        modifiedSphericalBesselI2 n w)) * TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-! ### Recurrences of `j_n` -/

/-- `j_n(z) + j_{n+2}(z) = ((2n + 3)/z) j_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.1). -/
theorem sphericalBesselJ_add_sphericalBesselJ_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z + sphericalBesselJ (n + 2) z =
      (2 * n + 3) / z * sphericalBesselJ (n + 1) z := by
  linear_combination isSphericalFamily_sphericalBesselJ.recurrence n z hz

/-- `(n + 1) j_n(z) − (n + 2) j_{n+2}(z) = (2n + 3) j′_{n+1}(z)` (DLMF 10.51.1), at
every `z`, including `0`. -/
theorem mul_sphericalBesselJ_sub_mul_sphericalBesselJ_add_two (n : ℕ) (z : ℂ) :
    (n + 1) * sphericalBesselJ n z - (n + 2) * sphericalBesselJ (n + 2) z =
      (2 * n + 3) * deriv (sphericalBesselJ (n + 1)) z := by
  linear_combination
    isSphericalFamily_sphericalBesselJ.mul_sub_mul_of_analyticAt analyticAt_sphericalBesselJ n z

/-- `j′_n(z) = (n/z) j_n(z) − j_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalBesselJ (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselJ n)
      (n / z * sphericalBesselJ n z - sphericalBesselJ (n + 1) z) z :=
  (isSphericalFamily_sphericalBesselJ.hasDerivAt n z hz).congr_deriv (by ring)

/-- `j′_{n+1}(z) = j_n(z) − ((n + 2)/z) j_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalBesselJ' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselJ (n + 1))
      (sphericalBesselJ n z - (n + 2) / z * sphericalBesselJ (n + 1) z) z :=
  isSphericalFamily_sphericalBesselJ.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} j_{n+k}(z)) = z^{n+1} j_n(z)` (DLMF 10.51.3), at
every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_sphericalBesselJ (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * sphericalBesselJ (n + k) w) z =
        z ^ (n + 1) * sphericalBesselJ n z :=
  isSphericalFamily_sphericalBesselJ.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} j_n(z)) = (−1)ᵏ z^{−n−k} j_{n+k}(z)` (DLMF 10.51.3), at
every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_sphericalBesselJ (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * sphericalBesselJ n w) z =
        (-1) ^ k * z ^ (-(n : ℤ) - k) * sphericalBesselJ (n + k) z :=
  isSphericalFamily_sphericalBesselJ.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `y_n` -/

/-- `y_n(z) + y_{n+2}(z) = ((2n + 3)/z) y_{n+1}(z)` (DLMF 10.51.1), at every `z`, including `0`,
where every `y_m` takes the junk value `0`. -/
theorem sphericalBesselY_add_sphericalBesselY_add_two (n : ℕ) (z : ℂ) :
    sphericalBesselY n z + sphericalBesselY (n + 2) z =
      (2 * n + 3) / z * sphericalBesselY (n + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : ∀ m, sphericalBesselY m 0 = 0 := fun m => by
      rw [sphericalBesselY_def, zero_div, zero_zpow _ (by omega)]
      simp
    simp [h0]
  linear_combination isSphericalFamily_sphericalBesselY.recurrence n z hz

/-- `(n + 1) y_n(z) − (n + 2) y_{n+2}(z) = (2n + 3) y′_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.1). -/
theorem mul_sphericalBesselY_sub_mul_sphericalBesselY_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * sphericalBesselY n z - (n + 2) * sphericalBesselY (n + 2) z =
      (2 * n + 3) * deriv (sphericalBesselY (n + 1)) z := by
  linear_combination isSphericalFamily_sphericalBesselY.mul_sub_mul n hz

/-- `y′_n(z) = (n/z) y_n(z) − y_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalBesselY (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselY n)
      (n / z * sphericalBesselY n z - sphericalBesselY (n + 1) z) z :=
  (isSphericalFamily_sphericalBesselY.hasDerivAt n z hz).congr_deriv (by ring)

/-- `y′_{n+1}(z) = y_n(z) − ((n + 2)/z) y_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalBesselY' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalBesselY (n + 1))
      (sphericalBesselY n z - (n + 2) / z * sphericalBesselY (n + 1) z) z :=
  isSphericalFamily_sphericalBesselY.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} y_{n+k}(z)) = z^{n+1} y_n(z)` (DLMF 10.51.3), at
every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_sphericalBesselY (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * sphericalBesselY (n + k) w) z =
        z ^ (n + 1) * sphericalBesselY n z :=
  isSphericalFamily_sphericalBesselY.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} y_n(z)) = (−1)ᵏ z^{−n−k} y_{n+k}(z)` (DLMF 10.51.3), at
every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_sphericalBesselY (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * sphericalBesselY n w) z =
        (-1) ^ k * z ^ (-(n : ℤ) - k) * sphericalBesselY (n + k) z :=
  isSphericalFamily_sphericalBesselY.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `h⁽¹⁾_n` -/

/-- `h⁽¹⁾_n(z) + h⁽¹⁾_{n+2}(z) = ((2n + 3)/z) h⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.1). -/
theorem sphericalHankelH1_add_sphericalHankelH1_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH1 n z + sphericalHankelH1 (n + 2) z =
      (2 * n + 3) / z * sphericalHankelH1 (n + 1) z := by
  linear_combination isSphericalFamily_sphericalHankelH1.recurrence n z hz

/-- `(n + 1) h⁽¹⁾_n(z) − (n + 2) h⁽¹⁾_{n+2}(z) = (2n + 3) h⁽¹⁾′_{n+1}(z)` for `z ≠ 0` (DLMF
10.51.1). -/
theorem mul_sphericalHankelH1_sub_mul_sphericalHankelH1_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * sphericalHankelH1 n z - (n + 2) * sphericalHankelH1 (n + 2) z =
      (2 * n + 3) * deriv (sphericalHankelH1 (n + 1)) z := by
  linear_combination isSphericalFamily_sphericalHankelH1.mul_sub_mul n hz

/-- `h⁽¹⁾′_n(z) = (n/z) h⁽¹⁾_n(z) − h⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalHankelH1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankelH1 n)
      (n / z * sphericalHankelH1 n z - sphericalHankelH1 (n + 1) z) z :=
  (isSphericalFamily_sphericalHankelH1.hasDerivAt n z hz).congr_deriv (by ring)

/-- `h⁽¹⁾′_{n+1}(z) = h⁽¹⁾_n(z) − ((n + 2)/z) h⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalHankelH1' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankelH1 (n + 1))
      (sphericalHankelH1 n z - (n + 2) / z * sphericalHankelH1 (n + 1) z) z :=
  isSphericalFamily_sphericalHankelH1.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} h⁽¹⁾_{n+k}(z)) = z^{n+1} h⁽¹⁾_n(z)` (DLMF 10.51.3),
at every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_sphericalHankelH1 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * sphericalHankelH1 (n + k) w) z =
        z ^ (n + 1) * sphericalHankelH1 n z :=
  isSphericalFamily_sphericalHankelH1.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} h⁽¹⁾_n(z)) = (−1)ᵏ z^{−n−k} h⁽¹⁾_{n+k}(z)` (DLMF
10.51.3), at every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_sphericalHankelH1 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * sphericalHankelH1 n w) z =
        (-1) ^ k * z ^ (-(n : ℤ) - k) * sphericalHankelH1 (n + k) z :=
  isSphericalFamily_sphericalHankelH1.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `h⁽²⁾_n` -/

/-- `h⁽²⁾_n(z) + h⁽²⁾_{n+2}(z) = ((2n + 3)/z) h⁽²⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.1). -/
theorem sphericalHankelH2_add_sphericalHankelH2_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalHankelH2 n z + sphericalHankelH2 (n + 2) z =
      (2 * n + 3) / z * sphericalHankelH2 (n + 1) z := by
  linear_combination isSphericalFamily_sphericalHankelH2.recurrence n z hz

/-- `(n + 1) h⁽²⁾_n(z) − (n + 2) h⁽²⁾_{n+2}(z) = (2n + 3) h⁽²⁾′_{n+1}(z)` for `z ≠ 0` (DLMF
10.51.1). -/
theorem mul_sphericalHankelH2_sub_mul_sphericalHankelH2_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * sphericalHankelH2 n z - (n + 2) * sphericalHankelH2 (n + 2) z =
      (2 * n + 3) * deriv (sphericalHankelH2 (n + 1)) z := by
  linear_combination isSphericalFamily_sphericalHankelH2.mul_sub_mul n hz

/-- `h⁽²⁾′_n(z) = (n/z) h⁽²⁾_n(z) − h⁽²⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalHankelH2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankelH2 n)
      (n / z * sphericalHankelH2 n z - sphericalHankelH2 (n + 1) z) z :=
  (isSphericalFamily_sphericalHankelH2.hasDerivAt n z hz).congr_deriv (by ring)

/-- `h⁽²⁾′_{n+1}(z) = h⁽²⁾_n(z) − ((n + 2)/z) h⁽²⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.2). -/
theorem hasDerivAt_sphericalHankelH2' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphericalHankelH2 (n + 1))
      (sphericalHankelH2 n z - (n + 2) / z * sphericalHankelH2 (n + 1) z) z :=
  isSphericalFamily_sphericalHankelH2.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} h⁽²⁾_{n+k}(z)) = z^{n+1} h⁽²⁾_n(z)` (DLMF 10.51.3),
at every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_sphericalHankelH2 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * sphericalHankelH2 (n + k) w) z =
        z ^ (n + 1) * sphericalHankelH2 n z :=
  isSphericalFamily_sphericalHankelH2.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} h⁽²⁾_n(z)) = (−1)ᵏ z^{−n−k} h⁽²⁾_{n+k}(z)` (DLMF
10.51.3), at every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_sphericalHankelH2 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * sphericalHankelH2 n w) z =
        (-1) ^ k * z ^ (-(n : ℤ) - k) * sphericalHankelH2 (n + k) z :=
  isSphericalFamily_sphericalHankelH2.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `i⁽¹⁾_n` -/

/-- `i⁽¹⁾_n(z) − i⁽¹⁾_{n+2}(z) = ((2n + 3)/z) i⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.4). -/
theorem modifiedSphericalBesselI1_sub_modifiedSphericalBesselI1_add_two
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z - modifiedSphericalBesselI1 (n + 2) z =
      (2 * n + 3) / z * modifiedSphericalBesselI1 (n + 1) z := by
  linear_combination isSphericalFamily_modifiedSphericalBesselI1.recurrence n z hz

/-- `(n + 1) i⁽¹⁾_n(z) + (n + 2) i⁽¹⁾_{n+2}(z) = (2n + 3) i⁽¹⁾′_{n+1}(z)` (DLMF 10.51.4), at every
`z`, including `0`. -/
theorem mul_modifiedSphericalBesselI1_add_mul_modifiedSphericalBesselI1_add_two (n : ℕ) (z : ℂ) :
    (n + 1) * modifiedSphericalBesselI1 n z + (n + 2) * modifiedSphericalBesselI1 (n + 2) z =
      (2 * n + 3) * deriv (modifiedSphericalBesselI1 (n + 1)) z := by
  linear_combination
    isSphericalFamily_modifiedSphericalBesselI1.mul_sub_mul_of_analyticAt
      analyticAt_modifiedSphericalBesselI1 n z

/-- `i⁽¹⁾′_n(z) = (n/z) i⁽¹⁾_n(z) + i⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselI1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselI1 n)
      (n / z * modifiedSphericalBesselI1 n z + modifiedSphericalBesselI1 (n + 1) z) z :=
  (isSphericalFamily_modifiedSphericalBesselI1.hasDerivAt n z hz).congr_deriv (by ring)

/-- `i⁽¹⁾′_{n+1}(z) = i⁽¹⁾_n(z) − ((n + 2)/z) i⁽¹⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselI1' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselI1 (n + 1))
      (modifiedSphericalBesselI1 n z - (n + 2) / z * modifiedSphericalBesselI1 (n + 1) z) z :=
  isSphericalFamily_modifiedSphericalBesselI1.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} i⁽¹⁾_{n+k}(z)) = z^{n+1} i⁽¹⁾_n(z)` (DLMF 10.51.6),
at every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_modifiedSphericalBesselI1 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * modifiedSphericalBesselI1 (n + k) w) z =
        z ^ (n + 1) * modifiedSphericalBesselI1 n z :=
  isSphericalFamily_modifiedSphericalBesselI1.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} i⁽¹⁾_n(z)) = z^{−n−k} i⁽¹⁾_{n+k}(z)` (DLMF 10.51.6), at
every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_modifiedSphericalBesselI1 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * modifiedSphericalBesselI1 n w) z =
        z ^ (-(n : ℤ) - k) * modifiedSphericalBesselI1 (n + k) z := by
  simpa only [neg_neg, one_pow, one_mul] using
    isSphericalFamily_modifiedSphericalBesselI1.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `i⁽²⁾_n` -/

/-- `i⁽²⁾_n(z) − i⁽²⁾_{n+2}(z) = ((2n + 3)/z) i⁽²⁾_{n+1}(z)` (DLMF 10.51.4), at every `z`,
including `0`, where every `i⁽²⁾_m` takes the junk value `0`. -/
theorem modifiedSphericalBesselI2_sub_modifiedSphericalBesselI2_add_two (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n z - modifiedSphericalBesselI2 (n + 2) z =
      (2 * n + 3) / z * modifiedSphericalBesselI2 (n + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : ∀ m, modifiedSphericalBesselI2 m 0 = 0 := fun m => by
      rw [modifiedSphericalBesselI2_def, zero_div, zero_zpow _ (by omega)]
      simp
    simp [h0]
  linear_combination isSphericalFamily_modifiedSphericalBesselI2.recurrence n z hz

/-- `(n + 1) i⁽²⁾_n(z) + (n + 2) i⁽²⁾_{n+2}(z) = (2n + 3) i⁽²⁾′_{n+1}(z)` for `z ≠ 0` (DLMF
10.51.4). -/
theorem mul_modifiedSphericalBesselI2_add_mul_modifiedSphericalBesselI2_add_two
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * modifiedSphericalBesselI2 n z + (n + 2) * modifiedSphericalBesselI2 (n + 2) z =
      (2 * n + 3) * deriv (modifiedSphericalBesselI2 (n + 1)) z := by
  linear_combination isSphericalFamily_modifiedSphericalBesselI2.mul_sub_mul n hz

/-- `i⁽²⁾′_n(z) = (n/z) i⁽²⁾_n(z) + i⁽²⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselI2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselI2 n)
      (n / z * modifiedSphericalBesselI2 n z + modifiedSphericalBesselI2 (n + 1) z) z :=
  (isSphericalFamily_modifiedSphericalBesselI2.hasDerivAt n z hz).congr_deriv (by ring)

/-- `i⁽²⁾′_{n+1}(z) = i⁽²⁾_n(z) − ((n + 2)/z) i⁽²⁾_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselI2' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselI2 (n + 1))
      (modifiedSphericalBesselI2 n z - (n + 2) / z * modifiedSphericalBesselI2 (n + 1) z) z :=
  isSphericalFamily_modifiedSphericalBesselI2.hasDerivAt_succ n hz

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} i⁽²⁾_{n+k}(z)) = z^{n+1} i⁽²⁾_n(z)` (DLMF 10.51.6),
at every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_modifiedSphericalBesselI2 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * modifiedSphericalBesselI2 (n + k) w) z =
        z ^ (n + 1) * modifiedSphericalBesselI2 n z :=
  isSphericalFamily_modifiedSphericalBesselI2.iterate_pow_mul n k z

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} i⁽²⁾_n(z)) = z^{−n−k} i⁽²⁾_{n+k}(z)` (DLMF 10.51.6), at
every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_modifiedSphericalBesselI2 (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * modifiedSphericalBesselI2 n w) z =
        z ^ (-(n : ℤ) - k) * modifiedSphericalBesselI2 (n + k) z := by
  simpa only [neg_neg, one_pow, one_mul] using
    isSphericalFamily_modifiedSphericalBesselI2.iterate_zpow_neg_mul n k z

/-! ### Recurrences of `k_n`

DLMF 10.51.4–10.51.6 are stated for `(−1)ⁿ k_n`; here the sign is absorbed into `k_n`. -/

/-- A derivative of `(−1)ᵐ k_m` gives one of `k_m`. -/
private theorem hasDerivAt_modifiedSphericalBesselK_of_neg_one_pow_mul {m : ℕ} {d z : ℂ}
    (h : HasDerivAt (fun w => (-1) ^ m * modifiedSphericalBesselK m w) d z) :
    HasDerivAt (modifiedSphericalBesselK m) ((-1) ^ m * d) z :=
  (h.const_mul ((-1) ^ m)).congr_of_eventuallyEq
    (.of_forall fun _ => (TauCeti.neg_one_pow_mul_neg_one_pow_mul m _).symm)

/-- The factor `(−1)ᵐ` can be moved out of the powers of `z⁻¹ d/dz` applied to `p k_m`. -/
private theorem iterate_inv_mul_deriv_mul_modifiedSphericalBesselK (p : ℂ → ℂ) (m k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => p w * modifiedSphericalBesselK m w) z =
        (-1) ^ m * (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
          (fun w => p w * ((-1) ^ m * modifiedSphericalBesselK m w)) z := by
  simp only [mul_left_comm (p _), TauCeti.iterate_weight_mul_deriv_const_mul,
    TauCeti.neg_one_pow_mul_neg_one_pow_mul]

/-- `k_{n+2}(z) − k_n(z) = ((2n + 3)/z) k_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.4). -/
theorem modifiedSphericalBesselK_add_two_sub_modifiedSphericalBesselK
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK (n + 2) z - modifiedSphericalBesselK n z =
      (2 * n + 3) / z * modifiedSphericalBesselK (n + 1) z :=
  mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) (by
    linear_combination
      -isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.recurrence n z hz)

/-- `k′_n(z) = (n/z) k_n(z) − k_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselK (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselK n)
      (n / z * modifiedSphericalBesselK n z - modifiedSphericalBesselK (n + 1) z) z :=
  (hasDerivAt_modifiedSphericalBesselK_of_neg_one_pow_mul
    (isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.hasDerivAt n z hz)).congr_deriv (by
      linear_combination (n / z * modifiedSphericalBesselK n z -
        modifiedSphericalBesselK (n + 1) z) * TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n)

/-- `k′_{n+1}(z) = −k_n(z) − ((n + 2)/z) k_{n+1}(z)` for `z ≠ 0` (DLMF 10.51.5). -/
theorem hasDerivAt_modifiedSphericalBesselK' (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (modifiedSphericalBesselK (n + 1))
      (-modifiedSphericalBesselK n z - (n + 2) / z * modifiedSphericalBesselK (n + 1) z) z :=
  (hasDerivAt_modifiedSphericalBesselK_of_neg_one_pow_mul
    (isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.hasDerivAt_succ n hz)).congr_deriv
      (by linear_combination (-modifiedSphericalBesselK n z -
        (n + 2) / z * modifiedSphericalBesselK (n + 1) z) *
          TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n)

/-- `(n + 1) k_n(z) + (n + 2) k_{n+2}(z) = −(2n + 3) k′_{n+1}(z)` for `z ≠ 0`
(DLMF 10.51.4). -/
theorem mul_modifiedSphericalBesselK_add_mul_modifiedSphericalBesselK_add_two
    (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (n + 1) * modifiedSphericalBesselK n z + (n + 2) * modifiedSphericalBesselK (n + 2) z =
      -((2 * n + 3) * deriv (modifiedSphericalBesselK (n + 1)) z) := by
  have h := isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.mul_sub_mul n hz
  rw [deriv_const_mul_field] at h
  exact mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) (by linear_combination h)

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{n+k+1} k_{n+k}(z)) = (−1)ᵏ z^{n+1} k_n(z)`
(DLMF 10.51.6), at every `z`. -/
theorem iterate_inv_mul_deriv_pow_mul_modifiedSphericalBesselK (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (n + k + 1) * modifiedSphericalBesselK (n + k) w) z =
        (-1) ^ k * z ^ (n + 1) * modifiedSphericalBesselK n z := by
  rw [iterate_inv_mul_deriv_mul_modifiedSphericalBesselK (fun w => w ^ (n + k + 1)),
    isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.iterate_pow_mul n k z]
  linear_combination ((-1) ^ k * z ^ (n + 1) * modifiedSphericalBesselK n z) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-- The ladder relation `(z⁻¹ d/dz)ᵏ (z^{−n} k_n(z)) = (−1)ᵏ z^{−n−k} k_{n+k}(z)`
(DLMF 10.51.6), at every `z`. -/
theorem iterate_inv_mul_deriv_zpow_neg_mul_modifiedSphericalBesselK (n k : ℕ) (z : ℂ) :
    (fun (f : ℂ → ℂ) (w : ℂ) => w⁻¹ * deriv f w)^[k]
      (fun w => w ^ (-(n : ℤ)) * modifiedSphericalBesselK n w) z =
        (-1) ^ k * z ^ (-(n : ℤ) - k) * modifiedSphericalBesselK (n + k) z := by
  rw [iterate_inv_mul_deriv_mul_modifiedSphericalBesselK (fun w => w ^ (-(n : ℤ))),
    isSphericalFamily_neg_one_pow_mul_modifiedSphericalBesselK.iterate_zpow_neg_mul n k z, neg_neg,
    one_pow, one_mul]
  linear_combination ((-1) ^ k * z ^ (-(n : ℤ) - k) * modifiedSphericalBesselK (n + k) z) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

end Complex
