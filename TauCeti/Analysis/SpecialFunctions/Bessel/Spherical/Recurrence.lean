/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Hankel
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Calculus.Deriv.Basic

/-!
# Recurrences and Rayleigh's formulas for the spherical Bessel functions

The spherical Bessel functions `f_n = j_n, y_n, h⁽¹⁾_n, h⁽²⁾_n` (with `σ = −1`) and the modified
spherical Bessel functions `f_n = i⁽¹⁾_n, i⁽²⁾_n, (−1)ⁿ k_n` (with `σ = 1`) satisfy the raising and
lowering relations, for `n ∈ ℕ` and `z ≠ 0`,

`f_n′(z) = (n/z) f_n(z) + σ f_{n+1}(z)`,   `f_{n+1}′(z) = f_n(z) − ((n + 2)/z) f_{n+1}(z)`.

The predicate `TauCeti.IsSphericalBesselFamily σ f` states these two relations over any nontrivially
normed field. They imply the recurrences of DLMF §10.51, for both signs at once:

`f_n − σ f_{n+2} = ((2n + 3)/z) f_{n+1}`,   `(n + 1) f_n + σ (n + 2) f_{n+2} = (2n + 3) f_{n+1}′`,
`(z⁻¹ d/dz)^m (z^{n+m+1} f_{n+m}) = z^{n+1} f_n`,
`(z⁻¹ d/dz)^m (z^{−n} f_n) = σ^m z^{−n−m} f_{n+m}`,

and Rayleigh's formula `σⁿ f_n = zⁿ (z⁻¹ d/dz)ⁿ f_0`. With the elementary functions of order zero
this gives DLMF 10.49.14–10.49.16. The operator `z⁻¹ d/dz` is written
`fun f w => w⁻¹ * deriv f w`, and its powers are `Nat.iterate`.

## Main definitions

* `TauCeti.IsSphericalBesselFamily`: the raising and lowering relations.

## Main results

* `TauCeti.IsSphericalBesselFamily.add`, `TauCeti.IsSphericalBesselFamily.const_mul`: the families
  for a fixed `σ` are closed under linear combinations;
* `TauCeti.IsSphericalBesselFamily.sub_mul_add_two`,
  `TauCeti.IsSphericalBesselFamily.add_one_mul_add_mul_add_two`: the recurrences of
  DLMF 10.51.1 and 10.51.4;
* `TauCeti.IsSphericalBesselFamily.iterate_inv_mul_deriv_pow_mul`,
  `TauCeti.IsSphericalBesselFamily.iterate_inv_mul_deriv_inv_pow_mul`: the iterated forms of
  DLMF 10.51.3 and 10.51.6;
* `TauCeti.IsSphericalBesselFamily.pow_mul_eq_pow_mul_iterate`: Rayleigh's formula;
* `Complex.isSphericalBesselFamily_sphericalBesselJ`,
  `Complex.isSphericalBesselFamily_sphericalBesselY`,
  `Complex.isSphericalBesselFamily_sphericalHankelH1`,
  `Complex.isSphericalBesselFamily_sphericalHankelH2` (`σ = −1`) and
  `Complex.isSphericalBesselFamily_modifiedSphericalBesselI1`,
  `Complex.isSphericalBesselFamily_modifiedSphericalBesselI2`,
  `Complex.isSphericalBesselFamily_neg_one_pow_mul_modifiedSphericalBesselK` (`σ = 1`):
  DLMF 10.51.2 and 10.51.5;
* `Complex.neg_one_pow_mul_modifiedSphericalBesselK`: `(−1)ⁿ k_n = (π/2) (i⁽²⁾_n − i⁽¹⁾_n)`;
* `Complex.sphericalBesselJ_eq_iterate`, `Complex.sphericalBesselY_eq_iterate`,
  `Complex.modifiedSphericalBesselI1_eq_iterate`, `Complex.modifiedSphericalBesselI2_eq_iterate`,
  `Complex.modifiedSphericalBesselK_eq_iterate`: DLMF 10.49.14–10.49.16.

## References

* *NIST Digital Library of Mathematical Functions*, 10.49(ii), <https://dlmf.nist.gov/10.49>,
  and 10.51, <https://dlmf.nist.gov/10.51>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.6.9)–(4.6.12).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §10.3.2.

The recurrences for `j_n` and `i⁽¹⁾_n` have counterparts in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/SphericalSeriesTools.lean`
(`sphericalJ_recurrence`, `hasDerivAt_sphericalJ_succ` and their analogues for `sphericalI`), whose
derivation from the contiguous relation of `₀F₁` is followed here.
-/

public section

open scoped Real

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A sequence of functions `f_n` satisfies the raising and lowering relations of the spherical
Bessel functions with constant `σ` if, for every `n ∈ ℕ` and `z ≠ 0`,
`f_n′(z) = (n/z) f_n(z) + σ f_{n+1}(z)` and `f_{n+1}′(z) = f_n(z) − ((n + 2)/z) f_{n+1}(z)`.
The spherical Bessel functions have `σ = −1` (DLMF 10.51.2), the modified ones `σ = 1`
(DLMF 10.51.5). Nothing is required at `z = 0`. -/
structure IsSphericalBesselFamily (σ : 𝕜) (f : ℕ → 𝕜 → 𝕜) : Prop where
  /-- The raising relation `f_n′(z) = (n/z) f_n(z) + σ f_{n+1}(z)` for `z ≠ 0`. -/
  hasDerivAt (n : ℕ) {z : 𝕜} (hz : z ≠ 0) :
    HasDerivAt (f n) (n / z * f n z + σ * f (n + 1) z) z
  /-- The lowering relation `f_{n+1}′(z) = f_n(z) − ((n + 2)/z) f_{n+1}(z)` for `z ≠ 0`. -/
  hasDerivAt_add_one (n : ℕ) {z : 𝕜} (hz : z ≠ 0) :
    HasDerivAt (f (n + 1)) (f n z - (n + 2) / z * f (n + 1) z) z

namespace IsSphericalBesselFamily

variable {σ : 𝕜} {f g : ℕ → 𝕜 → 𝕜}

/-- The sum of two families with the same constant is a family with that constant. -/
theorem add (hf : IsSphericalBesselFamily σ f) (hg : IsSphericalBesselFamily σ g) :
    IsSphericalBesselFamily σ fun n z => f n z + g n z where
  hasDerivAt n _ hz := ((hf.hasDerivAt n hz).fun_add (hg.hasDerivAt n hz)).congr_deriv (by ring)
  hasDerivAt_add_one n _ hz :=
    ((hf.hasDerivAt_add_one n hz).fun_add (hg.hasDerivAt_add_one n hz)).congr_deriv (by ring)

/-- A constant multiple of a family is a family with the same constant `σ`. -/
theorem const_mul (hf : IsSphericalBesselFamily σ f) (c : 𝕜) :
    IsSphericalBesselFamily σ fun n z => c * f n z where
  hasDerivAt n _ hz := ((hf.hasDerivAt n hz).const_mul c).congr_deriv (by ring)
  hasDerivAt_add_one n _ hz := ((hf.hasDerivAt_add_one n hz).const_mul c).congr_deriv (by ring)

/-- The three-term recurrence `f_n(z) − σ f_{n+2}(z) = ((2n + 3)/z) f_{n+1}(z)` for `z ≠ 0`
(DLMF 10.51.1 for `σ = −1` and 10.51.4 for `σ = 1`). -/
theorem sub_mul_add_two (hf : IsSphericalBesselFamily σ f) (n : ℕ) {z : 𝕜} (hz : z ≠ 0) :
    f n z - σ * f (n + 2) z = (2 * n + 3) / z * f (n + 1) z := by
  have h := (hf.hasDerivAt (n + 1) hz).unique (hf.hasDerivAt_add_one n hz)
  push_cast at h
  linear_combination -h

/-- The derivative recurrence `(n + 1) f_n(z) + σ (n + 2) f_{n+2}(z) = (2n + 3) f_{n+1}′(z)` for
`z ≠ 0` (DLMF 10.51.1 for `σ = −1` and 10.51.4 for `σ = 1`). -/
theorem add_one_mul_add_mul_add_two (hf : IsSphericalBesselFamily σ f) (n : ℕ) {z : 𝕜}
    (hz : z ≠ 0) :
    (n + 1) * f n z + σ * (n + 2) * f (n + 2) z = (2 * n + 3) * deriv (f (n + 1)) z := by
  rw [(hf.hasDerivAt_add_one n hz).deriv]
  linear_combination (-(n + 2 : 𝕜)) * hf.sub_mul_add_two n hz

/-- `(z⁻¹ d/dz)^m (z^{n+m+1} f_{n+m}(z)) = z^{n+1} f_n(z)` (the first forms of DLMF 10.51.3 and
10.51.6). At `z = 0` both sides are `0` for `m ≥ 1`, with `0⁻¹ = 0`. -/
theorem iterate_inv_mul_deriv_pow_mul (hf : IsSphericalBesselFamily σ f) (n m : ℕ) (z : 𝕜) :
    (fun (g : 𝕜 → 𝕜) w => w⁻¹ * deriv g w)^[m] (fun w => w ^ (n + m + 1) * f (n + m) w) z =
      z ^ (n + 1) * f n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m <;> simp [Function.iterate_succ_apply']
  have h := eqOn_iterate_apply_deriv isOpen_compl_singleton (Φ := fun w x => w⁻¹ * x)
    (u := fun k w => w ^ (n + (m - k) + 1) * f (n + (m - k)) w) (fun _ _ => rfl) (m := m)
    (fun k hk w hw => ?_) hz
  · simpa using h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 - k = d + 1 by omega, show k + d + 1 - (k + 1) = d by omega, ← add_assoc,
    ((hasDerivAt_pow (n + d + 1 + 1) w).fun_mul (hf.hasDerivAt_add_one (n + d) hw)).deriv,
    Nat.add_sub_cancel]
  have : w ≠ 0 := hw
  push_cast
  field_simp
  ring

/-- `(z⁻¹ d/dz)^m (z^{−n} f_n(z)) = σ^m z^{−n−m} f_{n+m}(z)` (the second forms of DLMF 10.51.3
and 10.51.6). At `z = 0` both sides are `0` for `m ≥ 1`, with `0⁻¹ = 0`. -/
theorem iterate_inv_mul_deriv_inv_pow_mul (hf : IsSphericalBesselFamily σ f) (n m : ℕ) (z : 𝕜) :
    (fun (g : 𝕜 → 𝕜) w => w⁻¹ * deriv g w)^[m] (fun w => (w ^ n)⁻¹ * f n w) z =
      σ ^ m * (z ^ (n + m))⁻¹ * f (n + m) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases m with _ | m <;> simp [Function.iterate_succ_apply']
  refine eqOn_iterate_apply_deriv isOpen_compl_singleton (Φ := fun w x => w⁻¹ * x)
    (u := fun k w => σ ^ k * (w ^ (n + k))⁻¹ * f (n + k) w) (fun w _ => by simp)
    (fun k _ w hw => ?_) hz
  have hw0 : w ≠ 0 := hw
  rw [((((hasDerivAt_pow (n + k) w).fun_inv (pow_ne_zero _ hw0)).const_mul (σ ^ k)).fun_mul
    (hf.hasDerivAt (n + k) hw0)).deriv, ← add_assoc]
  rcases n + k with _ | p
  · simp only [Nat.cast_zero, pow_zero, zero_mul, neg_zero, zero_div, zero_add, pow_succ]
    ring
  · rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Rayleigh's formula `σⁿ f_n(z) = zⁿ (z⁻¹ d/dz)ⁿ g(z)` for `z ≠ 0` and any function `g` that
agrees with `f_0` off `0`. -/
theorem pow_mul_eq_pow_mul_iterate (hf : IsSphericalBesselFamily σ f) {g : 𝕜 → 𝕜}
    (hg : ∀ w ≠ 0, g w = f 0 w) (n : ℕ) {z : 𝕜} (hz : z ≠ 0) :
    σ ^ n * f n z = z ^ n * (fun (g : 𝕜 → 𝕜) w => w⁻¹ * deriv g w)^[n] g z := by
  set D : (𝕜 → 𝕜) → 𝕜 → 𝕜 := fun g w => w⁻¹ * deriv g w
  have hgf : D^[n] g z = D^[n] (f 0) z :=
    eqOn_iterate_apply_deriv isOpen_compl_singleton (Φ := fun w x => w⁻¹ * x)
      (u := fun k => D^[k] (f 0)) (g := g) hg
      (fun k _ w _ => by rw [Function.iterate_succ_apply']) hz
  have h := hf.iterate_inv_mul_deriv_inv_pow_mul 0 n z
  simp only [pow_zero, inv_one, one_mul, zero_add] at h
  rw [hgf, h]
  field_simp

end IsSphericalBesselFamily

end TauCeti

namespace Complex

open TauCeti

/-! ### The spherical Bessel functions -/

/-- For the index `m = n` of `j_n` and `i⁽¹⁾_n`: a sequence `f_n = c (z/2)ⁿ 𝐅(n + 3/2, (σ/4) z²)`
satisfies the raising and lowering relations with constant `σ`. -/
private theorem isSphericalBesselFamily_of_eq_natCast (c σ : ℂ) {f : ℕ → ℂ → ℂ}
    (hf : ∀ (n : ℕ) z, f n z =
      c * ((z / 2) ^ (n : ℤ) * regularizedHGFun 0 {((n : ℤ) : ℂ) + 3 / 2} (σ / 4 * z ^ 2))) :
    IsSphericalBesselFamily σ f where
  hasDerivAt n z hz := by
    rw [funext (hf n)]
    refine ((hasDerivAt_half_zpow_mul_regularizedHGFun (σ / 4) n hz).const_mul c).congr_deriv ?_
    rw [hf (n + 1), Nat.cast_succ, Int.cast_natCast]
    ring
  hasDerivAt_add_one n z hz := by
    rw [funext (hf (n + 1)), Nat.cast_succ]
    refine ((hasDerivAt_half_zpow_add_one_mul_regularizedHGFun (σ / 4) n hz).const_mul
      c).congr_deriv ?_
    rw [hf n, Int.cast_natCast]
    ring

/-- For the index `m = −n − 1` of `y_n` and `i⁽²⁾_n`: a sequence
`f_n = c σⁿ (z/2)^{−n−1} 𝐅(1/2 − n, (σ/4) z²)` with `σ² = 1` satisfies the raising and lowering
relations with constant `σ`. -/
private theorem isSphericalBesselFamily_of_eq_neg_natCast (c : ℂ) {σ : ℂ} (hσ : σ * σ = 1)
    {f : ℕ → ℂ → ℂ}
    (hf : ∀ (n : ℕ) z, f n z = c * σ ^ n * ((z / 2) ^ (-((n : ℤ) + 1)) *
      regularizedHGFun 0 {((-((n : ℤ) + 1) : ℤ) : ℂ) + 3 / 2} (σ / 4 * z ^ 2))) :
    IsSphericalBesselFamily σ f where
  hasDerivAt n z hz := by
    have h := (hasDerivAt_half_zpow_add_one_mul_regularizedHGFun (σ / 4) (-((n : ℤ) + 1 + 1))
      hz).const_mul (c * σ ^ n)
    rw [show -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) by ring] at h
    rw [funext (hf n)]
    refine h.congr_deriv ?_
    rw [hf (n + 1), Nat.cast_succ]
    generalize (z / 2) ^ (-((n : ℤ) + 1 + 1)) * _ = F
    push_cast
    linear_combination (-(c * σ ^ n * F)) * hσ
  hasDerivAt_add_one n z hz := by
    have h := (hasDerivAt_half_zpow_mul_regularizedHGFun (σ / 4) (-((n : ℤ) + 1 + 1))
      hz).const_mul (c * σ ^ (n + 1))
    rw [show -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) by ring] at h
    rw [funext (hf (n + 1)), Nat.cast_succ]
    refine h.congr_deriv ?_
    rw [hf n]
    generalize (z / 2) ^ (-((n : ℤ) + 1)) * _ = F
    push_cast
    linear_combination (c * σ ^ n * F) * hσ

/-- The raising and lowering relations of `j_n`, with `σ = −1` (DLMF 10.51.2). -/
theorem isSphericalBesselFamily_sphericalBesselJ :
    IsSphericalBesselFamily (-1) sphericalBesselJ :=
  isSphericalBesselFamily_of_eq_natCast ((Real.sqrt π : ℂ) / 2) (-1) fun n z => by
    rw [sphericalBesselJ_def, zpow_natCast, Int.cast_natCast, mul_assoc,
      show -(z / 2) ^ 2 = -1 / 4 * z ^ 2 by ring]

/-- The raising and lowering relations of `y_n`, with `σ = −1` (DLMF 10.51.2). -/
theorem isSphericalBesselFamily_sphericalBesselY :
    IsSphericalBesselFamily (-1) sphericalBesselY :=
  isSphericalBesselFamily_of_eq_neg_natCast (-((Real.sqrt π : ℂ) / 2)) (by norm_num) fun n z => by
    rw [sphericalBesselY_def, show -(z / 2) ^ 2 = -1 / 4 * z ^ 2 by ring,
      show ((-((n : ℤ) + 1) : ℤ) : ℂ) + 3 / 2 = 1 / 2 - n by push_cast; ring]
    ring

/-- The raising and lowering relations of `h⁽¹⁾_n`, with `σ = −1` (DLMF 10.51.2). -/
theorem isSphericalBesselFamily_sphericalHankelH1 :
    IsSphericalBesselFamily (-1) sphericalHankelH1 := by
  rw [funext₂ sphericalHankelH1_def]
  exact isSphericalBesselFamily_sphericalBesselJ.add
    (isSphericalBesselFamily_sphericalBesselY.const_mul I)

/-- The raising and lowering relations of `h⁽²⁾_n`, with `σ = −1` (DLMF 10.51.2). -/
theorem isSphericalBesselFamily_sphericalHankelH2 :
    IsSphericalBesselFamily (-1) sphericalHankelH2 := by
  simpa only [funext₂ sphericalHankelH2_def, neg_mul, sub_eq_add_neg] using
    isSphericalBesselFamily_sphericalBesselJ.add
      (isSphericalBesselFamily_sphericalBesselY.const_mul (-I))

/-- The raising and lowering relations of `i⁽¹⁾_n`, with `σ = 1` (DLMF 10.51.5). -/
theorem isSphericalBesselFamily_modifiedSphericalBesselI1 :
    IsSphericalBesselFamily 1 modifiedSphericalBesselI1 :=
  isSphericalBesselFamily_of_eq_natCast ((Real.sqrt π : ℂ) / 2) 1 fun n z => by
    rw [modifiedSphericalBesselI1_def, zpow_natCast, Int.cast_natCast, mul_assoc,
      show (z / 2) ^ 2 = 1 / 4 * z ^ 2 by ring]

/-- The raising and lowering relations of `i⁽²⁾_n`, with `σ = 1` (DLMF 10.51.5). -/
theorem isSphericalBesselFamily_modifiedSphericalBesselI2 :
    IsSphericalBesselFamily 1 modifiedSphericalBesselI2 :=
  isSphericalBesselFamily_of_eq_neg_natCast ((Real.sqrt π : ℂ) / 2) (one_mul 1) fun n z => by
    rw [modifiedSphericalBesselI2_def, show (z / 2) ^ 2 = 1 / 4 * z ^ 2 by ring, one_pow, mul_one,
      show ((-((n : ℤ) + 1) : ℤ) : ℂ) + 3 / 2 = 1 / 2 - n by push_cast; ring, mul_assoc]

/-- `(−1)ⁿ k_n = (π/2) (i⁽²⁾_n − i⁽¹⁾_n)`. -/
theorem neg_one_pow_mul_modifiedSphericalBesselK (n : ℕ) (z : ℂ) :
    (-1) ^ n * modifiedSphericalBesselK n z =
      π / 2 * (modifiedSphericalBesselI2 n z - modifiedSphericalBesselI1 n z) := by
  rw [modifiedSphericalBesselK_def]
  linear_combination (π / 2 * (modifiedSphericalBesselI2 n z - modifiedSphericalBesselI1 n z)) *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-- The raising and lowering relations of `(−1)ⁿ k_n`, with `σ = 1` (DLMF 10.51.5). -/
theorem isSphericalBesselFamily_neg_one_pow_mul_modifiedSphericalBesselK :
    IsSphericalBesselFamily 1 fun n z => (-1) ^ n * modifiedSphericalBesselK n z := by
  have h := (isSphericalBesselFamily_modifiedSphericalBesselI2.const_mul (π / 2 : ℂ)).add
    (isSphericalBesselFamily_modifiedSphericalBesselI1.const_mul (-(π / 2 : ℂ)))
  simpa only [neg_one_pow_mul_modifiedSphericalBesselK, mul_sub, sub_eq_add_neg, neg_mul,
    mul_add, mul_neg] using h

/-! ### Rayleigh's formulas -/

/-- Rayleigh's formula `j_n(z) = (−z)ⁿ (z⁻¹ d/dz)ⁿ (sin z / z)` for `z ≠ 0` (DLMF 10.49.14). -/
theorem sphericalBesselJ_eq_iterate (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselJ n z =
      (-z) ^ n * (fun (f : ℂ → ℂ) w => w⁻¹ * deriv f w)^[n] (fun w => sin w / w) z := by
  rw [neg_pow, mul_assoc, ← isSphericalBesselFamily_sphericalBesselJ.pow_mul_eq_pow_mul_iterate
    (fun w hw => (sphericalBesselJ_zero_eq_sin_div hw).symm) n hz, ← mul_assoc,
    neg_one_pow_mul_neg_one_pow, one_mul]

/-- Rayleigh's formula `y_n(z) = (−z)ⁿ (z⁻¹ d/dz)ⁿ (−cos z / z)` (DLMF 10.49.14).
At `z = 0` both sides are `0`. -/
theorem sphericalBesselY_eq_iterate (n : ℕ) (z : ℂ) :
    sphericalBesselY n z =
      (-z) ^ n * (fun (f : ℂ → ℂ) w => w⁻¹ * deriv f w)^[n] (fun w => -cos w / w) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n <;> simp
  rw [neg_pow, mul_assoc, ← isSphericalBesselFamily_sphericalBesselY.pow_mul_eq_pow_mul_iterate
    (fun w _ => (sphericalBesselY_zero_eq_neg_cos_div w).symm) n hz, ← mul_assoc,
    neg_one_pow_mul_neg_one_pow, one_mul]

/-- Rayleigh's formula `i⁽¹⁾_n(z) = zⁿ (z⁻¹ d/dz)ⁿ (sinh z / z)` for `z ≠ 0` (DLMF 10.49.15). -/
theorem modifiedSphericalBesselI1_eq_iterate (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselI1 n z =
      z ^ n * (fun (f : ℂ → ℂ) w => w⁻¹ * deriv f w)^[n] (fun w => sinh w / w) z := by
  simpa using isSphericalBesselFamily_modifiedSphericalBesselI1.pow_mul_eq_pow_mul_iterate
    (fun w hw => (modifiedSphericalBesselI1_zero_eq_sinh_div hw).symm) n hz

/-- Rayleigh's formula `i⁽²⁾_n(z) = zⁿ (z⁻¹ d/dz)ⁿ (cosh z / z)` (DLMF 10.49.15).
At `z = 0` both sides are `0`. -/
theorem modifiedSphericalBesselI2_eq_iterate (n : ℕ) (z : ℂ) :
    modifiedSphericalBesselI2 n z =
      z ^ n * (fun (f : ℂ → ℂ) w => w⁻¹ * deriv f w)^[n] (fun w => cosh w / w) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases n with _ | n <;> simp
  simpa using isSphericalBesselFamily_modifiedSphericalBesselI2.pow_mul_eq_pow_mul_iterate
    (fun w _ => (modifiedSphericalBesselI2_zero_eq_cosh_div w).symm) n hz

/-- Rayleigh's formula `k_n(z) = (−z)ⁿ (z⁻¹ d/dz)ⁿ ((π/2) e^{−z} / z)` for `z ≠ 0`
(DLMF 10.49.16). -/
theorem modifiedSphericalBesselK_eq_iterate (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    modifiedSphericalBesselK n z =
      (-z) ^ n *
        (fun (f : ℂ → ℂ) w => w⁻¹ * deriv f w)^[n] (fun w => π / 2 * cexp (-w) / w) z := by
  have h := isSphericalBesselFamily_neg_one_pow_mul_modifiedSphericalBesselK
    |>.pow_mul_eq_pow_mul_iterate (g := fun w => π / 2 * cexp (-w) / w)
      (fun w hw => by simp [hw]) n hz
  rw [neg_pow, mul_assoc, ← h, one_pow, one_mul, ← mul_assoc, neg_one_pow_mul_neg_one_pow, one_mul]

end Complex
