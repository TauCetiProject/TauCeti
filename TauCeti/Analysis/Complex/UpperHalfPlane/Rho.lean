/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The elliptic points `i`, `ρ`, `ρ + 1` and the interior point `2 i`

Mathlib gives `ρ` its square (`UpperHalfPlane.ρ_sq`) and its norm (`UpperHalfPlane.norm_ρ`).
This file adds how `ρ` behaves under the inversion `z ↦ -1/z`, which is what the two `ρ`-corners
of the standard fundamental domain need: the inversion swaps them, carrying `ρ` to `ρ + 1` and
back.

Both identities are consequences of `ρ_sq : (ρ : ℂ) ^ 2 = -ρ - 1`.

The file also collects the elementary values every consumer of the fundamental domain's boundary
needs for its three elliptic points — the corners `ρ`, `ρ + 1` and the arc midpoint `i`: the
real part of `ρ`, the pairwise distinctness of the three points, their common unit modulus, the
coercion identity for the translated corner, and the unit-circle/real-part characterizations
that classify a boundary point as one of the three.

The file also names the interior point `2 i`, which lies in the open fundamental domain `𝒟ᵒ`
and serves as a fixed test point of `𝒟ᵒ` and as the Dirichlet-domain centre.

## Main results

* `UpperHalfPlane.denom_S_I`, `UpperHalfPlane.denom_S_mul_T_ρ`: the automorphy factors of `S`
  at `i` and of `S * T` at `ρ` are `i` and `ρ + 1`.
* `UpperHalfPlane.neg_one_div_ρ`: the inversion carries `ρ` to `ρ + 1`.
* `UpperHalfPlane.neg_one_div_ρ_add_one`: the inversion carries `ρ + 1` to `ρ`.
* `UpperHalfPlane.ρ_add_one_eq_exp`, `UpperHalfPlane.isPrimitiveRoot_ρ_add_one`: the second
  corner `ρ + 1 = e^{πi/3}` is a primitive sixth root of unity.
* `UpperHalfPlane.re_ρ`, `UpperHalfPlane.norm_eq_one_of_mem_ellipticPoints` and the pairwise
  distinctness of `i`, `ρ`, `ρ + 1`.
* `UpperHalfPlane.coe_vadd_one_ρ`: the translated corner `(1 : ℝ) +ᵥ ρ` is `ρ + 1` in `ℂ`.
* `UpperHalfPlane.eq_I_of_re_eq_zero`, `UpperHalfPlane.eq_ρ_of_re_eq_neg_half`,
  `UpperHalfPlane.eq_vadd_one_ρ_of_re_eq_half`: a unit-circle point of `ℍ` with real part
  `0`, `-1/2`, `1/2` is `i`, `ρ`, `ρ + 1` respectively.
* `UpperHalfPlane.twoI`: the point `2 i`, with its coercion, real part and imaginary part.
-/

public section

open Complex

namespace UpperHalfPlane

open ModularGroup Matrix.SpecialLinearGroup

/-- The automorphy factor of `S` at its fixed point `i` is `i`. -/
lemma denom_S_I : denom (mapGL ℝ S) UpperHalfPlane.I = Complex.I := by
  simp [ModularGroup.denom_mapGL, coe_S]

/-- The automorphy factor of `S * T` at its fixed point `ρ` is `ρ + 1`. -/
lemma denom_S_mul_T_ρ : denom (mapGL ℝ (S * T)) ρ = ρ + 1 := by
  rw [ModularGroup.denom_mapGL]
  norm_num [coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]

/-- The inversion carries `ρ` to `ρ + 1`. -/
@[simp]
lemma neg_one_div_ρ : -1 / (ρ : ℂ) = (ρ : ℂ) + 1 := by
  rw [div_eq_iff (ne_zero ρ)]
  linear_combination -ρ_sq

/-- The second `ρ`-corner has unit modulus, like `ρ` itself. -/
@[simp]
lemma norm_ρ_add_one : ‖(ρ : ℂ) + 1‖ = 1 := by
  simp [← neg_one_div_ρ, norm_ρ]

/-- The inversion carries `ρ + 1` to `ρ`. -/
@[simp]
lemma neg_one_div_ρ_add_one : -1 / ((ρ : ℂ) + 1) = (ρ : ℂ) := by
  simp [← neg_one_div_ρ]

/-- The second corner `ρ + 1` is the unit-circle point of angle `π/3`. -/
lemma ρ_add_one_eq_exp :
    (ρ : ℂ) + 1 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    norm_num [ρ]

/-- The second corner `ρ + 1 = e^{πi/3}` is a primitive sixth root of unity. -/
lemma isPrimitiveRoot_ρ_add_one : IsPrimitiveRoot ((ρ : ℂ) + 1) 6 := by
  rw [ρ_add_one_eq_exp]
  convert Complex.isPrimitiveRoot_exp 6 (by norm_num) using 2
  push_cast
  ring

/-- The real part of the corner `ρ`. -/
@[simp]
lemma re_ρ : ρ.re = -(1 / 2) := by
  rw [← coe_re]
  norm_num [ρ]

/-- The elliptic points `i` and `ρ` are distinct. -/
@[simp]
lemma I_ne_ρ : (UpperHalfPlane.I : ℍ) ≠ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

/-- The elliptic points `i` and `ρ + 1` are distinct. -/
@[simp]
lemma I_ne_vadd_ρ : (UpperHalfPlane.I : ℍ) ≠ (1 : ℝ) +ᵥ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

/-- The elliptic points `ρ` and `ρ + 1` are distinct. -/
@[simp]
lemma ρ_ne_vadd_ρ : (ρ : ℍ) ≠ (1 : ℝ) +ᵥ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp
-- lemmas `coe_vadd` and `Complex.ofReal_one` to `1 + (ρ : ℂ)`, and restating at that normal
-- form would leave a bare commutativity instance. The lemma is the `rw`-oriented bridge to
-- the `ρ + 1` spelling the corner API uses throughout.
/-- The second corner `ρ + 1` as a point of `ℍ`, computed into `ℂ`. -/
lemma coe_vadd_one_ρ : (((1 : ℝ) +ᵥ ρ : ℍ) : ℂ) = (ρ : ℂ) + 1 := by
  simp [add_comm]

/-- A point of the unit circle with real part `0` is the elliptic point `i`. -/
lemma eq_I_of_re_eq_zero {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = 0) :
    p = UpperHalfPlane.I :=
  eq_of_re_of_norm (by simpa using hre) (by simpa using hnorm)

/-- A point of the unit circle with real part `-1/2` is the corner `ρ`. -/
lemma eq_ρ_of_re_eq_neg_half {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = -(1 / 2)) :
    p = ρ :=
  eq_of_re_of_norm (by simpa using hre) (hnorm.trans norm_ρ.symm)

/-- A point of the unit circle with real part `1/2` is the corner `ρ + 1`. -/
lemma eq_vadd_one_ρ_of_re_eq_half {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = 1 / 2) :
    p = (1 : ℝ) +ᵥ ρ :=
  eq_of_re_of_norm (by rw [vadd_re, re_ρ, ← coe_re, hre]; norm_num)
    (by rw [hnorm, coe_vadd_one_ρ, norm_ρ_add_one])

/-- The three elliptic points on the boundary of the fundamental domain — the corners `ρ`,
`ρ + 1` and the arc midpoint `i` — all lie on the unit circle. -/
lemma norm_eq_one_of_mem_ellipticPoints {z : ℂ}
    (hz : z ∈ ({Complex.I, (ρ : ℂ), (ρ : ℂ) + 1} : Finset ℂ)) : ‖z‖ = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> simp [norm_ρ]

/-- The point `2 i` of the upper half-plane. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

@[simp]
lemma coe_twoI : (twoI : ℂ) = 2 * Complex.I := by simp [twoI]

@[simp]
lemma twoI_re : twoI.re = 0 := by simp [twoI, UpperHalfPlane.re]

@[simp]
lemma twoI_im : twoI.im = 2 := by simp [twoI, UpperHalfPlane.im]

end UpperHalfPlane
