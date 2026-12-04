/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Contiguous relations and derivative formulas of Kummer's function

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function
`M(a, b, z) / Γ(b)`, which is entire in `a`, `b` and `z`. This file proves the contiguous
relations DLMF 13.3.1–13.3.6 and 13.3.13 of Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`,
in regularized form (with `Γ(b)` divided out) for all complex `a`, `b`, `z`, and as identities
of `Γ(b) 𝐌(a, b, z)` away from the values of `b` where a factor `Γ(s + 1) = s Γ(s)` fails. It
also proves the derivative formulas DLMF 13.3.16–13.3.21 for all `n : ℕ`, in regularized form,
where the operator `(z d/dz z)ⁿ` is the `n`-th iterate of `g ↦ (z ↦ z (d/dz)(z g(z)))` and the
powers `z ^ s` are principal, with `z` in the slit plane.

All identities follow from the relations already on hand,
`𝐌(a + 1, b, z) − 𝐌(a, b, z) = z 𝐌(a + 1, b + 1, z)` (DLMF 13.3.4),
`𝐌(a, b, z) − b 𝐌(a, b + 1, z) = a z 𝐌(a + 1, b + 2, z)`,
`𝐌(a, b, z) = (b − a) 𝐌(a, b + 1, z) + a 𝐌(a + 1, b + 1, z)` (DLMF 13.3.3) and the derivative
`∂𝐌(a, b, z)/∂z = a 𝐌(a + 1, b + 1, z)` (DLMF 13.3.15).

## Main results

* `Complex.regularizedHGFun_singleton_contiguous_upper` (DLMF 13.3.1),
  `Complex.regularizedHGFun_singleton_contiguous_lower` (13.3.2),
  `Complex.regularizedHGFun_singleton_contiguous_upper_add_one_lower_add_one` (13.3.5),
  `Complex.regularizedHGFun_singleton_contiguous_upper_sub_one_lower_sub_one` (13.3.6),
  `Complex.regularizedHGFun_singleton_contiguous_diagonal` (13.3.13): regularized forms.
* `Complex.Gamma_mul_regularizedHGFun_singleton_contiguous_upper` and its companions: the
  relations DLMF 13.3.1–13.3.6 and 13.3.13 for `Γ(b) 𝐌(a, b, z)`.
* `Complex.iteratedDeriv_regularizedHGFun_singleton`: `(d/dz)ⁿ 𝐌(a, b, z) = (a)ₙ 𝐌(a + n, b + n, z)`
  (DLMF 13.3.16).
* `Complex.iterate_mul_deriv_mul_cpow_mul_regularizedHGFun_singleton` (DLMF 13.3.17),
  `Complex.iteratedDeriv_cpow_mul_regularizedHGFun_singleton` (13.3.18),
  `Complex.iterate_mul_deriv_mul_cpow_mul_exp_neg_mul_regularizedHGFun_singleton` (13.3.19),
  `Complex.iteratedDeriv_exp_neg_mul_regularizedHGFun_singleton` (13.3.20),
  `Complex.iteratedDeriv_cpow_mul_exp_neg_mul_regularizedHGFun_singleton` (13.3.21).

## References

* *NIST Digital Library of Mathematical Functions*, [§13.3](https://dlmf.nist.gov/13.3).

The statements follow the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Confluent/Basic/KummerContiguous.lean` (`kummerM_contiguous_a`, `kummerM_contiguous_b`,
`kummerM_contiguous_a_b`, `kummerM_contiguous_shift_a`, `kummerM_contiguous_mixed`,
`kummerM_contiguous_down`, `kummerM_ode_contiguous`) and
`DLMF/Confluent/Recurrence/Contiguous.lean` (`iteratedDeriv_kummerM`,
`iterate_mulDerivMul_kummerM`, `iteratedDeriv_mul_cpow_kummerM`,
`iterate_mulDerivMul_exp_neg_kummerM`, `iteratedDeriv_exp_neg_kummerM`,
`iteratedDeriv_mul_cpow_exp_neg_kummerM`), where they are stated for the unregularized function
with `b ∉ {0, −1, …}`.
-/

public section

noncomputable section

open Set

namespace Complex

/-! ### Contiguous relations in regularized form -/

/-- **DLMF 13.3.1**, regularized: `(b − a) 𝐌(a − 1, b, z) + (2a − b + z) 𝐌(a, b, z)
− a 𝐌(a + 1, b, z) = 0`, for all complex `a`, `b`, `z`. -/
theorem regularizedHGFun_singleton_contiguous_upper (a b z : ℂ) :
    (b - a) * regularizedHGFun {a - 1} {b} z + (2 * a - b + z) * regularizedHGFun {a} {b} z -
      a * regularizedHGFun {a + 1} {b} z = 0 := by
  have h₁ := regularizedHGFun_add_one_singleton_sub (a - 1) b z
  rw [sub_add_cancel] at h₁
  linear_combination z * regularizedHGFun_singleton_eq_sub_mul_add_mul a b z - (b - a) * h₁ -
    a * regularizedHGFun_add_one_singleton_sub a b z

/-- **DLMF 13.3.2**, regularized: `𝐌(a, b − 1, z) + (1 − b − z) 𝐌(a, b, z)
+ z (b − a) 𝐌(a, b + 1, z) = 0`, for all complex `a`, `b`, `z`. -/
theorem regularizedHGFun_singleton_contiguous_lower (a b z : ℂ) :
    regularizedHGFun {a} {b - 1} z + (1 - b - z) * regularizedHGFun {a} {b} z +
      z * (b - a) * regularizedHGFun {a} {b + 1} z = 0 := by
  have h₁ := regularizedHGFun_singleton_sub_mul a (b - 1) z
  rw [sub_add_cancel, show b - 1 + 2 = b + 1 by ring] at h₁
  linear_combination h₁ - z * regularizedHGFun_singleton_eq_sub_mul_add_mul a b z

/-- **DLMF 13.3.5**, regularized: `(a + z) 𝐌(a, b, z) + z (a − b) 𝐌(a, b + 1, z)
− a 𝐌(a + 1, b, z) = 0`, for all complex `a`, `b`, `z`. -/
theorem regularizedHGFun_singleton_contiguous_upper_add_one_lower_add_one (a b z : ℂ) :
    (a + z) * regularizedHGFun {a} {b} z + z * (a - b) * regularizedHGFun {a} {b + 1} z -
      a * regularizedHGFun {a + 1} {b} z = 0 := by
  linear_combination z * regularizedHGFun_singleton_eq_sub_mul_add_mul a b z -
    a * regularizedHGFun_add_one_singleton_sub a b z

/-- **DLMF 13.3.6**, regularized: `(a − 1 + z) 𝐌(a, b, z) + (b − a) 𝐌(a − 1, b, z)
− 𝐌(a, b − 1, z) = 0`, for all complex `a`, `b`, `z`. -/
theorem regularizedHGFun_singleton_contiguous_upper_sub_one_lower_sub_one (a b z : ℂ) :
    (a - 1 + z) * regularizedHGFun {a} {b} z + (b - a) * regularizedHGFun {a - 1} {b} z -
      regularizedHGFun {a} {b - 1} z = 0 := by
  have h₁ := regularizedHGFun_add_one_singleton_sub (a - 1) (b - 1) z
  have h₂ := regularizedHGFun_singleton_eq_sub_mul_add_mul (a - 1) (b - 1) z
  rw [sub_add_cancel, sub_add_cancel] at h₁ h₂
  linear_combination -h₁ - h₂

/-- **DLMF 13.3.13**, regularized: `(a + 1) z 𝐌(a + 2, b + 2, z) + (b − z) 𝐌(a + 1, b + 1, z)
− 𝐌(a, b, z) = 0`, for all complex `a`, `b`, `z`. Multiplied by `a`, this is Kummer's equation
for `𝐌(a, b, ·)`. -/
theorem regularizedHGFun_singleton_contiguous_diagonal (a b z : ℂ) :
    (a + 1) * z * regularizedHGFun {a + 2} {b + 2} z +
      (b - z) * regularizedHGFun {a + 1} {b + 1} z - regularizedHGFun {a} {b} z = 0 := by
  have h₁ := regularizedHGFun_singleton_eq_sub_mul_add_mul (a + 1) (b + 1) z
  rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h₁
  linear_combination -regularizedHGFun_singleton_sub_mul_add_one_left a b z - z * h₁

/-! ### Contiguous relations for `Γ(b) 𝐌(a, b, z)` -/

/-- **DLMF 13.3.1** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `(b − a) M(a − 1, b, z)
+ (2a − b + z) M(a, b, z) − a M(a + 1, b, z) = 0`, for all complex `a`, `b`, `z`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_upper (a b z : ℂ) :
    (b - a) * (Gamma b * regularizedHGFun {a - 1} {b} z) +
      (2 * a - b + z) * (Gamma b * regularizedHGFun {a} {b} z) -
      a * (Gamma b * regularizedHGFun {a + 1} {b} z) = 0 := by
  linear_combination Gamma b * regularizedHGFun_singleton_contiguous_upper a b z

/-- **DLMF 13.3.2** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `b (b − 1) M(a, b − 1, z)
+ b (1 − b − z) M(a, b, z) + z (b − a) M(a, b + 1, z) = 0`, for `b ≠ 0, 1`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_lower (a : ℂ) {b : ℂ} (hb₀ : b ≠ 0)
    (hb₁ : b ≠ 1) (z : ℂ) :
    b * (b - 1) * (Gamma (b - 1) * regularizedHGFun {a} {b - 1} z) +
      b * (1 - b - z) * (Gamma b * regularizedHGFun {a} {b} z) +
      z * (b - a) * (Gamma (b + 1) * regularizedHGFun {a} {b + 1} z) = 0 := by
  have hΓ := Gamma_add_one (b - 1) (sub_ne_zero.2 hb₁)
  rw [sub_add_cancel] at hΓ
  linear_combination b * Gamma b * regularizedHGFun_singleton_contiguous_lower a b z -
    b * regularizedHGFun {a} {b - 1} z * hΓ +
    z * (b - a) * regularizedHGFun {a} {b + 1} z * Gamma_add_one b hb₀

/-- **DLMF 13.3.3** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `(a − b + 1) M(a, b, z)
− a M(a + 1, b, z) + (b − 1) M(a, b − 1, z) = 0`, for `b ≠ 1`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_upper_add_one_lower_sub_one (a : ℂ)
    {b : ℂ} (hb : b ≠ 1) (z : ℂ) :
    (a - b + 1) * (Gamma b * regularizedHGFun {a} {b} z) -
      a * (Gamma b * regularizedHGFun {a + 1} {b} z) +
      (b - 1) * (Gamma (b - 1) * regularizedHGFun {a} {b - 1} z) = 0 := by
  have hΓ := Gamma_add_one (b - 1) (sub_ne_zero.2 hb)
  have h₁ := regularizedHGFun_singleton_eq_sub_mul_add_mul a (b - 1) z
  rw [sub_add_cancel] at hΓ h₁
  linear_combination Gamma b * h₁ - regularizedHGFun {a} {b - 1} z * hΓ

/-- **DLMF 13.3.4** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `b M(a, b, z) − b M(a − 1, b, z)
− z M(a, b + 1, z) = 0`, for `b ≠ 0`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_upper_sub_one_lower_add_one (a : ℂ)
    {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    b * (Gamma b * regularizedHGFun {a} {b} z) - b * (Gamma b * regularizedHGFun {a - 1} {b} z) -
      z * (Gamma (b + 1) * regularizedHGFun {a} {b + 1} z) = 0 := by
  have h₁ := regularizedHGFun_add_one_singleton_sub (a - 1) b z
  rw [sub_add_cancel] at h₁
  linear_combination b * Gamma b * h₁ - z * regularizedHGFun {a} {b + 1} z * Gamma_add_one b hb

/-- **DLMF 13.3.5** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `b (a + z) M(a, b, z)
+ z (a − b) M(a, b + 1, z) − a b M(a + 1, b, z) = 0`, for `b ≠ 0`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_upper_add_one_lower_add_one (a : ℂ)
    {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    b * (a + z) * (Gamma b * regularizedHGFun {a} {b} z) +
      z * (a - b) * (Gamma (b + 1) * regularizedHGFun {a} {b + 1} z) -
      a * b * (Gamma b * regularizedHGFun {a + 1} {b} z) = 0 := by
  linear_combination b * Gamma b *
      regularizedHGFun_singleton_contiguous_upper_add_one_lower_add_one a b z +
    z * (a - b) * regularizedHGFun {a} {b + 1} z * Gamma_add_one b hb

/-- **DLMF 13.3.6** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `(a − 1 + z) M(a, b, z)
+ (b − a) M(a − 1, b, z) + (1 − b) M(a, b − 1, z) = 0`, for `b ≠ 1`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_upper_sub_one_lower_sub_one (a : ℂ)
    {b : ℂ} (hb : b ≠ 1) (z : ℂ) :
    (a - 1 + z) * (Gamma b * regularizedHGFun {a} {b} z) +
      (b - a) * (Gamma b * regularizedHGFun {a - 1} {b} z) +
      (1 - b) * (Gamma (b - 1) * regularizedHGFun {a} {b - 1} z) = 0 := by
  have hΓ := Gamma_add_one (b - 1) (sub_ne_zero.2 hb)
  rw [sub_add_cancel] at hΓ
  linear_combination Gamma b *
      regularizedHGFun_singleton_contiguous_upper_sub_one_lower_sub_one a b z +
    regularizedHGFun {a} {b - 1} z * hΓ

/-- **DLMF 13.3.13** for `M(a, b, z) = Γ(b) 𝐌(a, b, z)`: `(a + 1) z M(a + 2, b + 2, z)
+ (b + 1)(b − z) M(a + 1, b + 1, z) − b (b + 1) M(a, b, z) = 0`, for `b ≠ 0, −1`. -/
theorem Gamma_mul_regularizedHGFun_singleton_contiguous_diagonal (a : ℂ) {b : ℂ} (hb₀ : b ≠ 0)
    (hb₁ : b ≠ -1) (z : ℂ) :
    (a + 1) * z * (Gamma (b + 2) * regularizedHGFun {a + 2} {b + 2} z) +
      (b + 1) * (b - z) * (Gamma (b + 1) * regularizedHGFun {a + 1} {b + 1} z) -
      b * (b + 1) * (Gamma b * regularizedHGFun {a} {b} z) = 0 := by
  have hΓ := Gamma_add_one (b + 1) fun h => hb₁ (by linear_combination h)
  rw [show b + 1 + 1 = b + 2 by ring] at hΓ
  linear_combination
    (b + 1) * Gamma (b + 1) * regularizedHGFun_singleton_contiguous_diagonal a b z +
    (a + 1) * z * regularizedHGFun {a + 2} {b + 2} z * hΓ +
    (b + 1) * regularizedHGFun {a} {b} z * Gamma_add_one b hb₀

/-! ### Derivative formulas -/

/-- **DLMF 13.3.16**, regularized: `(d/dz)ⁿ 𝐌(a, b, z) = (a)ₙ 𝐌(a + n, b + n, z)`, for all
complex `a`, `b`, `z` and `n : ℕ`. -/
theorem iteratedDeriv_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    iteratedDeriv n (regularizedHGFun {a} {b}) =
      fun z => (ascPochhammer ℂ n).eval a * regularizedHGFun {a + n} {b + n} z := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, ih, ((hasDerivAt_regularizedHGFun_singleton _ _ z).const_mul _).deriv,
      ascPochhammer_succ_eval]
    simp only [Nat.cast_succ, ← add_assoc]
    ring

/-- The first step of DLMF 13.3.17: `(d/dz)(z · z^{c − 1} 𝐌(c, b, z)) = c z^{c − 1} 𝐌(c + 1, b, z)`
for `z` in the slit plane. -/
theorem hasDerivAt_mul_cpow_mul_regularizedHGFun_singleton (b c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (c - 1) * regularizedHGFun {c} {b} t))
      (c * z ^ (c - 1) * regularizedHGFun {c + 1} {b} z) z := by
  have h := (hasDerivAt_id z).mul (((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul
    (hasDerivAt_regularizedHGFun_singleton c b z))
  have hz₀ := mul_cpow_sub_one (slitPlane_ne_zero hz) (c - 1)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination (c - 1) * regularizedHGFun {c} {b} z * hz₀ -
    c * z ^ (c - 1) * regularizedHGFun_add_one_singleton_sub c b z

/-- **DLMF 13.3.17**: `(z d/dz z)ⁿ (z^{a − 1} 𝐌(a, b, z)) = (a)ₙ z^{a + n − 1} 𝐌(a + n, b, z)` on
the slit plane, for all complex `a`, `b` and `n : ℕ`; here `(z d/dz z)` is the operator
`g ↦ (z ↦ z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_cpow_mul_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    EqOn ((fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        fun z => z ^ (a - 1) * regularizedHGFun {a} {b} z)
      (fun z => (ascPochhammer ℂ n).eval a * z ^ (a + n - 1) * regularizedHGFun {a + n} {b} z)
      slitPlane := by
  have h := TauCeti.iterate_smul_deriv_smul_eqOn_of_tower (n := n)
    (F := fun k z => (ascPochhammer ℂ k).eval a * z ^ (a + k - 1) *
      regularizedHGFun {a + k} {b} z) isOpen_slitPlane fun k _ x hx => by
    have hk := ((hasDerivAt_mul_cpow_mul_regularizedHGFun_singleton b (a + k) hx).const_mul
      ((ascPochhammer ℂ k).eval a)).deriv
    simp only [smul_eq_mul]
    rw [show (fun t => t * ((ascPochhammer ℂ k).eval a * t ^ (a + k - 1) *
        regularizedHGFun {a + k} {b} t)) = fun t => (ascPochhammer ℂ k).eval a *
        (t * (t ^ (a + k - 1) * regularizedHGFun {a + k} {b} t)) from funext fun t => by ring,
      hk, ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc,
      show a + k + 1 - 1 = a + k by ring, ← mul_cpow_sub_one (slitPlane_ne_zero hx) (a + k)]
    ring
  simpa [smul_eq_mul] using h

/-- The first step of DLMF 13.3.18: `(d/dz)(z^{c − 1} 𝐌(a, c, z)) = z^{c − 2} 𝐌(a, c − 1, z)` for
`z` in the slit plane. -/
theorem hasDerivAt_cpow_mul_regularizedHGFun_singleton (a c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * regularizedHGFun {a} {c} t)
      (z ^ (c - 2) * regularizedHGFun {a} {c - 1} z) z := by
  have h := ((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul
    (hasDerivAt_regularizedHGFun_singleton a c z)
  have hz₀ := TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hz) (c - 2)
  have hB := regularizedHGFun_singleton_sub_mul a (c - 1) z
  rw [show c - 2 + 1 = c - 1 by ring] at hz₀
  rw [sub_add_cancel, show c - 1 + 2 = c + 1 by ring] at hB
  refine h.congr_deriv ?_
  simp only [id, show c - 1 - 1 = c - 2 by ring]
  linear_combination a * regularizedHGFun {a + 1} {c + 1} z * hz₀ - z ^ (c - 2) * hB

/-- **DLMF 13.3.18**, regularized: `(d/dz)ⁿ (z^{b − 1} 𝐌(a, b, z)) = z^{b − n − 1} 𝐌(a, b − n, z)`
on the slit plane, for all complex `a`, `b` and `n : ℕ`. -/
theorem iteratedDeriv_cpow_mul_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n fun t => t ^ (b - 1) * regularizedHGFun {a} {b} t)
      (fun z => z ^ (b - n - 1) * regularizedHGFun {a} {b - n} z) slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => t ^ (b - k - 1) * regularizedHGFun {a} {b - k} t) isOpen_slitPlane
    fun k _ x hx => (hasDerivAt_cpow_mul_regularizedHGFun_singleton a (b - k) hx).congr_deriv
      (by simp only [show b - ((k + 1 : ℕ) : ℂ) = b - k - 1 by push_cast; ring,
        show b - k - 1 - 1 = b - k - 2 by ring])
  simpa only [Nat.cast_zero, sub_zero] using h

/-- The first step of DLMF 13.3.19:
`(d/dz)(z · z^{b − c − 1} e^{−z} 𝐌(c, b, z)) = (b − c) z^{b − c − 1} e^{−z} 𝐌(c − 1, b, z)` for `z`
in the slit plane. -/
theorem hasDerivAt_mul_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (b c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (b - c - 1) * exp (-t) * regularizedHGFun {c} {b} t))
      ((b - c) * z ^ (b - c - 1) * exp (-z) * regularizedHGFun {c - 1} {b} z) z := by
  have h := (hasDerivAt_id z).mul ((((hasDerivAt_id z).cpow_const (c := b - c - 1) hz).mul
    (hasDerivAt_neg z).cexp).mul (hasDerivAt_regularizedHGFun_singleton c b z))
  have hz₀ := mul_cpow_sub_one (slitPlane_ne_zero hz) (b - c - 1)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination
    -(z ^ (b - c - 1) * exp (-z)) * regularizedHGFun_singleton_contiguous_upper c b z -
    z ^ (b - c - 1) * exp (-z) * c * regularizedHGFun_add_one_singleton_sub c b z +
    (b - c - 1) * exp (-z) * regularizedHGFun {c} {b} z * hz₀

/-- **DLMF 13.3.19**: `(z d/dz z)ⁿ (z^{b − a − 1} e^{−z} 𝐌(a, b, z))
= (b − a)ₙ z^{b − a + n − 1} e^{−z} 𝐌(a − n, b, z)` on the slit plane, for all complex `a`, `b`
and `n : ℕ`; here `(z d/dz z)` is the operator `g ↦ (z ↦ z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    EqOn ((fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        fun z => z ^ (b - a - 1) * exp (-z) * regularizedHGFun {a} {b} z)
      (fun z => (ascPochhammer ℂ n).eval (b - a) * z ^ (b - a + n - 1) * exp (-z) *
        regularizedHGFun {a - n} {b} z) slitPlane := by
  have h := TauCeti.iterate_smul_deriv_smul_eqOn_of_tower (n := n)
    (F := fun k z => (ascPochhammer ℂ k).eval (b - a) * z ^ (b - a + k - 1) * exp (-z) *
      regularizedHGFun {a - k} {b} z) isOpen_slitPlane fun k _ x hx => by
    have hk := ((hasDerivAt_mul_cpow_mul_exp_neg_mul_regularizedHGFun_singleton b (a - k)
      hx).const_mul ((ascPochhammer ℂ k).eval (b - a))).deriv
    simp only [smul_eq_mul]
    rw [show (fun t => t * ((ascPochhammer ℂ k).eval (b - a) * t ^ (b - a + k - 1) * exp (-t) *
        regularizedHGFun {a - k} {b} t)) = fun t => (ascPochhammer ℂ k).eval (b - a) *
        (t * (t ^ (b - (a - k) - 1) * exp (-t) * regularizedHGFun {a - k} {b} t)) from
        funext fun t => by rw [show b - a + k - 1 = b - (a - k) - 1 by ring]; ring,
      hk, ascPochhammer_succ_eval,
      show b - a + ((k + 1 : ℕ) : ℂ) - 1 = b - (a - k) - 1 + 1 by push_cast; ring,
      TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hx),
      show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring]
    ring
  simpa only [smul_eq_mul, Nat.cast_zero, sub_zero, add_zero, ascPochhammer_zero,
    Polynomial.eval_one, one_mul] using h

/-- The first step of DLMF 13.3.20: `(d/dz)(e^{−z} 𝐌(a, b, z)) = −(b − a) e^{−z} 𝐌(a, b + 1, z)`,
for all complex `a`, `b`, `z`. -/
theorem hasDerivAt_exp_neg_mul_regularizedHGFun_singleton (a b z : ℂ) :
    HasDerivAt (fun t => exp (-t) * regularizedHGFun {a} {b} t)
      (-(b - a) * (exp (-z) * regularizedHGFun {a} {b + 1} z)) z := by
  refine ((hasDerivAt_neg z).cexp.mul (hasDerivAt_regularizedHGFun_singleton a b z)).congr_deriv ?_
  linear_combination -exp (-z) * regularizedHGFun_singleton_eq_sub_mul_add_mul a b z

/-- **DLMF 13.3.20**, regularized: `(d/dz)ⁿ (e^{−z} 𝐌(a, b, z))
= (−1)ⁿ (b − a)ₙ e^{−z} 𝐌(a, b + n, z)`, for all complex `a`, `b`, `z` and `n : ℕ`. -/
theorem iteratedDeriv_exp_neg_mul_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    iteratedDeriv n (fun t => exp (-t) * regularizedHGFun {a} {b} t) =
      fun z => (-1) ^ n * (ascPochhammer ℂ n).eval (b - a) *
        (exp (-z) * regularizedHGFun {a} {b + n} z) := by
  have h := TauCeti.iteratedDeriv_eq_of_derivative_tower
    (F := fun k z => (-1) ^ k * (ascPochhammer ℂ k).eval (b - a) *
      (exp (-z) * regularizedHGFun {a} {b + k} z))
    (fun k x => ((hasDerivAt_exp_neg_mul_regularizedHGFun_singleton a (b + k) x).const_mul
      ((-1) ^ k * (ascPochhammer ℂ k).eval (b - a))).congr_deriv (by
        rw [ascPochhammer_succ_eval, pow_succ, Nat.cast_succ, ← add_assoc]
        ring)) n
  simpa only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero,
    add_zero] using h

/-- The first step of DLMF 13.3.21:
`(d/dz)(z^{c − 1} e^{−z} 𝐌(a, c, z)) = z^{c − 2} e^{−z} 𝐌(a − 1, c − 1, z)` for `z` in the slit
plane. -/
theorem hasDerivAt_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (a c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * exp (-t) * regularizedHGFun {a} {c} t)
      (z ^ (c - 2) * exp (-z) * regularizedHGFun {a - 1} {c - 1} z) z := by
  have h := (((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul (hasDerivAt_neg z).cexp).mul
    (hasDerivAt_regularizedHGFun_singleton a c z)
  have hz₀ := TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hz) (c - 2)
  have hD := regularizedHGFun_singleton_contiguous_diagonal (a - 1) (c - 1) z
  rw [show c - 2 + 1 = c - 1 by ring] at hz₀
  rw [sub_add_cancel, sub_add_cancel, show a - 1 + 2 = a + 1 by ring,
    show c - 1 + 2 = c + 1 by ring] at hD
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id, show c - 1 - 1 = c - 2 by ring]
  linear_combination z ^ (c - 2) * exp (-z) * hD + exp (-z) *
    (a * regularizedHGFun {a + 1} {c + 1} z - regularizedHGFun {a} {c} z) * hz₀

/-- **DLMF 13.3.21**, regularized: `(d/dz)ⁿ (z^{b − 1} e^{−z} 𝐌(a, b, z))
= z^{b − n − 1} e^{−z} 𝐌(a − n, b − n, z)` on the slit plane, for all complex `a`, `b` and
`n : ℕ`. -/
theorem iteratedDeriv_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n fun t => t ^ (b - 1) * exp (-t) * regularizedHGFun {a} {b} t)
      (fun z => z ^ (b - n - 1) * exp (-z) * regularizedHGFun {a - n} {b - n} z) slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => t ^ (b - k - 1) * exp (-t) * regularizedHGFun {a - k} {b - k} t)
    isOpen_slitPlane fun k _ x hx =>
      (hasDerivAt_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (a - k) (b - k) hx).congr_deriv
        (by simp only [show b - ((k + 1 : ℕ) : ℂ) = b - k - 1 by push_cast; ring,
          show a - ((k + 1 : ℕ) : ℂ) = a - k - 1 by push_cast; ring,
          show b - k - 1 - 1 = b - k - 2 by ring])
  simpa only [Nat.cast_zero, sub_zero] using h

end Complex
