/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Derivatives and contiguous relations of Tricomi's function

The derivative `U'(a, b, z) = -a U(a + 1, b + 1, z)` of Tricomi's function (DLMF 13.3.22), its
iterated form (DLMF 13.3.23), the contiguous relations DLMF 13.3.8–13.3.12 and 13.3.14, and the
derivative formulas DLMF 13.3.24–13.3.28 for `n : ℕ`, in which the operator `(z d/dz z)ⁿ` is the
`n`-th iterate of `g ↦ (z ↦ z (d/dz)(z g(z)))` and the powers `z ^ s` are principal.

For `a ≠ 1`, shifting the derivative formula gives a primitive on the slit plane.

Write `L(a, b, w) = Complex.kummerULog a b w` for the entire logarithmic lift, so that the
principal branch is `U(a, b, z) = L(a, b, log z)`. The derivative, the contiguous relations 13.3.9,
13.3.10 and 13.3.14, and the relation between `U(a, b, z)`, `U(a + 1, b + 1, z)` and
`U(a + 1, b + 2, z)` are first proved for `L`, then read on the principal branch.
For `b ∉ ℤ` the function `Complex.kummerULog a b` is `π / sin πb` times Tricomi's bracket
`Complex.kummerUBracket a b`, a combination of two regularized Kummer functions, and the
statements for the bracket follow from the derivative and the contiguous relations of the
regularized Kummer function with `(Γ s)⁻¹ = s (Γ (s + 1))⁻¹`. As both sides are
continuous in `b` and the complement of the integers is dense, they extend to integer `b`. Two
relations, DLMF 13.3.9 and 13.3.10, are proved in this way; the others are
linear combinations of these at shifted parameters.

The contiguous relations for the principal branch need `z ≠ 0`, except for DLMF 13.3.9, which
holds for all `z`; the derivative formulas need `z` in the slit plane, where `U(a, b, ·)` is
holomorphic. Each derivative formula DLMF 13.3.24–13.3.28 is the `n`-fold iterate of a first
step, the derivative 13.3.22 rewritten by one of the contiguous relations.

## Main results

* `Complex.hasDerivAt_kummerULog`: `∂_w L(a, b, w) = -a e^w L(a + 1, b + 1, w)`.
* `Complex.hasDerivAt_kummerULog_log_add`: the derivative of `z ↦ L(a, b, log z + w)`, which is
  DLMF 13.3.22 on every branch of `U`, and
  `Complex.hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one`: its form for `e^w = -1`.
* `Complex.hasDerivAt_kummerU`, `Complex.deriv_kummerU`: DLMF 13.3.22.
* `Complex.hasDerivAt_neg_kummerU_sub_one_div` — for `a ≠ 1`, a primitive of `U(a, b, z)` on the
  slit plane is `-U(a - 1, b - 1, z) / (a - 1)` (DLMF 13.10.2).
* `Complex.iteratedDeriv_kummerU`: DLMF 13.3.23.
* `Complex.kummerULog_contiguous_upper_add_one_lower_sub_one`,
  `Complex.kummerULog_contiguous_upper_sub_one_lower_add_one`,
  `Complex.kummerULog_contiguous_diagonal`: DLMF 13.3.9, 13.3.10 and 13.3.14 on the logarithmic
  plane.
* `Complex.kummerULog_add_mul_add_one_add_one`, `Complex.kummerU_add_mul_add_one_add_one`:
  `U(a, b, z) + b U(a + 1, b + 1, z) = z U(a + 1, b + 2, z)`, on the logarithmic plane and on the
  principal branch.
* `Complex.kummerU_contiguous_lower` (13.3.8),
  `Complex.kummerU_contiguous_upper_add_one_lower_sub_one` (13.3.9),
  `Complex.kummerU_contiguous_upper_sub_one_lower_add_one` (13.3.10),
  `Complex.kummerU_contiguous_upper_add_one_lower_add_one` (13.3.11),
  `Complex.kummerU_contiguous_upper_sub_one_lower_sub_one` (13.3.12),
  `Complex.kummerU_contiguous_diagonal` (13.3.14).
* `Complex.iterate_mul_deriv_mul_cpow_mul_kummerU` (DLMF 13.3.24),
  `Complex.iteratedDeriv_cpow_mul_kummerU` (13.3.25),
  `Complex.iterate_mul_deriv_mul_cpow_mul_exp_neg_mul_kummerU` (13.3.26),
  `Complex.iteratedDeriv_exp_neg_mul_kummerU` (13.3.27),
  `Complex.iteratedDeriv_cpow_mul_exp_neg_mul_kummerU` (13.3.28), with their first steps
  `Complex.hasDerivAt_mul_cpow_mul_kummerU` and its companions.

`Complex.hasDerivAt_neg_kummerU_sub_one_div` is adapted from B. Braams,
`lean-DLMF`, `DLMF/Confluent/Integrals/Laplace.lean`
(<https://github.com/bjbraams/lean-DLMF>), DLMF §13.10(i).

## References

* NIST Digital Library of Mathematical Functions, [§13.10](https://dlmf.nist.gov/13.10).
* NIST Digital Library of Mathematical Functions, 13.3.8–13.3.12, 13.3.14 and 13.3.22–13.3.28,
  <https://dlmf.nist.gov/13.3>.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (6.5.8) and (6.5.10)–(6.5.15).

The route through noninteger `b` and the limit in `b` is adapted from B. Braams, `lean-DLMF`,
`DLMF/Confluent/Recurrence/Contiguous.lean` and `DLMF/Confluent/Recurrence/TricomiDerivatives.lean`,
<https://github.com/bjbraams/lean-DLMF>.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-! ### Tricomi's bracket -/

/-- The derivative of Tricomi's bracket in the logarithmic coordinate:
`∂_w F(a, b, w) = a e^w F(a + 1, b + 1, w)`. -/
private theorem hasDerivAt_kummerUBracket (a b w : ℂ) :
    HasDerivAt (kummerUBracket a b) (a * exp w * kummerUBracket (a + 1) (b + 1) w) w := by
  have hF (a b : ℂ) : HasDerivAt (fun w => regularizedHGFun {a} {b} (exp w))
      (a * regularizedHGFun {a + 1} {b + 1} (exp w) * exp w) w :=
    (hasDerivAt_regularizedHGFun_singleton a b (exp w)).comp w (hasDerivAt_exp w)
  have hE : HasDerivAt (fun w => exp ((1 - b) * w)) (exp ((1 - b) * w) * ((1 - b) * 1)) w :=
    ((hasDerivAt_id w).const_mul (1 - b)).cexp
  have h := ((hF a b).div_const (Gamma (a - b + 1))).sub
    ((hE.mul (hF (a - b + 1) (2 - b))).div_const (Gamma a))
  rw [funext (kummerUBracket_def a b)]
  refine h.congr_deriv ?_
  have h₁ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  have h₂ := regularizedHGFun_singleton_sub_mul (a - b + 1) (1 - b) (exp w)
  have h₃ : exp ((1 - (b + 1)) * w) * exp w = exp ((1 - b) * w) := by
    rw [← exp_add]
    ring_nf
  -- Match the shifted function arguments in h₂ and the target to those in h:
  -- linear_combination treats function values as atoms, so ring cannot align their arguments.
  rw [show (1 : ℂ) - b + 1 = 2 - b by ring, show (1 : ℂ) - b + 2 = 2 - b + 1 by ring] at h₂
  rw [kummerUBracket_def, show a + 1 - (b + 1) + 1 = a - b + 1 by ring,
    show (2 : ℂ) - (b + 1) = 1 - b by ring]
  simp only [div_eq_mul_inv]
  linear_combination (Gamma a)⁻¹ * exp ((1 - b) * w) * h₂ +
    a * regularizedHGFun {a - b + 1} {1 - b} (exp w) * (Gamma (a + 1))⁻¹ * h₃ -
    exp ((1 - b) * w) * regularizedHGFun {a - b + 1} {1 - b} (exp w) * h₁

/-- The bracket form of DLMF 13.3.9: `F(a, b, w) - a F(a + 1, b, w) + F(a, b - 1, w) = 0`. -/
private theorem kummerUBracket_contiguous_upper_add_one_lower_sub_one (a b w : ℂ) :
    kummerUBracket a b w - a * kummerUBracket (a + 1) b w + kummerUBracket a (b - 1) w = 0 := by
  have h₁ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  have h₂ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - b + 1)
  have h₃ := regularizedHGFun_singleton_eq_sub_mul_add_mul a (b - 1) (exp w)
  have h₄ := regularizedHGFun_add_one_singleton_sub (a - b + 1) (2 - b) (exp w)
  have h₅ : exp ((1 - (b - 1)) * w) = exp w * exp ((1 - b) * w) := by
    rw [← exp_add]
    ring_nf
  rw [sub_add_cancel] at h₃
  -- Align the bracket's shifted arguments with h₁–h₄ before linear_combination treats
  -- the regularized function values as atoms; ring alone cannot rewrite their arguments.
  simp only [kummerUBracket_def, h₅, show a + 1 - b + 1 = a - b + 1 + 1 by ring,
    show a - (b - 1) + 1 = a - b + 1 + 1 by ring, show (2 : ℂ) - (b - 1) = 2 - b + 1 by ring]
  simp only [div_eq_mul_inv]
  linear_combination regularizedHGFun {a} {b} (exp w) * h₂ +
    (Gamma (a - b + 1 + 1))⁻¹ * h₃ +
    exp ((1 - b) * w) * (Gamma a)⁻¹ * h₄ -
    exp ((1 - b) * w) * regularizedHGFun {a - b + 1 + 1} {2 - b} (exp w) * h₁

/-- The bracket form of DLMF 13.3.10:
`(b - a) F(a, b, w) + F(a - 1, b, w) + e^w F(a, b + 1, w) = 0`. -/
private theorem kummerUBracket_contiguous_upper_sub_one_lower_add_one (a b w : ℂ) :
    (b - a) * kummerUBracket a b w + kummerUBracket (a - 1) b w +
      exp w * kummerUBracket a (b + 1) w = 0 := by
  have h₁ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - 1)
  have h₂ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - b)
  have h₃ := regularizedHGFun_add_one_singleton_sub (a - 1) b (exp w)
  have h₄ := regularizedHGFun_singleton_eq_sub_mul_add_mul (a - b) (1 - b) (exp w)
  have h₅ : exp w * exp ((1 - (b + 1)) * w) = exp ((1 - b) * w) := by
    rw [← exp_add]
    ring_nf
  rw [sub_add_cancel] at h₁ h₃
  -- Align the shifted arguments in h₄ and the bracket with h₁–h₃. The ring normalization
  -- in linear_combination cannot identify function values at algebraically equal arguments.
  rw [show (1 : ℂ) - b + 1 = 2 - b by ring] at h₄
  simp only [kummerUBracket_def, show a - 1 - b + 1 = a - b by ring,
    show a - (b + 1) + 1 = a - b by ring, show (2 : ℂ) - (b + 1) = 1 - b by ring]
  simp only [div_eq_mul_inv]
  linear_combination
    (regularizedHGFun {a - 1} {b} (exp w) + exp w * regularizedHGFun {a} {b + 1} (exp w)) * h₂ +
    (b - a) * (Gamma (a - b + 1))⁻¹ * h₃ -
    exp ((1 - b) * w) * (Gamma a)⁻¹ * h₄ -
    exp ((1 - b) * w) * regularizedHGFun {a - b} {2 - b} (exp w) * h₁ -
    regularizedHGFun {a - b} {1 - b} (exp w) * (Gamma a)⁻¹ * h₅

/-! ### The logarithmic plane -/

/-- The bracket formula at `b + 1`, with the factor `π / sin πb` of the formula at `b`. -/
private theorem kummerULog_add_one_eq (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (w : ℂ) :
    kummerULog a (b + 1) w = -(π / sin (π * b)) * kummerUBracket a (b + 1) w := by
  rw [kummerULog_eq_div_sin a (fun n h => hb (n - 1) (by push_cast; linear_combination h)),
    mul_add, mul_one, sin_add_pi, div_neg]

/-- The bracket formula at `b - 1`, with the factor `π / sin πb` of the formula at `b`. -/
private theorem kummerULog_sub_one_eq (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (w : ℂ) :
    kummerULog a (b - 1) w = -(π / sin (π * b)) * kummerUBracket a (b - 1) w := by
  rw [kummerULog_eq_div_sin a (fun n h => hb (n + 1) (by push_cast; linear_combination h)),
    mul_sub, mul_one, sin_sub_pi, div_neg]

/-- The contiguous relation DLMF 13.3.9 for Tricomi's function on the logarithmic plane:
`L(a, b, w) - a L(a + 1, b, w) - L(a, b - 1, w) = 0`, for all `a`, `b` and `w`. -/
theorem kummerULog_contiguous_upper_add_one_lower_sub_one (a b w : ℂ) :
    kummerULog a b w - a * kummerULog (a + 1) b w - kummerULog a (b - 1) w = 0 := by
  refine congrFun (eq_of_forall_ne_intCast (g := fun _ => 0) (f := fun b =>
    kummerULog a b w - a * kummerULog (a + 1) b w - kummerULog a (b - 1) w)
    (by fun_prop) continuous_const ?_) b
  intro c hc
  simp only [kummerULog_eq_div_sin _ hc, kummerULog_sub_one_eq a hc]
  linear_combination π / sin (π * c) *
    kummerUBracket_contiguous_upper_add_one_lower_sub_one a c w

/-- The contiguous relation DLMF 13.3.10 for Tricomi's function on the logarithmic plane:
`(b - a) L(a, b, w) + L(a - 1, b, w) - e^w L(a, b + 1, w) = 0`, for all `a`, `b`
and `w`. -/
theorem kummerULog_contiguous_upper_sub_one_lower_add_one (a b w : ℂ) :
    (b - a) * kummerULog a b w + kummerULog (a - 1) b w - exp w * kummerULog a (b + 1) w = 0 := by
  refine congrFun (eq_of_forall_ne_intCast (g := fun _ => 0) (f := fun b =>
    (b - a) * kummerULog a b w + kummerULog (a - 1) b w - exp w * kummerULog a (b + 1) w)
    (by fun_prop) continuous_const ?_) b
  intro c hc
  simp only [kummerULog_eq_div_sin _ hc, kummerULog_add_one_eq a hc]
  linear_combination π / sin (π * c) *
    kummerUBracket_contiguous_upper_sub_one_lower_add_one a c w

/-- The contiguous relation combining `L(a, b, w)` and `L(a + 1, b + 1, w)`, at every `w`:
`L(a, b, w) + b L(a + 1, b + 1, w) = e^w L(a + 1, b + 2, w)`. -/
theorem kummerULog_add_mul_add_one_add_one (a b w : ℂ) :
    kummerULog a b w + b * kummerULog (a + 1) (b + 1) w =
      exp w * kummerULog (a + 1) (b + 2) w := by
  have h₁ := kummerULog_contiguous_upper_add_one_lower_sub_one a (b + 1) w
  have h₂ := kummerULog_contiguous_upper_sub_one_lower_add_one (a + 1) (b + 1) w
  rw [add_sub_cancel_right] at h₁ h₂
  rw [add_assoc b, one_add_one_eq_two] at h₂
  linear_combination h₂ - h₁

/-- The contiguous relation DLMF 13.3.14 on the logarithmic plane, at every `w`:
`(a + 1) e^w L(a + 2, b + 2, w) + (e^w - b) L(a + 1, b + 1, w) - L(a, b, w) = 0`. -/
theorem kummerULog_contiguous_diagonal (a b w : ℂ) :
    (a + 1) * exp w * kummerULog (a + 2) (b + 2) w +
      (exp w - b) * kummerULog (a + 1) (b + 1) w - kummerULog a b w = 0 := by
  have h := kummerULog_contiguous_upper_add_one_lower_sub_one (a + 1) (b + 2) w
  rw [show a + 1 + 1 = a + 2 by ring, show b + 2 - 1 = b + 1 by ring] at h
  linear_combination -kummerULog_add_mul_add_one_add_one a b w - exp w * h

/-- The derivative of Tricomi's function on the logarithmic plane,
`∂_w L(a, b, w) = -a e^w L(a + 1, b + 1, w)`, for all `a`, `b` and `w` (DLMF 13.3.22 in the
logarithmic coordinate). -/
theorem hasDerivAt_kummerULog (a b w : ℂ) :
    HasDerivAt (kummerULog a b) (-a * exp w * kummerULog (a + 1) (b + 1) w) w := by
  let G : ℂ × ℂ → ℂ := fun p => kummerULog a p.1 p.2
  have hG : Differentiable ℂ G := by fun_prop
  have hderiv (c : ℂ) : fderiv ℂ G (c, w) (0, 1) = deriv (kummerULog a c) w := by
    simpa only [G, Function.comp_def, id_eq] using
      ((hG (c, w)).hasFDerivAt.comp_hasDerivAt w
        ((hasDerivAt_const w c).prodMk (hasDerivAt_id w))).deriv.symm
  have hcf : Continuous (fderiv ℂ G) := hG.fderiv_of_finiteDimensional.continuous
  have hcont : Continuous fun c => fderiv ℂ G (c, w) (0, 1) := by fun_prop
  have h := congrFun (eq_of_forall_ne_intCast (g := fun _ => 0) (f := fun c =>
    fderiv ℂ G (c, w) (0, 1) + a * exp w * kummerULog (a + 1) (c + 1) w)
    (hcont.add (by fun_prop)) continuous_const ?_) b
  · have hd : DifferentiableAt ℂ (kummerULog a b) w := by fun_prop
    refine hd.hasDerivAt.congr_deriv ?_
    rw [← hderiv]
    linear_combination h
  · intro c hc
    have hfun : kummerULog a c = fun w => π / sin (π * c) * kummerUBracket a c w :=
      funext fun w => kummerULog_eq_div_sin a hc w
    rw [hderiv, hfun, ((hasDerivAt_kummerUBracket a c w).const_mul _).deriv,
      kummerULog_add_one_eq _ hc]
    ring

/-- The derivative of a shifted branch of Tricomi's function: on the slit plane, for all `a`, `b`
and `w`, `d/dz L(a, b, log z + w) = -a e^w L(a + 1, b + 1, log z + w)`. This is DLMF 13.3.22 for
`z ↦ U(a, b, e^w z)`; at `w = ±πi`, where `e^w = -1`, the derivative of `U(a, b, e^{±πi} z)` is
`a U(a + 1, b + 1, e^{±πi} z)`. -/
theorem hasDerivAt_kummerULog_log_add (a b w : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => kummerULog a b (log t + w))
      (-a * exp w * kummerULog (a + 1) (b + 1) (log z + w)) z := by
  have hz₀ := slitPlane_ne_zero hz
  refine ((hasDerivAt_kummerULog a b _).comp z ((hasDerivAt_log hz).add_const w)).congr_deriv ?_
  rw [exp_add, exp_log hz₀]
  field_simp

/-- For `e^c = -1`, the derivative of `z ↦ U(a, b, e^c z)` on the slit plane is
`a U(a + 1, b + 1, e^c z)`. Here `U(a, b, e^c z)` is Tricomi's function on the logarithmic plane at
`log z + c`. -/
theorem hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (a b : ℂ) {c : ℂ}
    (hc : exp c = -1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => kummerULog a b (log t + c))
      (a * kummerULog (a + 1) (b + 1) (log z + c)) z :=
  (hasDerivAt_kummerULog_log_add a b c hz).congr_deriv (by rw [hc]; ring)

/-! ### The principal branch -/

/-- **The derivative of Tricomi's function** (DLMF 13.3.22):
`U'(a, b, z) = -a U(a + 1, b + 1, z)` on the slit plane, for all `a` and `b`. -/
theorem hasDerivAt_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (kummerU a b) (-a * kummerU (a + 1) (b + 1) z) z := by
  have hz₀ := slitPlane_ne_zero hz
  rw [funext (kummerU_def a b)]
  refine ((hasDerivAt_kummerULog a b (log z)).comp z (hasDerivAt_log hz)).congr_deriv ?_
  rw [exp_log hz₀, kummerU_def]
  field_simp

/-- **A primitive of `U`** (DLMF 13.10.2): for `a ≠ 1`, the function `-U(a - 1, b - 1, ·)/(a - 1)`
has derivative `U(a, b, z)` at every `z` in the slit plane, for every `b`. -/
theorem hasDerivAt_neg_kummerU_sub_one_div {a : ℂ} (ha : a ≠ 1) (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => -kummerU (a - 1) (b - 1) w / (a - 1)) (kummerU a b z) z := by
  have h := (hasDerivAt_kummerU (a - 1) (b - 1) hz).neg.div_const (a - 1)
  rwa [sub_add_cancel, sub_add_cancel, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ (sub_ne_zero.2 ha)] at h

/-- The derivative of Tricomi's function (DLMF 13.3.22), as a value of `deriv`. -/
theorem deriv_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (kummerU a b) z = -a * kummerU (a + 1) (b + 1) z :=
  (hasDerivAt_kummerU a b hz).deriv

/-- The iterated derivatives of Tricomi's function (DLMF 13.3.23):
`(d/dz)ⁿ U(a, b, z) = (-1)ⁿ (a)ₙ U(a + n, b + n, z)` on the slit plane. -/
theorem iteratedDeriv_kummerU (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n (kummerU a b))
      (fun z => (-1) ^ n * (ascPochhammer ℂ n).eval a * kummerU (a + n) (b + n) z)
      slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k z => (-1) ^ k * (ascPochhammer ℂ k).eval a * kummerU (a + k) (b + k) z)
    isOpen_slitPlane fun k _ x hx =>
      ((hasDerivAt_kummerU (a + k) (b + k) hx).const_mul _).congr_deriv (by
        rw [ascPochhammer_succ_eval]
        push_cast
        ring_nf)
  simpa using h

/-- The contiguous relation DLMF 13.3.9:
`U(a, b, z) - a U(a + 1, b, z) - U(a, b - 1, z) = 0`, for all `a`, `b` and `z`. -/
theorem kummerU_contiguous_upper_add_one_lower_sub_one (a b z : ℂ) :
    kummerU a b z - a * kummerU (a + 1) b z - kummerU a (b - 1) z = 0 := by
  simpa only [kummerU_def] using kummerULog_contiguous_upper_add_one_lower_sub_one a b (log z)

/-- The contiguous relation DLMF 13.3.10:
`(b - a) U(a, b, z) + U(a - 1, b, z) - z U(a, b + 1, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_upper_sub_one_lower_add_one (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (b - a) * kummerU a b z + kummerU (a - 1) b z - z * kummerU a (b + 1) z = 0 := by
  simpa only [kummerU_def, exp_log hz] using
    kummerULog_contiguous_upper_sub_one_lower_add_one a b (log z)

/-- The contiguous relation DLMF 13.3.8 in the lower parameter:
`(b - a - 1) U(a, b - 1, z) + (1 - b - z) U(a, b, z) + z U(a, b + 1, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_lower (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (b - a - 1) * kummerU a (b - 1) z + (1 - b - z) * kummerU a b z +
      z * kummerU a (b + 1) z = 0 := by
  have h₁ := kummerU_contiguous_upper_add_one_lower_sub_one a b z
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one a (b + 1) z
  have h₃ := kummerU_contiguous_upper_sub_one_lower_add_one (a + 1) b hz
  rw [add_sub_cancel_right] at h₂ h₃
  linear_combination -(b - a - 1) * h₁ + z * h₂ - a * h₃

/-- The contiguous relation DLMF 13.3.11:
`(a + z) U(a, b, z) - z U(a, b + 1, z) + a (b - a - 1) U(a + 1, b, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_upper_add_one_lower_add_one (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (a + z) * kummerU a b z - z * kummerU a (b + 1) z +
      a * (b - a - 1) * kummerU (a + 1) b z = 0 := by
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one a (b + 1) z
  have h₃ := kummerU_contiguous_upper_sub_one_lower_add_one (a + 1) b hz
  rw [add_sub_cancel_right] at h₂ h₃
  linear_combination a * h₃ - z * h₂

/-- The contiguous relation DLMF 13.3.12:
`(a - 1 + z) U(a, b, z) - U(a - 1, b, z) + (a - b + 1) U(a, b - 1, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_upper_sub_one_lower_sub_one (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (a - 1 + z) * kummerU a b z - kummerU (a - 1) b z +
      (a - b + 1) * kummerU a (b - 1) z = 0 := by
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one a (b - 1) hz
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one (a - 1) b z
  rw [sub_add_cancel] at h₁ h₂
  linear_combination -h₁ - h₂

/-- The contiguous relation combining `U(a, b, z)` and `U(a + 1, b + 1, z)`:
`U(a, b, z) + b U(a + 1, b + 1, z) = z U(a + 1, b + 2, z)` for `z ≠ 0`. -/
theorem kummerU_add_mul_add_one_add_one (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU a b z + b * kummerU (a + 1) (b + 1) z = z * kummerU (a + 1) (b + 2) z := by
  simpa only [kummerU_def, exp_log hz] using kummerULog_add_mul_add_one_add_one a b (log z)

/-- The contiguous relation DLMF 13.3.14, Kummer's equation for `U` in contiguous form:
`(a + 1) z U(a + 2, b + 2, z) + (z - b) U(a + 1, b + 1, z) - U(a, b, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_diagonal (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (a + 1) * z * kummerU (a + 2) (b + 2) z + (z - b) * kummerU (a + 1) (b + 1) z -
      kummerU a b z = 0 := by
  simpa only [kummerU_def, exp_log hz] using kummerULog_contiguous_diagonal a b (log z)

/-! ### Derivative formulas -/

/-- The first step of DLMF 13.3.24:
`(d/dz)(z · z^{c − 1} U(c, b, z)) = c (c − b + 1) z^{c − 1} U(c + 1, b, z)` on the slit plane. -/
theorem hasDerivAt_mul_cpow_mul_kummerU (b c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (c - 1) * kummerU c b t))
      (c * (c - b + 1) * z ^ (c - 1) * kummerU (c + 1) b z) z := by
  have hz₀ := slitPlane_ne_zero hz
  have h := (hasDerivAt_id z).mul (((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul
    (hasDerivAt_kummerU c b hz))
  have hp := mul_cpow_sub_one hz₀ (c - 1)
  have hR := kummerU_contiguous_upper_sub_one_lower_add_one (c + 1) b hz₀
  rw [add_sub_cancel_right] at hR
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination (c - 1) * kummerU c b z * hp + c * z ^ (c - 1) * hR

/-- **DLMF 13.3.24**: `(z d/dz z)ⁿ (z^{a − 1} U(a, b, z))
= (a)ₙ (a − b + 1)ₙ z^{a + n − 1} U(a + n, b, z)` on the slit plane, for all complex `a`, `b` and
`n : ℕ`; here `(z d/dz z)` is the operator `g ↦ (z ↦ z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_cpow_mul_kummerU (n : ℕ) (a b : ℂ) :
    EqOn ((fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        fun z => z ^ (a - 1) * kummerU a b z)
      (fun z => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a - b + 1) *
        z ^ (a + n - 1) * kummerU (a + n) b z) slitPlane := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => t)
    (F := fun k z => (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) *
      z ^ (a + k - 1) * kummerU (a + k) b z) isOpen_slitPlane fun k _ x hx => by
    have hk := ((hasDerivAt_mul_cpow_mul_kummerU b (a + k) hx).const_mul
      ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1))).deriv
    simp only [smul_eq_mul]
    have hfun : (fun t => t * ((ascPochhammer ℂ k).eval a *
        (ascPochhammer ℂ k).eval (a - b + 1) * t ^ (a + k - 1) * kummerU (a + k) b t)) =
        fun t => (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) *
          (t * (t ^ (a + k - 1) * kummerU (a + k) b t)) := by
      funext t
      ring
    rw [hfun, hk, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc,
      add_sub_cancel_right, ← mul_cpow_sub_one (slitPlane_ne_zero hx) (a + k)]
    ring
  simpa only [smul_eq_mul, ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero,
    add_zero] using h

/-- The first step of DLMF 13.3.25:
`(d/dz)(z^{c − 1} U(a, c, z)) = −(a − c + 1) z^{c − 2} U(a, c − 1, z)` on the slit plane. -/
theorem hasDerivAt_cpow_mul_kummerU (a c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * kummerU a c t)
      (-(a - c + 1) * z ^ (c - 2) * kummerU a (c - 1) z) z := by
  have hz₀ := slitPlane_ne_zero hz
  have h := ((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul (hasDerivAt_kummerU a c hz)
  have hp := TauCeti.cpow_add_one_of_ne_zero hz₀ (c - 2)
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one (a + 1) c hz₀
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one a c z
  rw [add_sub_cancel_right] at h₁
  refine h.congr_deriv ?_
  simp only [id]
  linear_combination (norm := ring_nf) -(a * kummerU (a + 1) (c + 1) z) * hp +
    a * z ^ (c - 2) * h₁ + (c - a - 1) * z ^ (c - 2) * h₂

/-- **DLMF 13.3.25**:
`(d/dz)ⁿ (z^{b − 1} U(a, b, z)) = (−1)ⁿ (a − b + 1)ₙ z^{b − n − 1} U(a, b − n, z)` on the slit
plane, for all complex `a`, `b` and `n : ℕ`. -/
theorem iteratedDeriv_cpow_mul_kummerU (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n fun t => t ^ (b - 1) * kummerU a b t)
      (fun z => (-1) ^ n * (ascPochhammer ℂ n).eval (a - b + 1) * z ^ (b - n - 1) *
        kummerU a (b - n) z) slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => (-1) ^ k * (ascPochhammer ℂ k).eval (a - b + 1) * (t ^ (b - k - 1) *
      kummerU a (b - k) t)) isOpen_slitPlane
    fun k _ x hx => ((hasDerivAt_cpow_mul_kummerU a (b - k) hx).const_mul _).congr_deriv (by
      rw [ascPochhammer_succ_eval, pow_succ]
      push_cast
      ring_nf)
  simpa only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul, Nat.cast_zero,
    sub_zero, mul_assoc] using h

/-- The first step of DLMF 13.3.26:
`(d/dz)(z · z^{b − c − 1} e^{−z} U(c, b, z)) = −z^{b − c − 1} e^{−z} U(c − 1, b, z)` on the slit
plane. -/
theorem hasDerivAt_mul_cpow_mul_exp_neg_mul_kummerU (b c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t * (t ^ (b - c - 1) * exp (-t) * kummerU c b t))
      (-(z ^ (b - c - 1) * exp (-z) * kummerU (c - 1) b z)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have h := (hasDerivAt_id z).mul ((((hasDerivAt_id z).cpow_const (c := b - c - 1) hz).mul
    (hasDerivAt_neg z).cexp).mul (hasDerivAt_kummerU c b hz))
  have hp := mul_cpow_sub_one hz₀ (b - c - 1)
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one c b hz₀
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one c (b + 1) z
  rw [add_sub_cancel_right] at h₂
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination (b - c - 1) * exp (-z) * kummerU c b z * hp +
    z ^ (b - c - 1) * exp (-z) * h₁ + z * z ^ (b - c - 1) * exp (-z) * h₂

/-- **DLMF 13.3.26**: `(z d/dz z)ⁿ (z^{b − a − 1} e^{−z} U(a, b, z))
= (−1)ⁿ z^{b − a + n − 1} e^{−z} U(a − n, b, z)` on the slit plane, for all complex `a`, `b` and
`n : ℕ`; here `(z d/dz z)` is the operator `g ↦ (z ↦ z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_cpow_mul_exp_neg_mul_kummerU (n : ℕ) (a b : ℂ) :
    EqOn ((fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        fun z => z ^ (b - a - 1) * exp (-z) * kummerU a b z)
      (fun z => (-1) ^ n * z ^ (b - a + n - 1) * exp (-z) * kummerU (a - n) b z) slitPlane := by
  have h := TauCeti.iterate_weight_smul_deriv_smul_eqOn_of_tower (n := n) (fun t => t)
    (F := fun k z => (-1) ^ k * z ^ (b - a + k - 1) * exp (-z) * kummerU (a - k) b z)
    isOpen_slitPlane fun k _ x hx => by
    have hk := ((hasDerivAt_mul_cpow_mul_exp_neg_mul_kummerU b (a - k) hx).const_mul
      ((-1 : ℂ) ^ k)).deriv
    simp only [smul_eq_mul]
    have hfun : (fun t => t * ((-1) ^ k * t ^ (b - a + k - 1) * exp (-t) * kummerU (a - k) b t)) =
        fun t => (-1) ^ k * (t * (t ^ (b - (a - k) - 1) * exp (-t) * kummerU (a - k) b t)) := by
      funext t
      rw [show b - a + k - 1 = b - (a - k) - 1 by ring]
      ring
    rw [hfun, hk, pow_succ, show b - a + (k + 1 : ℕ) - 1 = b - (a - k) - 1 + 1 by push_cast; ring,
      TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hx), Nat.cast_succ, ← sub_sub]
    ring
  simpa only [smul_eq_mul, pow_zero, one_mul, Nat.cast_zero, sub_zero, add_zero] using h

/-- The first step of DLMF 13.3.27: `(d/dz)(e^{−z} U(a, b, z)) = −e^{−z} U(a, b + 1, z)` on the
slit plane. -/
theorem hasDerivAt_exp_neg_mul_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => exp (-t) * kummerU a b t) (-(exp (-z) * kummerU a (b + 1) z)) z := by
  have h := kummerU_contiguous_upper_add_one_lower_sub_one a (b + 1) z
  rw [add_sub_cancel_right] at h
  refine ((hasDerivAt_neg z).cexp.mul (hasDerivAt_kummerU a b hz)).congr_deriv ?_
  linear_combination exp (-z) * h

/-- **DLMF 13.3.27**: `(d/dz)ⁿ (e^{−z} U(a, b, z)) = (−1)ⁿ e^{−z} U(a, b + n, z)` on the slit plane,
for all complex `a`, `b` and `n : ℕ`. -/
theorem iteratedDeriv_exp_neg_mul_kummerU (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n fun t => exp (-t) * kummerU a b t)
      (fun z => (-1) ^ n * (exp (-z) * kummerU a (b + n) z)) slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k z => (-1) ^ k * (exp (-z) * kummerU a (b + k) z)) isOpen_slitPlane
    fun k _ x hx => ((hasDerivAt_exp_neg_mul_kummerU a (b + k) hx).const_mul _).congr_deriv (by
      rw [pow_succ, Nat.cast_succ, ← add_assoc]
      ring)
  simpa only [pow_zero, one_mul, Nat.cast_zero, add_zero] using h

/-- The first step of DLMF 13.3.28:
`(d/dz)(z^{c − 1} e^{−z} U(a, c, z)) = −z^{c − 2} e^{−z} U(a − 1, c − 1, z)` on the slit plane. -/
theorem hasDerivAt_cpow_mul_exp_neg_mul_kummerU (a c : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => t ^ (c - 1) * exp (-t) * kummerU a c t)
      (-(z ^ (c - 2) * exp (-z) * kummerU (a - 1) (c - 1) z)) z := by
  have hz₀ := slitPlane_ne_zero hz
  have h := (((hasDerivAt_id z).cpow_const (c := c - 1) hz).mul (hasDerivAt_neg z).cexp).mul
    (hasDerivAt_kummerU a c hz)
  have hp := TauCeti.cpow_add_one_of_ne_zero hz₀ (c - 2)
  have hD := kummerU_contiguous_diagonal (a - 1) (c - 1) hz₀
  -- Align the shifted parameters of the diagonal relation with those of the derivative;
  -- linear_combination treats the values of `U` as atoms.
  rw [show a - 1 + 2 = a + 1 by ring, show c - 1 + 2 = c + 1 by ring, sub_add_cancel,
    sub_add_cancel] at hD
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  linear_combination (norm := ring_nf) -z ^ (c - 2) * exp (-z) * hD -
    exp (-z) * (kummerU a c z + a * kummerU (a + 1) (c + 1) z) * hp

/-- **DLMF 13.3.28**: `(d/dz)ⁿ (z^{b − 1} e^{−z} U(a, b, z))
= (−1)ⁿ z^{b − n − 1} e^{−z} U(a − n, b − n, z)` on the slit plane, for all complex `a`, `b` and
`n : ℕ`. -/
theorem iteratedDeriv_cpow_mul_exp_neg_mul_kummerU (n : ℕ) (a b : ℂ) :
    EqOn (iteratedDeriv n fun t => t ^ (b - 1) * exp (-t) * kummerU a b t)
      (fun z => (-1) ^ n * (z ^ (b - n - 1) * exp (-z) * kummerU (a - n) (b - n) z))
      slitPlane := by
  have h := TauCeti.iteratedDeriv_eqOn_of_derivative_tower (n := n)
    (F := fun k t => (-1) ^ k * (t ^ (b - k - 1) * exp (-t) * kummerU (a - k) (b - k) t))
    isOpen_slitPlane fun k _ x hx =>
      ((hasDerivAt_cpow_mul_exp_neg_mul_kummerU (a - k) (b - k) hx).const_mul _).congr_deriv (by
        rw [pow_succ]
        push_cast
        ring_nf)
  simpa only [pow_zero, one_mul, Nat.cast_zero, sub_zero] using h

end Complex
