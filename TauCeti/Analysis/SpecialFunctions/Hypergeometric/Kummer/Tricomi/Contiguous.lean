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
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Derivative and contiguous relations of Tricomi's function

The derivative `U'(a, b, z) = -a U(a + 1, b + 1, z)` of Tricomi's function (DLMF 13.3.22), its
iterated form (DLMF 13.3.23), and the contiguous relations DLMF 13.3.8–13.3.12 and 13.3.14.

Write `L(a, b, w) = Complex.kummerULog a b w` for the entire logarithmic lift, so that the
principal branch is `U(a, b, z) = L(a, b, log z)`. The derivative and two basic contiguous
relations are first proved for `L`, then read on the principal branch. For `b ∉ ℤ` the function
`Complex.kummerULog a b` is `π / sin πb` times Tricomi's bracket `Complex.kummerUBracket a b`, a
combination of two regularized Kummer functions, and the statements for the bracket follow from
the derivative and the contiguous relations of the regularized Kummer function with
`(Γ s)⁻¹ = s (Γ (s + 1))⁻¹`. As both sides are continuous in `b` and the complement of the integers
is dense, they extend to integer `b`. Two relations, DLMF 13.3.9 and 13.3.10, are proved in this
way; the other four are linear combinations of these at shifted parameters.

The contiguous relations for the principal branch need `z ≠ 0`, except for DLMF 13.3.9, which
holds for all `z`; the derivative formulas need `z` in the slit plane, where `U(a, b, ·)` is
holomorphic.

## Main results

* `Complex.hasDerivAt_kummerULog`: `∂_w L(a, b, w) = -a e^w L(a + 1, b + 1, w)`.
* `Complex.hasDerivAt_kummerU`, `Complex.deriv_kummerU`: DLMF 13.3.22.
* `Complex.iteratedDeriv_kummerU`: DLMF 13.3.23.
* `Complex.kummerULog_contiguous_upper_add_one_lower_sub_one`,
  `Complex.kummerULog_contiguous_upper_sub_one_lower_add_one`: DLMF 13.3.9 and 13.3.10 on the
  logarithmic plane.
* `Complex.kummerU_contiguous_lower` (13.3.8),
  `Complex.kummerU_contiguous_upper_add_one_lower_sub_one` (13.3.9),
  `Complex.kummerU_contiguous_upper_sub_one_lower_add_one` (13.3.10),
  `Complex.kummerU_contiguous_upper_add_one_lower_add_one` (13.3.11),
  `Complex.kummerU_contiguous_upper_sub_one_lower_sub_one` (13.3.12),
  `Complex.kummerU_contiguous_diagonal` (13.3.14).

## References

* NIST Digital Library of Mathematical Functions, 13.3.8–13.3.12, 13.3.14, 13.3.22 and 13.3.23,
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

/-- The contiguous relation DLMF 13.3.14, Kummer's equation for `U` in contiguous form:
`(a + 1) z U(a + 2, b + 2, z) + (z - b) U(a + 1, b + 1, z) - U(a, b, z) = 0` for `z ≠ 0`. -/
theorem kummerU_contiguous_diagonal (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (a + 1) * z * kummerU (a + 2) (b + 2) z + (z - b) * kummerU (a + 1) (b + 1) z -
      kummerU a b z = 0 := by
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one (a + 1) (b + 1) hz
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one (a + 1) (b + 2) z
  have h₃ := kummerU_contiguous_upper_add_one_lower_sub_one a (b + 1) z
  rw [add_sub_cancel_right] at h₁ h₃
  -- Put all shifted U arguments in the target's form before combining h₁–h₃;
  -- linear_combination normalizes coefficients, but cannot rewrite inside U arguments.
  rw [show a + 1 + 1 = a + 2 by ring, show b + 2 - 1 = b + 1 by ring,
    show b + 1 + 1 = b + 2 by ring] at *
  linear_combination -h₁ - z * h₂ + h₃

end Complex
