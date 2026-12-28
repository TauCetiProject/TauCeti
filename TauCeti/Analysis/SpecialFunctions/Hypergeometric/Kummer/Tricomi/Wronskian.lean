/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Equation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Wronskians of Tricomi's function and the basis `𝐌`, `U`

With Olver's regularized Kummer function `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` and
Tricomi's function `U(a, b, z) = Complex.kummerU a b z`, this file computes, on the slit plane and
for all complex `a` and `b`, the integers included,

* the Wronskian (DLMF 13.2.34) `𝒲{𝐌(a, b, z), U(a, b, z)} = -z^{-b} e^z / Γ(a)`;
* the Wronskian (DLMF 13.2.36)
  `𝒲{z^{1-b} 𝐌(a - b + 1, 2 - b, z), U(a, b, z)} = -z^{-b} e^z / Γ(a - b + 1)`;

and, for both signs, with the solution `V(z) = e^z U(b - a, b, e^{±πi} z)`, which is recessive as
`z → ∞` in the quadrant `Re z < 0`, `±Im z < 0` of the left half-plane,

* the Wronskian (DLMF 13.2.35) `𝒲{𝐌(a, b, z), V(z)} = e^{∓bπi} z^{-b} e^z / Γ(b - a)`;
* the Wronskian (DLMF 13.2.37)
  `𝒲{z^{1-b} 𝐌(a - b + 1, 2 - b, z), V(z)} = -z^{-b} e^z / Γ(1 - a)`;
* the Wronskian (DLMF 13.2.38) `𝒲{U(a, b, z), V(z)} = e^{±(a-b)πi} z^{-b} e^z`;

with `𝒲{f, g} = f g' - f' g` and Mathlib's convention `1 / Γ(-n) = 0`. Here
`U(b - a, b, e^{±πi} z)` is Tricomi's function on the logarithmic plane at `log z ± πi`
(`Complex.kummerULog (b - a) b (log z ± πi)`), so `V` is holomorphic on the whole slit plane.

The Wronskian 13.2.34 vanishes exactly when `a ∈ {0, -1, -2, …}`. For every other `a` the pair
`𝐌(a, b, ·)`, `U(a, b, ·)` is a basis of the solutions of Kummer's equation
`z w'' + (b - z) w' - a w = 0` (DLMF 13.2.1): on a preconnected open subset of the slit plane every
holomorphic solution is `c₁ 𝐌(a, b, z) + c₂ U(a, b, z)`, for every `b`. At `a = 0` it is not,
since `𝐌(0, b, z) = 1 / Γ(b)` and `U(0, b, z) = 1` are both constant. By 13.2.38 the pair
`U(a, b, ·)`, `V` has nonvanishing Wronskian for all `a` and `b`, so it spans the solutions for all
parameters.

## Main results

* `Complex.wronskian_regularizedHGFun_singleton_kummerU`: DLMF 13.2.34;
* `Complex.wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff`: it is nonzero exactly
  when `a` is not a nonpositive integer;
* `Complex.wronskian_cpow_mul_regularizedHGFun_singleton_kummerU`: DLMF 13.2.36;
* `IsOpen.exists_eq_mul_add_mul_kummerU_of_kummerEquation`: the pair `𝐌`, `U` spans the
  solutions for `a ∉ {0, -1, -2, …}`;
* `Complex.wronskian_kummerU_exp_mul_kummerULog`: DLMF 13.2.38, both signs;
* `Complex.exp_mul_kummerULog_log_add_kummer_equation`: `V` solves Kummer's equation;
* `IsOpen.exists_eq_mul_kummerU_add_mul_of_kummerEquation`: the pair `U(a, b, ·)`, `V` spans the
  solutions for all `a` and `b`;
* `Complex.wronskian_regularizedHGFun_singleton_exp_mul_kummerULog`: DLMF 13.2.35, both signs;
* `Complex.wronskian_cpow_mul_regularizedHGFun_singleton_exp_mul_kummerULog`: DLMF 13.2.37, both
  signs.

## Implementation notes

For `b ∉ ℤ`, `U` is the combination `(π / sin πb) (𝐌(a, b, z) / Γ(a - b + 1) -
z^{1-b} 𝐌(a - b + 1, 2 - b, z) / Γ(a))` of the regularized pair (DLMF 13.2.42), so 13.2.34 is a
multiple of the Wronskian 13.2.33 of the pair
(`Complex.wronskian_regularizedHGFun_singleton_cpow_mul`). Rewriting the derivatives by DLMF
13.3.15 and 13.3.22, both sides are continuous in `b`, which gives the integers. DLMF 13.2.36
then follows from 13.2.34 at `(a - b + 1, 2 - b)` by Kummer's second transformation
`U(a, b, z) = z^{1-b} U(a - b + 1, 2 - b, z)` (DLMF 13.2.40), since
`𝒲{p f, p g} = p² 𝒲{f, g}`. No integral representation is used.

The Wronskians with `V` come from the connection formula DLMF 13.2.41,
`𝐌 = e^{∓aπi} U / Γ(b - a) + e^{±(b-a)πi} V / Γ(a)`, which holds for all `a`, `b` and so may be
differentiated. Inserted into 13.2.34 it gives `e^{±(b-a)πi} 𝒲{U, V} / Γ(a) = z^{-b} e^z / Γ(a)`,
which is 13.2.38 for `a ∉ ℤ`. Written with `U' = -a U(a + 1, b + 1, ·)` and
`V' = V + (b - a) e^z U(b - a + 1, b + 1, e^{±πi} z)` (DLMF 13.3.22), both sides of 13.2.38 are
continuous in `a`, which gives every `a`. Then 13.2.35 is `𝒲{𝐌, V} = e^{∓aπi} 𝒲{U, V} / Γ(b - a)`,
and 13.2.37 is 13.2.35 at `(a - b + 1, 2 - b)` by Kummer's second transformation at
`e^{±πi} z`, `V(z) = e^{±(1-b)πi} z^{1-b} e^z U(1 - a, 2 - b, e^{±πi} z)`.

The statements are adapted from `wronskian_regularizedHGFun_kummerU` and
`wronskian_shifted_regularized_kummerU` in `DLMF/Confluent/BasicProperties/Wronskians.lean` of
B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>; there both Wronskians are
computed off the integers from the unregularized `M` and extended by locally uniform limits of
the derivatives, while here 13.2.34 is derived from 13.2.33 and 13.2.36 from 13.2.34.

## References

* NIST *Digital Library of Mathematical Functions*, 13.2.33–13.2.38,
  <https://dlmf.nist.gov/13.2>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, §10.5, p. 259.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (9.10.11), p. 265.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- **The Wronskian of `𝐌` and `U`** (DLMF 13.2.34): on the slit plane, for all `a` and `b`,
`𝐌(a, b, z) U'(a, b, z) - 𝐌'(a, b, z) U(a, b, z) = -z^{-b} e^z / Γ(a)`. At
`a ∈ {0, -1, -2, …}` both sides vanish. -/
theorem wronskian_regularizedHGFun_singleton_kummerU (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z * deriv (kummerU a b) z -
        deriv (regularizedHGFun {a} {b}) z * kummerU a b z =
      -(z ^ (-b) * exp z) / Gamma a := by
  have hz0 := slitPlane_ne_zero hz
  rw [deriv_kummerU a b hz, deriv_regularizedHGFun_singleton]
  -- both sides are continuous in `b`; it suffices to prove the identity off the integers
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun c => regularizedHGFun {a} {c} z * (-a * kummerU (a + 1) (c + 1) z) -
      a * regularizedHGFun {a + 1} {c + 1} z * kummerU a c z)
    (g := fun c => -(z ^ (-c) * exp z) / Gamma a) ?_ ?_ fun c hc => ?_) b
  · simp only [kummerU_def]
    fun_prop
  · fun_prop (disch := exact Or.inl hz0)
  -- off the integers, `U` is a combination of the regularized pair (DLMF 13.2.42)
  set u := regularizedHGFun {a} {c}
  set v := fun t : ℂ => t ^ (1 - c) * regularizedHGFun {a - c + 1} {2 - c} t
  set K := π / sin (π * c)
  have hu : HasDerivAt u (a * regularizedHGFun {a + 1} {c + 1} z) z :=
    hasDerivAt_regularizedHGFun_singleton a c z
  have hv : HasDerivAt v (deriv v z) z :=
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton a c).differentiableAt
      (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have hU : HasDerivAt (kummerU a c)
      (K * (a * regularizedHGFun {a + 1} {c + 1} z / Gamma (a - c + 1) - deriv v z / Gamma a))
      z := by
    refine (((hu.div_const _).sub (hv.div_const _)).const_mul K).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz0] with t ht
    exact kummerU_eq_div_sin a hc ht
  have : sin (π * c) ≠ 0 :=
    sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hc n hn.symm)
  have hK : K * (sin (π * c) * z ^ (-c) * exp z / π) = z ^ (-c) * exp z := by
    simp only [K]
    field_simp
  have hW := wronskian_regularizedHGFun_singleton_cpow_mul a c hz
  rw [hu.deriv] at hW
  rw [← deriv_kummerU a c hz, hU.deriv, kummerU_eq_div_sin a hc hz0]
  linear_combination (-K / Gamma a) * hW - hK / Gamma a

/-- The Wronskian of `𝐌` and `U` does not vanish at a point of the slit plane exactly when `a` is
not a nonpositive integer. -/
theorem wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff {a : ℂ} (b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z * deriv (kummerU a b) z -
        deriv (regularizedHGFun {a} {b}) z * kummerU a b z ≠ 0 ↔ ∀ n : ℕ, a ≠ -n := by
  rw [wronskian_regularizedHGFun_singleton_kummerU a b hz, Ne, div_eq_zero_iff, neg_eq_zero,
    mul_eq_zero]
  simp only [cpow_eq_zero_iff, slitPlane_ne_zero hz, false_and, exp_ne_zero, false_or]
  constructor
  · exact fun h n hn => h (hn ▸ Gamma_neg_nat_eq_zero n)
  · exact fun h => Gamma_ne_zero h

/-- **The Wronskian of the shifted solution and `U`** (DLMF 13.2.36): on the slit plane, for all
`a` and `b`, with `v(z) = z^{1-b} 𝐌(a - b + 1, 2 - b, z)`,
`v(z) U'(a, b, z) - v'(z) U(a, b, z) = -z^{-b} e^z / Γ(a - b + 1)`. -/
theorem wronskian_cpow_mul_regularizedHGFun_singleton_kummerU (a b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z * deriv (kummerU a b) z -
        deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z *
          kummerU a b z =
      -(z ^ (-b) * exp z) / Gamma (a - b + 1) := by
  have hz0 := slitPlane_ne_zero hz
  set f := regularizedHGFun {a - b + 1} {2 - b}
  set g := kummerU (a - b + 1) (2 - b)
  set p' := deriv (fun w : ℂ => w ^ (1 - b)) z
  have hp : HasDerivAt (fun w : ℂ => w ^ (1 - b)) p' z :=
    ((hasDerivAt_id z).cpow_const (c := 1 - b) hz).differentiableAt.hasDerivAt
  have hf : HasDerivAt f (deriv f z) z :=
    (differentiable_regularizedHGFun_of_card_le (by simp) z).hasDerivAt
  have hg : HasDerivAt g (deriv g z) z := (hasDerivAt_kummerU _ _ hz).differentiableAt.hasDerivAt
  -- Kummer's second transformation `U(a, b, ·) = p · g` near `z`
  have hU : HasDerivAt (kummerU a b) (p' * g z + z ^ (1 - b) * deriv g z) z :=
    (hp.fun_mul hg).congr_of_eventuallyEq <| by
      filter_upwards [eventually_ne_nhds hz0] with t ht
      exact kummerU_eq_cpow_mul_kummerU a b ht
  -- 13.2.34 at `(a - b + 1, 2 - b)`
  have hW := wronskian_regularizedHGFun_singleton_kummerU (a - b + 1) (2 - b) hz
  have hpow : z ^ (1 - b) * z ^ (1 - b) * z ^ (-(2 - b)) = z ^ (-b) := by
    rw [← cpow_add _ _ hz0, ← cpow_add _ _ hz0]
    ring_nf
  rw [hU.deriv, (hp.fun_mul hf).deriv, kummerU_eq_cpow_mul_kummerU a b hz0]
  linear_combination z ^ (1 - b) * z ^ (1 - b) * hW - exp z / Gamma (a - b + 1) * hpow

/-- **`𝐌` and `U` span the solutions of Kummer's equation** for `a ∉ {0, -1, -2, …}` and every
`b`: on a preconnected open subset `U` of the slit plane, every holomorphic solution of
`z w'' + (b - z) w' - a w = 0` is `c₁ 𝐌(a, b, z) + c₂ U(a, b, z)` with constants `c₁`, `c₂`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_kummerU_of_kummerEquation {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) {b : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z = c₁ * regularizedHGFun {a} {b} z + c₂ * kummerU a b z := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  exact hU.exists_eq_mul_add_mul_of_kummerEquation_of_wronskian_ne_zero hUc
    (differentiable_regularizedHGFun_of_card_le (by simp)).differentiableOn
    ((analyticOnNhd_kummerU a b).differentiableOn.mono hUs) hw
    (fun z _ => regularizedHGFun_singleton_ode a b z)
    (fun z hz => kummerU_kummer_equation a b (hUs hz)) hwe hz₀
    ((wronskian_regularizedHGFun_singleton_kummerU_ne_zero_iff b (hUs hz₀)).2 ha)

/-! ### The second solution `e^z U(b - a, b, e^{±πi} z)` -/

/-- For `e^c = -1`, the derivative of `z ↦ U(a, b, e^c z)`. -/
private theorem hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (a b : ℂ) {c : ℂ}
    (hc : exp c = -1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => kummerULog a b (log t + c))
      (a * kummerULog (a + 1) (b + 1) (log z + c)) z :=
  (hasDerivAt_kummerULog_log_add a b c hz).congr_deriv (by rw [hc]; ring)

/-- **The second solution of Kummer's equation at infinity** (DLMF 13.2.24 for `c = -πi` and
13.2.25 for `c = πi`): for every `c` with `e^c = -1`, the function `V(z) = e^z U(b - a, b, e^c z)`
solves `z V'' + (b - z) V' - a V = 0` on the slit plane. Here `U(b - a, b, e^c z)` is Tricomi's
function on the logarithmic plane at `log z + c`. -/
theorem exp_mul_kummerULog_log_add_kummer_equation (a b : ℂ) {c : ℂ} (hc : exp c = -1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z * deriv^[2] (fun t => exp t * kummerULog (b - a) b (log t + c)) z +
        (b - z) * deriv (fun t => exp t * kummerULog (b - a) b (log t + c)) z -
      a * (exp z * kummerULog (b - a) b (log z + c)) = 0 := by
  have hD {t : ℂ} (ht : t ∈ slitPlane) := (hasDerivAt_exp t).fun_mul
    (hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (b - a) b hc ht)
  have hD₂ := (hD hz).fun_add ((hasDerivAt_exp z).fun_mul
    ((hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (b - a + 1) (b + 1) hc hz).const_mul (b - a)))
  have hev : deriv (fun t => exp t * kummerULog (b - a) b (log t + c)) =ᶠ[𝓝 z] fun t =>
      exp t * kummerULog (b - a) b (log t + c) +
        exp t * ((b - a) * kummerULog (b - a + 1) (b + 1) (log t + c)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
    exact (hD ht).deriv
  have hw : exp (log z + c) = -z := by
    rw [exp_add, exp_log (slitPlane_ne_zero hz), hc, mul_neg_one]
  -- three contiguous relations express `U(b - a, b)` through `U(b - a + 1, b + 1)` and
  -- `U(b - a + 2, b + 2)`
  have h₁ := kummerULog_contiguous_upper_sub_one_lower_add_one (b - a + 1) (b + 1) (log z + c)
  have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one (b - a + 1) (b + 1 + 1) (log z + c)
  have h₃ := kummerULog_contiguous_upper_add_one_lower_sub_one (b - a) (b + 1) (log z + c)
  rw [hw, add_sub_cancel_right] at h₁
  rw [add_sub_cancel_right] at h₂ h₃
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, hev.eq_of_nhds, hD₂.deriv]
  linear_combination exp z * (b - a) * (h₁ - z * h₂ - h₃)

/-- The derivative of the solution `z ↦ e^z U(b - a, b, e^{±πi} z)` of Kummer's equation. -/
private theorem hasDerivAt_exp_mul_kummerULog_log_add (a b : ℂ) (s : ℤˣ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I))
      (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I) +
        exp z * ((b - a) * kummerULog (b - a + 1) (b + 1) (log z + (s : ℂ) * π * I))) z :=
  (hasDerivAt_exp z).mul (hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (b - a) b
    (exp_units_mul_pi_mul_I s) hz)

/-- DLMF 13.2.41 on the principal branch with the sign `s = ±1`. -/
private theorem regularizedHGFun_eq_kummerU_add_units (a b : ℂ) {z : ℂ} (hz : z ≠ 0) (s : ℤˣ) :
    regularizedHGFun {a} {b} z =
      exp (-((s : ℂ) * a * π * I)) * (Gamma (b - a))⁻¹ * kummerU a b z +
        exp ((s : ℂ) * (b - a) * π * I) * (Gamma a)⁻¹ *
          (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [(regularizedHGFun_eq_kummerU_add a b hz).1]
    push_cast
    ring_nf
  · rw [(regularizedHGFun_eq_kummerU_add a b hz).2]
    push_cast
    ring_nf

/-- The derivative of the connection formula DLMF 13.2.41 with the sign `s = ±1`. -/
private theorem deriv_regularizedHGFun_eq_kummerU_add_units (a b : ℂ) (s : ℤˣ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    a * regularizedHGFun {a + 1} {b + 1} z =
      exp (-((s : ℂ) * a * π * I)) * (Gamma (b - a))⁻¹ * (-a * kummerU (a + 1) (b + 1) z) +
        exp ((s : ℂ) * (b - a) * π * I) * (Gamma a)⁻¹ *
          (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I) +
            exp z * ((b - a) * kummerULog (b - a + 1) (b + 1) (log z + (s : ℂ) * π * I))) := by
  refine (hasDerivAt_regularizedHGFun_singleton a b z).unique ?_
  refine (((hasDerivAt_kummerU a b hz).const_mul _).add
    ((hasDerivAt_exp_mul_kummerULog_log_add a b s hz).const_mul _)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
  exact regularizedHGFun_eq_kummerU_add_units a b (slitPlane_ne_zero ht) s

/-- DLMF 13.2.38 with the sign `s = ±1`. -/
private theorem wronskian_kummerU_exp_mul_kummerULog_units (a b : ℂ) (s : ℤˣ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    kummerU a b z * deriv (fun t => exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I)) z -
        deriv (kummerU a b) z * (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I)) =
      exp ((s : ℂ) * (a - b) * π * I) * z ^ (-b) * exp z := by
  have hz₀ := slitPlane_ne_zero hz
  set w := log z + (s : ℂ) * π * I
  rw [(hasDerivAt_exp_mul_kummerULog_log_add a b s hz).deriv, deriv_kummerU a b hz]
  -- both sides are continuous in `a`; it suffices to prove the identity off the integers
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun c => kummerU c b z * (exp z * kummerULog (b - c) b w +
        exp z * ((b - c) * kummerULog (b - c + 1) (b + 1) w)) -
      -c * kummerU (c + 1) (b + 1) z * (exp z * kummerULog (b - c) b w))
    (g := fun c => exp ((s : ℂ) * (c - b) * π * I) * z ^ (-b) * exp z) ?_ ?_ fun c hc => ?_) a
  · simp only [kummerU_def]
    fun_prop
  · fun_prop
  -- off the integers `1 / Γ(c) ≠ 0`, and 13.2.34 is `1 / Γ(c)` times the claim
  have hΓ : (Gamma c)⁻¹ ≠ 0 :=
    inv_ne_zero (Gamma_ne_zero fun m hm => hc (-m) (by push_cast; exact hm))
  have hW := wronskian_regularizedHGFun_singleton_kummerU c b hz
  rw [deriv_kummerU c b hz, (hasDerivAt_regularizedHGFun_singleton c b z).deriv,
    deriv_regularizedHGFun_eq_kummerU_add_units c b s hz,
    regularizedHGFun_eq_kummerU_add_units c b hz₀ s] at hW
  have he : exp ((s : ℂ) * (b - c) * π * I) * exp ((s : ℂ) * (c - b) * π * I) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  refine mul_left_cancel₀ (mul_ne_zero (exp_ne_zero ((s : ℂ) * (b - c) * π * I)) hΓ) ?_
  linear_combination -hW - (Gamma c)⁻¹ * z ^ (-b) * exp z * he

/-- **The Wronskian of `U` and the second solution at infinity** (DLMF 13.2.38): on the slit plane,
for all complex `a` and `b` and both signs, with `V(z) = e^z U(b - a, b, e^{±πi} z)`,
`U(a, b, z) V'(z) - U'(a, b, z) V(z) = e^{±(a-b)πi} z^{-b} e^z`. Here `U(b - a, b, e^{±πi} z)` is
Tricomi's function on the logarithmic plane at `log z ± πi`. The Wronskian vanishes nowhere, for
all `a` and `b`. -/
theorem wronskian_kummerU_exp_mul_kummerULog (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kummerU a b z * deriv (fun t => exp t * kummerULog (b - a) b (log t + π * I)) z -
        deriv (kummerU a b) z * (exp z * kummerULog (b - a) b (log z + π * I)) =
      exp ((a - b) * π * I) * z ^ (-b) * exp z ∧
    kummerU a b z * deriv (fun t => exp t * kummerULog (b - a) b (log t - π * I)) z -
        deriv (kummerU a b) z * (exp z * kummerULog (b - a) b (log z - π * I)) =
      exp (-((a - b) * π * I)) * z ^ (-b) * exp z := by
  constructor
  · simpa only [Units.val_one, Int.cast_one, one_mul] using
      wronskian_kummerU_exp_mul_kummerULog_units a b 1 hz
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
      neg_neg, ← sub_eq_add_neg] using wronskian_kummerU_exp_mul_kummerULog_units a b (-1) hz

/-- For the sign `s = ±1`, the pair `U(a, b, z)`, `e^z U(b - a, b, e^{sπi} z)` spans the solutions
of Kummer's equation. -/
private theorem exists_eq_mul_kummerU_add_mul_units {a b : ℂ} (s : ℤˣ) {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z =
      c₁ * kummerU a b z + c₂ * (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I)) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  have hz₀' := hUs hz₀
  exact hU.exists_eq_mul_add_mul_of_kummerEquation_of_wronskian_ne_zero hUc
    ((analyticOnNhd_kummerU a b).differentiableOn.mono hUs)
    (fun z hz => (hasDerivAt_exp_mul_kummerULog_log_add a b s
      (hUs hz)).differentiableAt.differentiableWithinAt) hw
    (fun z hz => kummerU_kummer_equation a b (hUs hz))
    (fun z hz =>
      exp_mul_kummerULog_log_add_kummer_equation a b (exp_units_mul_pi_mul_I s) (hUs hz)) hwe hz₀
    (by
      rw [wronskian_kummerU_exp_mul_kummerULog_units a b s hz₀']
      exact mul_ne_zero (mul_ne_zero (exp_ne_zero _)
        (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz₀')))) (exp_ne_zero _))

/-- **The pair `U(a, b, z)`, `e^z U(b - a, b, e^{±πi} z)` spans the solutions of Kummer's
equation** (DLMF 13.2.24 and 13.2.25), for all complex `a` and `b` and both signs: on a
preconnected open subset `U` of the slit plane, every holomorphic solution of
`z w'' + (b - z) w' - a w = 0` is `c₁ U(a, b, z) + c₂ e^z U(b - a, b, e^{±πi} z)` with constants
`c₁`, `c₂`. Here `U(b - a, b, e^{±πi} z)` is Tricomi's function on the logarithmic plane at
`log z ± πi`. -/
theorem _root_.IsOpen.exists_eq_mul_kummerU_add_mul_of_kummerEquation {a b : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    (∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z =
      c₁ * kummerU a b z + c₂ * (exp z * kummerULog (b - a) b (log z + π * I))) ∧
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z =
      c₁ * kummerU a b z + c₂ * (exp z * kummerULog (b - a) b (log z - π * I)) := by
  constructor
  · simpa only [Units.val_one, Int.cast_one, one_mul] using
      exists_eq_mul_kummerU_add_mul_units 1 hU hUc hUs hw hwe
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
      ← sub_eq_add_neg] using exists_eq_mul_kummerU_add_mul_units (-1) hU hUc hUs hw hwe

/-- DLMF 13.2.35 with the sign `s = ±1`. -/
private theorem wronskian_regularizedHGFun_singleton_exp_mul_kummerULog_units (a b : ℂ) (s : ℤˣ)
    {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z *
        deriv (fun t => exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I)) z -
        deriv (regularizedHGFun {a} {b}) z *
          (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I)) =
      exp (-((s : ℂ) * b * π * I)) * z ^ (-b) * exp z / Gamma (b - a) := by
  have hW := wronskian_kummerU_exp_mul_kummerULog_units a b s hz
  rw [(hasDerivAt_exp_mul_kummerULog_log_add a b s hz).deriv, deriv_kummerU a b hz] at hW
  rw [(hasDerivAt_exp_mul_kummerULog_log_add a b s hz).deriv,
    (hasDerivAt_regularizedHGFun_singleton a b z).deriv,
    deriv_regularizedHGFun_eq_kummerU_add_units a b s hz,
    regularizedHGFun_eq_kummerU_add_units a b (slitPlane_ne_zero hz) s]
  have he : exp (-((s : ℂ) * a * π * I)) * exp ((s : ℂ) * (a - b) * π * I) =
      exp (-((s : ℂ) * b * π * I)) := by
    rw [← exp_add]
    congr 1
    ring
  linear_combination exp (-((s : ℂ) * a * π * I)) * (Gamma (b - a))⁻¹ * hW +
    (Gamma (b - a))⁻¹ * z ^ (-b) * exp z * he

/-- **The Wronskian of `𝐌` and the second solution at infinity** (DLMF 13.2.35): on the slit plane,
for all complex `a` and `b` and both signs, with `V(z) = e^z U(b - a, b, e^{±πi} z)`,
`𝐌(a, b, z) V'(z) - 𝐌'(a, b, z) V(z) = e^{∓bπi} z^{-b} e^z / Γ(b - a)`. Here
`U(b - a, b, e^{±πi} z)` is Tricomi's function on the logarithmic plane at `log z ± πi`. -/
theorem wronskian_regularizedHGFun_singleton_exp_mul_kummerULog (a b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z *
          deriv (fun t => exp t * kummerULog (b - a) b (log t + π * I)) z -
        deriv (regularizedHGFun {a} {b}) z * (exp z * kummerULog (b - a) b (log z + π * I)) =
      exp (-(b * π * I)) * z ^ (-b) * exp z / Gamma (b - a) ∧
    regularizedHGFun {a} {b} z *
          deriv (fun t => exp t * kummerULog (b - a) b (log t - π * I)) z -
        deriv (regularizedHGFun {a} {b}) z * (exp z * kummerULog (b - a) b (log z - π * I)) =
      exp (b * π * I) * z ^ (-b) * exp z / Gamma (b - a) := by
  constructor
  · simpa only [Units.val_one, Int.cast_one, one_mul] using
      wronskian_regularizedHGFun_singleton_exp_mul_kummerULog_units a b 1 hz
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
      neg_neg, ← sub_eq_add_neg] using
      wronskian_regularizedHGFun_singleton_exp_mul_kummerULog_units a b (-1) hz

/-- DLMF 13.2.37 with the sign `s = ±1`. -/
private theorem wronskian_cpow_mul_regularizedHGFun_singleton_exp_mul_kummerULog_units
    (a b : ℂ) (s : ℤˣ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z *
        deriv (fun t => exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I)) z -
        deriv (fun t => t ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} t) z *
          (exp z * kummerULog (b - a) b (log z + (s : ℂ) * π * I)) =
      -(z ^ (-b) * exp z) / Gamma (1 - a) := by
  have hz₀ := slitPlane_ne_zero hz
  set C := exp ((s : ℂ) * (1 - b) * π * I)
  set f := regularizedHGFun {a - b + 1} {2 - b}
  set g := fun t => exp t * kummerULog (2 - b - (a - b + 1)) (2 - b) (log t + (s : ℂ) * π * I)
  -- Kummer's second transformation (DLMF 13.2.40) at `e^{±πi} t`: `V = C t^{1-b} g(t)`
  have hV (t : ℂ) (ht : t ≠ 0) :
      exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I) = t ^ (1 - b) * (C * g t) := by
    rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub,
      show b - a - b + 1 = 2 - b - (a - b + 1) by ring, cpow_def_of_ne_zero ht,
      show (1 - b) * (log t + (s : ℂ) * π * I) = log t * (1 - b) + (s : ℂ) * (1 - b) * π * I by
        ring, exp_add]
    ring
  have hg : DifferentiableAt ℂ g z :=
    (hasDerivAt_exp_mul_kummerULog_log_add (a - b + 1) (2 - b) s hz).differentiableAt
  have hp : DifferentiableAt ℂ (fun t : ℂ => t ^ (1 - b)) z := differentiableAt_id.cpow_const hz
  have hf : DifferentiableAt ℂ f z := differentiable_regularizedHGFun_of_card_le (by simp) z
  have hd : deriv (fun t => exp t * kummerULog (b - a) b (log t + (s : ℂ) * π * I)) z =
      deriv (fun t => t ^ (1 - b) * (C * g t)) z := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [eventually_ne_nhds hz₀] with t ht
    exact hV t ht
  -- DLMF 13.2.35 at `(a - b + 1, 2 - b)`
  have hW := wronskian_regularizedHGFun_singleton_exp_mul_kummerULog_units (a - b + 1) (2 - b) s
    hz
  rw [show 2 - b - (a - b + 1) = 1 - a by ring] at hW
  have hpow : (z ^ (1 - b)) ^ 2 * z ^ (-(2 - b)) = z ^ (-b) := by
    rw [sq, ← cpow_add _ _ hz₀, ← cpow_add _ _ hz₀]
    ring_nf
  have hC : C * exp (-((s : ℂ) * (2 - b) * π * I)) = -1 := by
    rw [← exp_add, show (s : ℂ) * (1 - b) * π * I + -((s : ℂ) * (2 - b) * π * I) =
      -((s : ℂ) * π * I) by ring, exp_neg, exp_units_mul_pi_mul_I, inv_neg_one]
  rw [hd, hV z hz₀, hp.wronskian_mul_left hf (hg.const_mul C), deriv_const_mul_field']
  simp only [g, show 2 - b - (a - b + 1) = 1 - a by ring] at hW ⊢
  linear_combination (z ^ (1 - b)) ^ 2 * C * hW +
    z ^ (-(2 - b)) * exp z * (Gamma (1 - a))⁻¹ * (z ^ (1 - b)) ^ 2 * hC -
    exp z * (Gamma (1 - a))⁻¹ * hpow

/-- **The Wronskian of the shifted solution and the second solution at infinity** (DLMF 13.2.37):
on the slit plane, for all complex `a` and `b` and both signs, with
`v(z) = z^{1-b} 𝐌(a - b + 1, 2 - b, z)` and `V(z) = e^z U(b - a, b, e^{±πi} z)`,
`v(z) V'(z) - v'(z) V(z) = -z^{-b} e^z / Γ(1 - a)`. Here `U(b - a, b, e^{±πi} z)` is Tricomi's
function on the logarithmic plane at `log z ± πi`. -/
theorem wronskian_cpow_mul_regularizedHGFun_singleton_exp_mul_kummerULog (a b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z *
          deriv (fun t => exp t * kummerULog (b - a) b (log t + π * I)) z -
        deriv (fun t => t ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} t) z *
          (exp z * kummerULog (b - a) b (log z + π * I)) =
      -(z ^ (-b) * exp z) / Gamma (1 - a) ∧
    z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z *
          deriv (fun t => exp t * kummerULog (b - a) b (log t - π * I)) z -
        deriv (fun t => t ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} t) z *
          (exp z * kummerULog (b - a) b (log z - π * I)) =
      -(z ^ (-b) * exp z) / Gamma (1 - a) := by
  constructor
  · simpa only [Units.val_one, Int.cast_one, one_mul] using
      wronskian_cpow_mul_regularizedHGFun_singleton_exp_mul_kummerULog_units a b 1 hz
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul,
      ← sub_eq_add_neg] using
      wronskian_cpow_mul_regularizedHGFun_singleton_exp_mul_kummerULog_units a b (-1) hz

end Complex
