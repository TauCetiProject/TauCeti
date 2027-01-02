/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Second derivatives of functions of one variable

Computations of the second derivative `deriv (deriv f)` of a function of one variable.

The `n`-th iterated derivative of `fun x ↦ f (c * x)` is `c ^ n` times the `n`-th iterated
derivative of `f` at `c * x`; in particular its second derivative is `c ^ 2` times the second
derivative of `f` at `c * x`. As for `deriv_comp_mul_left`, no differentiability of `f` is needed,
since Mathlib's derivative is `0` wherever it is undefined. Mathlib's
`iteratedDeriv_comp_const_smul` states the same formula under a `ContDiff` hypothesis.

The second derivative of a quadratic polynomial `a + b s + c s ^ 2` is the constant `2 c`, and
the affine line `t ↦ a + t • b` has constant derivative `b` and vanishing second derivative.

The second derivative of the square root of a quadratic polynomial `Q s = a + b s + c s ^ 2` is
computed where `Q` is positive. Since `2 Q Q'' - Q' ^ 2` is the constant `4 a c - b ^ 2`, it is
`(4 a c - b ^ 2) / (4 Q √Q)`; at `0` this is `(4 a c - b ^ 2) / (4 a √a)`.

Under the change of variables `x = e^y` the operators `x d/dx` and `x² d²/dx²` become `d/dy` and
`d²/dy² - d/dy`: for `v` twice differentiable at `log x`, `x (v ∘ log)'(x) = v'(log x)` and
`x² (v ∘ log)''(x) = v''(log x) - v'(log x)`, and conversely
`(f ∘ exp)''(y) = e^y f'(e^y) + e^{2y} f''(e^y)`. These turn equations of Euler type, whose
coefficients `x` and `x²` degenerate at `0`, into equations with constant coefficients.

If `f′ = f ℓ` near a point `z` and `ℓ` has derivative `ℓ′` at `z`, then `f′` has derivative
`f(z) (ℓ(z) ^ 2 + ℓ′)` at `z`.

For `p` and `φ` differentiable near `z` and `F` differentiable near `φ z`, the product and chain
rules give `(p · (F ∘ φ))′ = p′ · (F ∘ φ) + p · (F′ ∘ φ) · φ′` on a neighbourhood of `z`; if also
`p′`, `φ′` are differentiable at `z` and `F′` at `φ z`, then

`(p · (F ∘ φ))′′ = p′′ · (F ∘ φ) + 2 p′ · (F′ ∘ φ) · φ′ + p · ((F′′ ∘ φ) · φ′ ^ 2 + (F′ ∘ φ) · φ′′)`

at `z`. These formulas transform a linear second-order differential equation under a change of
dependent variable `w = p · u` combined with a change of independent variable `ζ = φ(z)`. Over a
complete field they hold in particular when `p`, `φ` are analytic at `z` and `F` at `φ z`.

## Main results

* `TauCeti.deriv_deriv_eq_of_hasDerivAt`: identify `deriv (deriv φ) t` from `HasDerivAt φ (φ' τ) τ`
  near `t` and `HasDerivAt φ' v t`.
* `TauCeti.iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne`: the derivative of order `n`
  of a scalar-character germ vanishes at zero unless the `n`-th power of the rotation scalar
  equals the character.
* `TauCeti.iteratedDeriv_comp_mul_left`: the iterated derivatives of `fun x ↦ f (c * x)`, and
  `TauCeti.deriv_deriv_comp_mul_left` its second derivative.
* `TauCeti.deriv_deriv_fun_add`, `TauCeti.deriv_deriv_fun_sub`: the second derivative of a sum and
  of a difference of functions that are `C²` at the point.
* `TauCeti.deriv_and_deriv_deriv_mul_eq_of_eventuallyEq`: the first and second product rules
  on both sides of a local identity `f g = h k`.
* `TauCeti.deriv_deriv_linearCombination_eq_zero`: linear combinations of `C²` solutions of a
  linear second-order equation at a point are solutions.
* `TauCeti.hasDerivAt_deriv_sum_of_eventuallyEq`: the second derivative of a function locally
  equal to a finite sum.
* `TauCeti.deriv_deriv_quadratic`: the second derivative of `s ↦ a + b s + c s ^ 2`.
* `TauCeti.deriv_const_add_smul`, `TauCeti.iteratedDeriv_two_const_add_smul`: the first and
  second derivatives of the affine line `t ↦ a + t • b`.
* `TauCeti.deriv_deriv_sqrt_quadratic`: the second derivative of `s ↦ √(a + b s + c s ^ 2)`, and
  `TauCeti.deriv_deriv_sqrt_quadratic_zero` its value at `0`.
* `TauCeti.sq_mul_deriv_deriv_comp_log`, `TauCeti.deriv_deriv_comp_exp`: the second derivatives
  under the change of variables `x = e^y`.
* `TauCeti.hasDerivAt_deriv_of_eventually_hasDerivAt_mul`: the second derivative of `f` from a
  logarithmic derivative `ℓ` of `f`.
* `TauCeti.deriv_mul_comp_eventuallyEq`, `TauCeti.hasDerivAt_deriv_mul_comp`: the first
  derivative of `p · (F ∘ φ)` near a point and its second derivative at the point, with the
  analytic special cases `AnalyticAt.deriv_mul_comp_eventuallyEq`,
  `AnalyticAt.hasDerivAt_deriv_mul_comp`.
* `TauCeti.deriv_deriv_comp_of_comp_eventuallyEq_id`: the second-order chain rule through a
  local right inverse: if `h` and `w` are `C²` at `g ζ`, `g` is `C²` at `ζ`, and
  `h ∘ g = id` near `ζ`, then `u = w ∘ g` satisfies
  `h′(g ζ)² u′′(ζ) + h′′(g ζ) u′(ζ) = w′′(g ζ)`.
* `TauCeti.hasDerivAt_deriv_comp`: the pointwise second-order chain rule for `F ∘ φ` with
  `φ : 𝕜 → 𝕜'` and `F : 𝕜' → E`, which needs the second derivatives of `F` and `φ` only at the
  point and does not require continuous second derivatives.

The derivatives of `p · (F ∘ φ)` are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/FurtherTransformations/Quadratic.lean`.
-/

public section

open Filter Real Topology

namespace TauCeti

section CompMul

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Identify the second derivative of `φ` at `t` from its derivative near `t` and the
derivative of that function at `t`. -/
theorem deriv_deriv_eq_of_hasDerivAt {φ φ' : 𝕜 → F} {t : 𝕜} {v : F}
    (h : ∀ᶠ τ in 𝓝 t, HasDerivAt φ (φ' τ) τ) (h' : HasDerivAt φ' v t) : deriv (deriv φ) t = v := by
  have hφ : deriv φ =ᶠ[𝓝 t] φ' := h.mono fun τ hτ ↦ hτ.deriv
  rw [hφ.deriv_eq]
  exact h'.deriv

/-- The `n`-th iterated derivative of `fun x ↦ f (c * x)` is
`fun x ↦ c ^ n • iteratedDeriv n f (c * x)`, with no differentiability assumption on `f`. -/
theorem iteratedDeriv_comp_mul_left (n : ℕ) (c : 𝕜) (f : 𝕜 → F) :
    iteratedDeriv n (f <| c * ·) = fun x ↦ c ^ n • iteratedDeriv n f (c * x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_smul]
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, deriv_fun_const_smul_field, deriv_comp_mul_left,
      iteratedDeriv_succ, smul_smul, pow_succ]

/-- **Taylor support of a rotation-character germ.** If a vector-valued germ at zero obeys
`f (ζ * u) = χ • f u`, then its derivative of order `n` at zero vanishes unless `ζ ^ n = χ`.

If `ζ` is a primitive `m`-th root of unity and `χ = ζ ^ r`, the Taylor expansion of `f` at zero is
supported in degrees `n ≡ r [MOD m]`. -/
theorem iteratedDeriv_eq_zero_of_eventuallyEq_smul_of_pow_ne {f : 𝕜 → F} {ζ χ : 𝕜}
    {n : ℕ} (h : (fun u ↦ f (ζ * u)) =ᶠ[𝓝 0] fun u ↦ χ • f u)
    (hn : ζ ^ n ≠ χ) : iteratedDeriv n f 0 = 0 := by
  have hd := h.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_mul_left, iteratedDeriv_fun_const_smul_field] at hd
  simp only [mul_zero] at hd
  by_contra hD
  have hzero : (ζ ^ n - χ) • iteratedDeriv n f 0 = 0 := by
    rw [sub_smul, hd, sub_self]
  exact hn (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hD))

/-- The second derivative of `fun x ↦ f (c * x)` at `x` is `c ^ 2 • deriv (deriv f) (c * x)`,
with no differentiability assumption on `f`. -/
theorem deriv_deriv_comp_mul_left (c : 𝕜) (f : 𝕜 → F) (x : 𝕜) :
    deriv (deriv (f <| c * ·)) x = c ^ 2 • deriv (deriv f) (c * x) := by
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
    congrFun (iteratedDeriv_comp_mul_left 2 c f) x

end CompMul

section AddSub

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f g : 𝕜 → F} {x : 𝕜}

/-- The second derivative of a sum of functions that are `C²` at `x`: Mathlib's
`iteratedDeriv_fun_add` at order two, written with `deriv`. -/
theorem deriv_deriv_fun_add (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    deriv (deriv fun y ↦ f y + g y) x = deriv (deriv f) x + deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_add hf hg

/-- The second derivative of a difference of functions that are `C²` at `x`: Mathlib's
`iteratedDeriv_fun_sub` at order two, written with `deriv`. -/
theorem deriv_deriv_fun_sub (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    deriv (deriv fun y ↦ f y - g y) x = deriv (deriv f) x - deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_sub hf hg

/-- Linear combinations of solutions of a linear second-order equation: if `u` and `v` are `C²`
at `x` and both satisfy `A w'' + B w' + C w = 0` at `x`, then so does `a u + b v`. -/
theorem deriv_deriv_linearCombination_eq_zero {u v : 𝕜 → 𝕜} (hu : ContDiffAt 𝕜 2 u x)
    (hv : ContDiffAt 𝕜 2 v x) {A B C : 𝕜}
    (hu' : A * deriv^[2] u x + B * deriv u x + C * u x = 0)
    (hv' : A * deriv^[2] v x + B * deriv v x + C * v x = 0) (a b : 𝕜) :
    A * deriv^[2] (fun y ↦ a * u y + b * v y) x + B * deriv (fun y ↦ a * u y + b * v y) x +
      C * (a * u x + b * v x) = 0 := by
  have key (k : ℕ) (hk : k ≤ 2) :
      iteratedDeriv k (fun y ↦ a * u y + b * v y) x =
        a * iteratedDeriv k u x + b * iteratedDeriv k v x := by
    rw [iteratedDeriv_fun_add ((contDiffAt_const.mul hu).of_le (by exact_mod_cast hk))
      ((contDiffAt_const.mul hv).of_le (by exact_mod_cast hk))]
    simp only [iteratedDeriv_const_mul_field]
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  simp only [iteratedDeriv_eq_iterate, Function.iterate_one] at h1 h2
  rw [h1, h2]
  linear_combination a * hu' + b * hv'

/-- If `f` agrees near `u` with a finite sum `∑ i ∈ t, g i`, each `g i` is differentiable near
`u`, and each `deriv (g i)` has derivative `d i` at `u`, then `deriv f` has derivative
`∑ i ∈ t, d i` at `u`. -/
theorem hasDerivAt_deriv_sum_of_eventuallyEq {ι : Type*} {t : Finset ι} {g : ι → 𝕜 → F}
    {d : ι → F} {u : 𝕜} (heq : f =ᶠ[𝓝 u] fun s ↦ ∑ i ∈ t, g i s)
    (hd₁ : ∀ i ∈ t, ∀ᶠ s in 𝓝 u, DifferentiableAt 𝕜 (g i) s)
    (hd₂ : ∀ i ∈ t, HasDerivAt (deriv (g i)) (d i) u) :
    HasDerivAt (deriv f) (∑ i ∈ t, d i) u := by
  have hdeq : deriv f =ᶠ[𝓝 u] fun s ↦ ∑ i ∈ t, deriv (g i) s := by
    filter_upwards [heq.deriv, (Filter.eventually_all_finset t).mpr hd₁] with s hs hds
    rw [hs, deriv_fun_sum hds]
  exact (HasDerivAt.fun_sum hd₂).congr_of_eventuallyEq hdeq

end AddSub

section Product

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {f g h k : 𝕜 → A} {x : 𝕜}

/-- The first and second product rules on both sides of a local identity `f g = h k`. -/
theorem deriv_and_deriv_deriv_mul_eq_of_eventuallyEq
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x)
    (hh : ContDiffAt 𝕜 2 h x) (hk : ContDiffAt 𝕜 2 k x)
    (hrel : ∀ᶠ y in 𝓝 x, f y * g y = h y * k y) :
    deriv f x * g x + f x * deriv g x = deriv h x * k x + h x * deriv k x ∧
      deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x =
        deriv (deriv h) x * k x + 2 * (deriv h x * deriv k x) + h x * deriv (deriv k) x := by
  have he : (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ h y * k y := hrel
  constructor
  · rw [← deriv_fun_mul (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
      he.deriv_eq,
      deriv_fun_mul (hh.differentiableAt two_ne_zero) (hk.differentiableAt two_ne_zero)]
  · have h₂ := he.iteratedDeriv_eq 2
    rw [iteratedDeriv_two_fun_mul hf hg, iteratedDeriv_two_fun_mul hh hk] at h₂
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h₂

end Product

section Quadratic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The derivative of a quadratic polynomial `a + b * s + c * s ^ 2` at `t` is `b + 2 * c * t`. -/
theorem hasDerivAt_quadratic (a b c t : 𝕜) :
    HasDerivAt (fun s ↦ a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := HasDerivAt.add (HasDerivAt.const_add a (HasDerivAt.const_mul b (hasDerivAt_id t)))
    (HasDerivAt.const_mul c (hasDerivAt_pow 2 t))
  convert h using 1
  · ext u
    simp only [id, Pi.add_apply]
  · simp only [mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- The second derivative of a quadratic polynomial `a + b * s + c * s ^ 2` is `2 * c`. -/
theorem deriv_deriv_quadratic (a b c t : 𝕜) :
    deriv (deriv fun s ↦ a + b * s + c * s ^ 2) t = 2 * c := by
  have h : deriv (fun s ↦ a + b * s + c * s ^ 2) = fun s ↦ b + 2 * c * s :=
    funext fun s ↦ (hasDerivAt_quadratic a b c s).deriv
  rw [h]
  simp

/-- Subtracting a quadratic subtracts its exact second derivative. -/
theorem _root_.ContDiffAt.deriv_deriv_sub_quadratic {B : 𝕜 → 𝕜} {t : 𝕜}
    (hB : ContDiffAt 𝕜 2 B t) (a b c : 𝕜) :
    deriv (deriv (fun s ↦ B s - (a + b * s + c * s ^ 2))) t =
      deriv (deriv B) t - 2 * c := by
  have hpoly : ContDiffAt 𝕜 2 (fun s ↦ a + b * s + c * s ^ 2) t := by fun_prop
  have h := iteratedDeriv_sub hB hpoly
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_deriv_quadratic, Pi.sub_def] using h

end Quadratic

section AffineLine

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the affine line `t ↦ a + t • b` is constantly `b`. -/
theorem deriv_const_add_smul (a b : F) : deriv (fun t : 𝕜 ↦ a + t • b) = fun _ ↦ b :=
  funext fun t ↦ by simpa using (((hasDerivAt_id t).smul_const b).const_add a).deriv

/-- The second derivative of the affine line `t ↦ a + t • b` vanishes. -/
@[simp]
theorem iteratedDeriv_two_const_add_smul (a b : F) :
    iteratedDeriv 2 (fun t : 𝕜 ↦ a + t • b) = 0 := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const_add_smul, deriv_const',
    Pi.zero_def]

end AffineLine

section LogDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If `f′ = f · ℓ` near `z`, so that `ℓ` is a logarithmic derivative of `f` there, and `ℓ` has
derivative `ℓ′` at `z`, then `f′` has derivative `f(z) (ℓ(z) ^ 2 + ℓ′)` at `z`. -/
theorem hasDerivAt_deriv_of_eventually_hasDerivAt_mul {f ℓ : 𝕜 → 𝕜} {ℓ' z : 𝕜}
    (hf : ∀ᶠ w in 𝓝 z, HasDerivAt f (f w * ℓ w) w) (hℓ : HasDerivAt ℓ ℓ' z) :
    HasDerivAt (deriv f) (f z * (ℓ z ^ 2 + ℓ')) z := by
  have hev : deriv f =ᶠ[𝓝 z] fun w ↦ f w * ℓ w := hf.mono fun w hw ↦ hw.deriv
  refine ((hf.self_of_nhds.mul hℓ).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

end LogDeriv

section MulComp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p φ F : 𝕜 → 𝕜} {z : 𝕜}

/-- The derivative of `p · (F ∘ φ)` near a point `z` near which `p` and `φ` are differentiable
and `F` is differentiable at the values of `φ`: it agrees on a neighbourhood of `z` with
`p′ · (F ∘ φ) + p · (F′ ∘ φ) · φ′`. -/
theorem deriv_mul_comp_eventuallyEq (hp : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 p w)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 F (φ w)) :
    deriv (fun w ↦ p w * F (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w) := by
  filter_upwards [hp, hφ, hF] with w h1 h2 h3
  exact (h1.hasDerivAt.mul (h3.hasDerivAt.comp w h2.hasDerivAt)).deriv

/-- The derivative of `p · (F ∘ φ)`, as a function, has derivative
`p′′ · F(φ) + 2 p′ · F′(φ) · φ′ + p · (F′′(φ) · φ′ ^ 2 + F′(φ) · φ′′)` at a point `z`, when `p`,
`φ` are differentiable near `z`, `F` is differentiable at the values of `φ` near `z`, and `p′`,
`φ′` are differentiable at `z` and `F′` at `φ z`. -/
theorem hasDerivAt_deriv_mul_comp (hp : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 p w)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w) (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 F (φ w))
    (hp' : DifferentiableAt 𝕜 (deriv p) z) (hφ' : DifferentiableAt 𝕜 (deriv φ) z)
    (hF' : DifferentiableAt 𝕜 (deriv F) (φ z)) :
    HasDerivAt (deriv fun w ↦ p w * F (φ w))
      (deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (deriv (deriv F) (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z)) z := by
  -- Differentiate the first-derivative formula once more, term by term.
  have hφz := hφ.self_of_nhds.hasDerivAt
  have hFφ := hF.self_of_nhds.hasDerivAt.comp z hφz
  have hF'φ := hF'.hasDerivAt.comp z hφz
  have h : HasDerivAt (fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w)) _ z :=
    (hp'.hasDerivAt.mul hFφ).add (hp.self_of_nhds.hasDerivAt.mul (hF'φ.mul hφ'.hasDerivAt))
  refine (h.congr_of_eventuallyEq (deriv_mul_comp_eventuallyEq hp hφ hF)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

end MulComp

section RightInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **The second-order chain rule through a right-inverse branch.** If `h` and `w` are `C²`
at `g ζ`, `g` is `C²` at `ζ`, and `h ∘ g = id` near `ζ`, then `u = w ∘ g` satisfies
`h′(g ζ)² u′′(ζ) + h′′(g ζ) u′(ζ) = w′′(g ζ)`. -/
theorem deriv_deriv_comp_of_comp_eventuallyEq_id {h g w : 𝕜 → 𝕜} {ζ : 𝕜}
    (hh : ContDiffAt 𝕜 2 h (g ζ)) (hg : ContDiffAt 𝕜 2 g ζ) (hw : ContDiffAt 𝕜 2 w (g ζ))
    (hhg : h ∘ g =ᶠ[𝓝 ζ] id) :
    deriv h (g ζ) ^ 2 * deriv (deriv (w ∘ g)) ζ + deriv (deriv h) (g ζ) * deriv (w ∘ g) ζ =
      deriv (deriv w) (g ζ) := by
  -- The chain rule to first and second order, for `f = h` and `f = w`.
  have key (f : 𝕜 → 𝕜) (hf : ContDiffAt 𝕜 2 f (g ζ)) :
      deriv (f ∘ g) ζ = deriv f (g ζ) * deriv g ζ ∧ deriv (deriv (f ∘ g)) ζ =
        deriv (deriv f) (g ζ) * deriv g ζ ^ 2 + deriv f (g ζ) * deriv (deriv g) ζ :=
    ⟨deriv_comp ζ (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero), by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_comp_two hf hg⟩
  -- Differentiating `h ∘ g = id` once and twice.
  obtain ⟨h₁, h₂⟩ := key h hh
  rw [hhg.deriv_eq] at h₁
  rw [hhg.deriv.deriv_eq] at h₂
  simp only [deriv_id', deriv_const'] at h₁ h₂
  obtain ⟨u₁, u₂⟩ := key w hw
  rw [u₁, u₂]
  linear_combination (deriv w (g ζ) * deriv (deriv h) (g ζ) * deriv g ζ -
      deriv (deriv w) (g ζ) * (deriv h (g ζ) * deriv g ζ + 1)) * h₁ -
    deriv w (g ζ) * deriv h (g ζ) * h₂

end RightInverse

section CompSecond

variable {𝕜 𝕜' E : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {φ : 𝕜 → 𝕜'} {F : 𝕜' → E} {z : 𝕜}

/-- **The pointwise second-order chain rule**: `(F ∘ φ)′` has derivative
`φ′(z) ^ 2 • F′′(φ z) + φ′′(z) • F′(φ z)` at `z`, when `φ` is differentiable near `z`, `F` is
differentiable at the values of `φ` near `z`, `φ′` is differentiable at `z` and `F′` at `φ z`.
The maps `φ : 𝕜 → 𝕜'` and `F : 𝕜' → E` may be differentiated over different fields.
Unlike `iteratedDeriv_comp_two`, this rule needs second derivatives only at the point. -/
theorem hasDerivAt_deriv_comp (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜 φ w)
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt 𝕜' F (φ w)) (hφ' : DifferentiableAt 𝕜 (deriv φ) z)
    (hF' : DifferentiableAt 𝕜' (deriv F) (φ z)) :
    HasDerivAt (deriv fun w ↦ F (φ w))
      (deriv φ z ^ 2 • deriv (deriv F) (φ z) + deriv (deriv φ) z • deriv F (φ z)) z := by
  -- Near `z`, `(F ∘ φ)′ = φ′ • (F′ ∘ φ)`; differentiate this product once more at `z`.
  have hev : deriv (fun w ↦ F (φ w)) =ᶠ[𝓝 z] fun w ↦ deriv φ w • deriv F (φ w) := by
    filter_upwards [hφ, hF] with w h1 h2
    exact (h2.hasDerivAt.scomp w h1.hasDerivAt).deriv
  refine ((hφ'.hasDerivAt.smul (hF'.hasDerivAt.scomp z hφ.self_of_nhds.hasDerivAt))
    |>.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [smul_smul, ← sq, Function.comp_apply]

end CompSecond

/-- The second derivative of the square root of a quadratic polynomial
`Q s = a + b * s + c * s ^ 2` at a point `t` where `Q` is positive is
`(4 * a * c - b ^ 2) / (4 * Q t * √(Q t))`. -/
theorem deriv_deriv_sqrt_quadratic {a b c t : ℝ} (ht : 0 < a + b * t + c * t ^ 2) :
    deriv (deriv fun s ↦ √(a + b * s + c * s ^ 2)) t =
      (4 * a * c - b ^ 2) / (4 * (a + b * t + c * t ^ 2) * √(a + b * t + c * t ^ 2)) := by
  have hQ (s : ℝ) := hasDerivAt_quadratic a b c s
  have hpos : ∀ᶠ s in 𝓝 t, 0 < a + b * s + c * s ^ 2 :=
    continuousAt_const.eventually_lt (HasDerivAt.continuousAt (hQ t)) ht
  have hderiv : deriv (fun s ↦ √(a + b * s + c * s ^ 2)) =ᶠ[𝓝 t]
      fun s ↦ (b + 2 * c * s) / (2 * √(a + b * s + c * s ^ 2)) :=
    hpos.mono fun s hs ↦ (HasDerivAt.sqrt (hQ s) hs.ne').deriv
  have hnum : HasDerivAt (fun s ↦ b + 2 * c * s) (2 * c) t := by
    simpa using HasDerivAt.const_add b (HasDerivAt.const_mul (2 * c) (hasDerivAt_id t))
  have hden : HasDerivAt (fun s ↦ 2 * √(a + b * s + c * s ^ 2))
      (2 * ((b + 2 * c * t) / (2 * √(a + b * t + c * t ^ 2)))) t :=
    HasDerivAt.const_mul 2 (HasDerivAt.sqrt (hQ t) ht.ne')
  rw [hderiv.deriv_eq, (HasDerivAt.fun_div hnum hden (by positivity)).deriv]
  have hsq := Real.sq_sqrt ht.le
  field_simp
  rw [hsq]
  ring

/-- The second derivative at `0` of the square root of a quadratic polynomial
`a + b * s + c * s ^ 2` with `0 < a` is `(4 * a * c - b ^ 2) / (4 * a * √a)`. -/
theorem deriv_deriv_sqrt_quadratic_zero {a b c : ℝ} (ha : 0 < a) :
    deriv (deriv fun s ↦ √(a + b * s + c * s ^ 2)) 0 = (4 * a * c - b ^ 2) / (4 * a * √a) := by
  simpa using deriv_deriv_sqrt_quadratic (b := b) (c := c) (t := 0) (by simpa using ha)

section LogExp

variable {f v : ℝ → ℝ} {x y : ℝ}

/-- Under the change of variables `x = e^y` the operator `x² d²/dx²` is `d²/dy² - d/dy`:
`x² (v ∘ log)''(x) = v''(log x) - v'(log x)` for `x ≠ 0`. -/
theorem sq_mul_deriv_deriv_comp_log (hv' : DifferentiableAt ℝ (deriv v) (log x)) (hx : x ≠ 0) :
    x ^ 2 * deriv (deriv fun x ↦ v (log x)) x = deriv (deriv v) (log x) - deriv v (log x) := by
  have hev : deriv (fun x ↦ v (log x)) =ᶠ[𝓝 x] fun x ↦ deriv v (log x) / x := by
    filter_upwards [eventually_ne_nhds hx] with z hz0
    rw [← mul_deriv_comp_log hz0]
    field_simp
  have h : HasDerivAt (fun x ↦ deriv v (log x) / x)
      ((deriv (deriv v) (log x) * x⁻¹ * x - deriv v (log x) * 1) / x ^ 2) x :=
    (hv'.hasDerivAt.comp x (hasDerivAt_log hx)).div (hasDerivAt_id x) hx
  rw [hev.deriv_eq, h.deriv]
  field_simp

/-- The second derivative of `f ∘ exp`: `(f ∘ exp)''(y) = e^y f'(e^y) + e^{2y} f''(e^y)`. -/
theorem deriv_deriv_comp_exp (hf' : DifferentiableAt ℝ (deriv f) (exp y)) :
    deriv (deriv fun y ↦ f (exp y)) y =
      exp y * deriv f (exp y) + exp y ^ 2 * deriv (deriv f) (exp y) := by
  have hd : deriv (fun y ↦ f (exp y)) = fun y ↦ exp y * deriv f (exp y) :=
    funext fun _ ↦ deriv_comp_exp
  have h : HasDerivAt (fun y ↦ exp y * deriv f (exp y))
      (exp y * deriv f (exp y) + exp y * (deriv (deriv f) (exp y) * exp y)) y :=
    (hasDerivAt_exp y).mul (hf'.hasDerivAt.comp y (hasDerivAt_exp y))
  rw [hd, h.deriv]
  ring

end LogExp

end TauCeti

namespace AnalyticAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {p φ F : 𝕜 → 𝕜} {z : 𝕜}

/-- The derivative of `p · (F ∘ φ)` near a point `z` where `p` and `φ` are analytic and `F` is
analytic at `φ z`: it agrees on a neighbourhood of `z` with `p′ · (F ∘ φ) + p · (F′ ∘ φ) · φ′`. -/
theorem deriv_mul_comp_eventuallyEq (hp : AnalyticAt 𝕜 p z) (hφ : AnalyticAt 𝕜 φ z)
    (hF : AnalyticAt 𝕜 F (φ z)) :
    deriv (fun w ↦ p w * F (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv p w * F (φ w) + p w * (deriv F (φ w) * deriv φ w) :=
  TauCeti.deriv_mul_comp_eventuallyEq (hp.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.continuousAt.eventually (hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt))

/-- The derivative of `p · (F ∘ φ)`, as a function, has derivative
`p′′ · F(φ) + 2 p′ · F′(φ) · φ′ + p · (F′′(φ) · φ′ ^ 2 + F′(φ) · φ′′)` at a point `z` where `p`
and `φ` are analytic and `F` is analytic at `φ z`. -/
theorem hasDerivAt_deriv_mul_comp (hp : AnalyticAt 𝕜 p z) (hφ : AnalyticAt 𝕜 φ z)
    (hF : AnalyticAt 𝕜 F (φ z)) :
    HasDerivAt (deriv fun w ↦ p w * F (φ w))
      (deriv (deriv p) z * F (φ z) + 2 * deriv p z * (deriv F (φ z) * deriv φ z) +
        p z * (deriv (deriv F) (φ z) * deriv φ z ^ 2 + deriv F (φ z) * deriv (deriv φ) z)) z :=
  TauCeti.hasDerivAt_deriv_mul_comp (hp.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    (hφ.continuousAt.eventually (hF.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt))
    hp.deriv.differentiableAt hφ.deriv.differentiableAt hF.deriv.differentiableAt

end AnalyticAt
