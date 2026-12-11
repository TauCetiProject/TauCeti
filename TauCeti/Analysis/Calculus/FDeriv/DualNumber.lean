/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The first-order expansion of a scalar function as a dual number

For a function `g : P → 𝕜` on a normed space over a nontrivially normed field `𝕜` and `w v : P`,
the dual number `g w + (D g (w) v) ε` in `𝕜[ε]` records the value of `g` at `w` and its derivative
at `w` in the direction `v` (`jetDualNumber`). The rule of Leibniz says that this expansion is
multiplicative on functions differentiable at `w`: it behaves like a ring homomorphism from germs
of differentiable functions to `𝕜[ε]`, attached to the tangent vector `v` at `w`.

## Main definitions

* `TauCeti.jetDualNumber g w v`: the dual number `g w + (fderiv 𝕜 g w v) ε`.

## Main results

* `TauCeti.jetDualNumber_mul`, `TauCeti.jetDualNumber_add`, `TauCeti.jetDualNumber_pow`,
  `TauCeti.jetDualNumber_const`: the expansion is compatible with the ring operations, on
  functions differentiable at `w`.
* `TauCeti.inl_eq_jetDualNumber_iff`: the expansion has no `ε` term exactly when the derivative
  vanishes in the direction.
* `Filter.EventuallyEq.jetDualNumber_eq`: the expansion only depends on the germ of `g` at `w`.
* `TauCeti.jetDualNumber_comp`: the chain rule.
-/

public section

open Topology TrivSqZeroExt

open scoped DualNumber

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {g h : P → 𝕜} {w v : P}

/-- The first-order expansion `g w + (D g (w) v) ε` of a function `g : P → 𝕜` at `w` in the
direction `v`, as a dual number. The derivative is `fderiv 𝕜 g w v`, which is `0` when `g` is not
differentiable at `w`. -/
noncomputable def jetDualNumber (g : P → 𝕜) (w v : P) : 𝕜[ε] :=
  inl (g w) + inr (fderiv 𝕜 g w v)

/-- The constant term of the first-order expansion is the value. -/
@[simp]
theorem fst_jetDualNumber (g : P → 𝕜) (w v : P) : (jetDualNumber g w v).fst = g w := by
  simp [jetDualNumber]

/-- The `ε` term of the first-order expansion is the derivative in the direction. -/
@[simp]
theorem snd_jetDualNumber (g : P → 𝕜) (w v : P) :
    (jetDualNumber g w v).snd = fderiv 𝕜 g w v := by
  simp [jetDualNumber]

/-- The first-order expansion in the direction `0` is the value. -/
@[simp]
theorem jetDualNumber_zero_right (g : P → 𝕜) (w : P) : jetDualNumber g w 0 = inl (g w) := by
  ext <;> simp

/-- The first-order expansion has no `ε` term exactly when the derivative vanishes in the
direction. -/
theorem inl_eq_jetDualNumber_iff : inl (g w) = jetDualNumber g w v ↔ fderiv 𝕜 g w v = 0 := by
  simp [TrivSqZeroExt.ext_iff, eq_comm]

/-- The first-order expansion of a constant function is the constant. -/
@[simp]
theorem jetDualNumber_const (c : 𝕜) (w v : P) : jetDualNumber (fun _ : P ↦ c) w v = inl c := by
  ext <;> simp

/-- The first-order expansion at `w` only depends on the germ of the function at `w`. -/
theorem _root_.Filter.EventuallyEq.jetDualNumber_eq (hgh : g =ᶠ[𝓝 w] h) (v : P) :
    jetDualNumber g w v = jetDualNumber h w v := by
  ext
  · simpa using hgh.self_of_nhds
  · simp [hgh.fderiv_eq]

/-- The first-order expansion of a sum of functions differentiable at `w` is the sum of the
first-order expansions. -/
theorem jetDualNumber_add (hg : DifferentiableAt 𝕜 g w) (hh : DifferentiableAt 𝕜 h w) (v : P) :
    jetDualNumber (fun z ↦ g z + h z) w v = jetDualNumber g w v + jetDualNumber h w v := by
  ext
  · simp
  · simp [fderiv_fun_add hg hh]

/-- **The rule of Leibniz**: the first-order expansion of a product of functions differentiable at
`w` is the product of the first-order expansions, in the ring of dual numbers. -/
theorem jetDualNumber_mul (hg : DifferentiableAt 𝕜 g w) (hh : DifferentiableAt 𝕜 h w) (v : P) :
    jetDualNumber (fun z ↦ g z * h z) w v = jetDualNumber g w v * jetDualNumber h w v := by
  ext
  · simp
  · simp [fderiv_fun_mul hg hh, mul_comm]

/-- The first-order expansion of a power of a function differentiable at `w` is the power of the
first-order expansion. -/
theorem jetDualNumber_pow (hg : DifferentiableAt 𝕜 g w) (v : P) (n : ℕ) :
    jetDualNumber (fun z ↦ g z ^ n) w v = jetDualNumber g w v ^ n := by
  induction n with
  | zero => simp [TrivSqZeroExt.inl_one]
  | succ n ih => simp only [pow_succ, jetDualNumber_mul (hg.fun_pow n) hg, ih]

/-- **The chain rule** for first-order expansions: the expansion of `g ∘ c` at `q` in the direction
`u` is the expansion of `g` at `c q` in the direction `c' u`, where `c'` is the derivative of `c`
at `q`. -/
theorem jetDualNumber_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] {c : Q → P}
    {c' : Q →L[𝕜] P} {q : Q} (hg : DifferentiableAt 𝕜 g (c q)) (hc : HasFDerivAt c c' q) (u : Q) :
    jetDualNumber (fun z ↦ g (c z)) q u = jetDualNumber g (c q) (c' u) := by
  ext
  · simp
  · have hd : HasFDerivAt (fun z ↦ g (c z)) ((fderiv 𝕜 g (c q)).comp c') q :=
      hg.hasFDerivAt.comp q hc
    rw [snd_jetDualNumber, snd_jetDualNumber, hd.fderiv, ContinuousLinearMap.comp_apply]

end TauCeti
