/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Principal powers of a product along a connected set

The principal power `(z w) ^ s` need not be `z ^ s w ^ s`, since `arg z + arg w` may leave the
range `(-π, π]`. If `z` and `w` vary continuously over a connected set and `z`, `w` and `z w` stay
in the slit plane, then `arg z + arg w` cannot cross `±π`, so the power splits everywhere as soon as
the arguments add up to a value in `(-π, π)` at one point.

## Main results

* `Complex.arg_add_arg_mem_Ioo_of_isPreconnected`: the sum of the arguments stays in `(-π, π)`.
* `Complex.mul_cpow_of_isPreconnected`: `(f x * g x) ^ s = f x ^ s * g x ^ s`.
-/

public section

open Set

namespace Complex

variable {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℂ} {x₀ x : X}

/-- If `f`, `g` and `f * g` map the preconnected set `S` into the slit plane, `f` and `g` are
continuous on `S`, and `arg f + arg g` lies in `(-π, π)` at one point of `S`, then it does so at
every point of `S`. -/
theorem arg_add_arg_mem_Ioo_of_isPreconnected (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hfS : ∀ x ∈ S, f x ∈ slitPlane) (hgS : ∀ x ∈ S, g x ∈ slitPlane)
    (hfg : ∀ x ∈ S, f x * g x ∈ slitPlane) (hx₀ : x₀ ∈ S)
    (h₀ : arg (f x₀) + arg (g x₀) ∈ Ioo (-Real.pi) Real.pi) (hx : x ∈ S) :
    arg (f x) + arg (g x) ∈ Ioo (-Real.pi) Real.pi := by
  have hcont : ContinuousOn (fun x => |arg (f x) + arg (g x)|) S := fun z hz =>
    (((continuousAt_arg (hfS z hz)).comp_continuousWithinAt (hf z hz)).add
      ((continuousAt_arg (hgS z hz)).comp_continuousWithinAt (hg z hz))).abs
  rw [mem_Ioo, ← abs_lt] at h₀ ⊢
  by_contra! h
  -- otherwise the sum is `±π` somewhere, and there `f * g` is a negative real
  obtain ⟨z, hz, hzπ⟩ := hS.intermediate_value hx₀ hx hcont ⟨h₀.le, h⟩
  have hangle : ((arg (f z * g z) : ℝ) : Real.Angle) = Real.pi := by
    rw [arg_mul_coe_angle (slitPlane_ne_zero (hfS z hz)) (slitPlane_ne_zero (hgS z hz)),
      ← Real.Angle.coe_add]
    rcases (abs_eq Real.pi_pos.le).1 hzπ with h | h <;> simp [h]
  refine (mem_slitPlane_iff_arg.1 (hfg z hz)).1 ?_
  rw [← arg_coe_angle_toReal_eq_arg, hangle, Real.Angle.toReal_pi]

/-- If `f`, `g` and `f * g` map the preconnected set `S` into the slit plane, `f` and `g` are
continuous on `S`, and `arg f + arg g` lies in `(-π, π)` at one point of `S`, then the principal
powers of `f * g` split on `S`. -/
theorem mul_cpow_of_isPreconnected (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (hfS : ∀ x ∈ S, f x ∈ slitPlane) (hgS : ∀ x ∈ S, g x ∈ slitPlane)
    (hfg : ∀ x ∈ S, f x * g x ∈ slitPlane) (hx₀ : x₀ ∈ S)
    (h₀ : arg (f x₀) + arg (g x₀) ∈ Ioo (-Real.pi) Real.pi) (hx : x ∈ S) (s : ℂ) :
    (f x * g x) ^ s = f x ^ s * g x ^ s :=
  mul_cpow (Ioo_subset_Ioc_self
    (arg_add_arg_mem_Ioo_of_isPreconnected hS hf hg hfS hgS hfg hx₀ h₀ hx)) s

end Complex
