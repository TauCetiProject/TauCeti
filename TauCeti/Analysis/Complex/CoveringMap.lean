/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy of the exponential covering map

The exponential map `exp : ℂ → ℂ ∖ {0}` is a covering map (`Complex.isCoveringMap_exp`) whose
fibre over a point `x` is a coset of `2πiℤ`. This file computes its monodromy: transporting a
point of the fibre along a path `γ` of `ℂ ∖ {0}` adds the displacement `f 1 - f 0` of any
continuous logarithm `f` of `γ`. In particular the loop `t ↦ x e^{2πint}`, which winds `n` times
around the origin, acts on the fibre over `x` by translation by `2πin`. So the fundamental group of
`ℂ ∖ {0}` acts on the fibre `2πiℤ` over `1` through translations by `2πiℤ`.

## Main results

* `Complex.coe_monodromy_exp`: monodromy along a path adds the displacement of a logarithm of the
  path.
* `Complex.coe_monodromy_exp_of_winding`: monodromy along the loop winding `n` times around the
  origin adds `2πin`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.1 (the computation of
  `π₁(S¹)` by lifting loops along the exponential).
-/

public section

open Real

namespace Complex

/-- **Monodromy of the exponential cover is translation by the displacement of a logarithm.** If
`f` is a continuous logarithm of a path `γ` from `x` to `y` in `ℂ ∖ {0}`, then transporting a point
`e` of the fibre of `exp` over `x` along `γ` gives `e + (f 1 - f 0)`. -/
theorem coe_monodromy_exp {x y : {z : ℂ // z ≠ 0}} (γ : Path x y) (f : C(unitInterval, ℂ))
    (hf : ∀ t, exp (f t) = γ t)
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + (f 1 - f 0) := by
  have he : exp (e : ℂ) = exp (f 0) := by
    rw [hf, γ.source]
    exact congrArg Subtype.val e.property
  -- The lift of `γ` starting at `e` is `t ↦ e - f 0 + f t`.
  rw [isCoveringMap_exp.monodromy_eq_apply_one (Γ := ⟨fun t ↦ (e : ℂ) - f 0 + f t, by fun_prop⟩)
    (funext fun t ↦ Subtype.ext ?_) (by simp)]
  · simp only [ContinuousMap.coe_mk]
    ring
  · simp [exp_add, exp_sub, he, hf, x.property]

/-- **The loop winding `n` times around the origin translates the fibre by `2πin`.** If `γ` is the
loop `t ↦ x e^{2πint}` at `x` in `ℂ ∖ {0}`, then transporting a point `e` of the fibre of `exp`
over `x` along `γ` gives `e + 2πin`. -/
theorem coe_monodromy_exp_of_winding {x : {z : ℂ // z ≠ 0}} (n : ℤ) (γ : Path x x)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = x * exp (2 * π * I * n * (t : ℝ)))
    (e : (fun z : ℂ ↦ (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x}) :
    (isCoveringMap_exp.monodromy (.mk γ) e : ℂ) = e + 2 * π * I * n := by
  have he : exp (e : ℂ) = x := congrArg Subtype.val e.property
  rw [coe_monodromy_exp γ ⟨fun t ↦ (e : ℂ) + 2 * π * I * n * (t : ℝ), by fun_prop⟩
    (fun t ↦ by simp [exp_add, he, hγ])]
  simp

end Complex
