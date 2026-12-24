/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.FinitePropagation
public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Transport

/-!
# Checks for finite propagation speed

Checks of `LinearSystem.IsClassicalSolution.eq_zero_of_dist_lt`, which says that a classical
solution vanishes on the open cone `‖x − x₀‖ < R − c t` when its initial value vanishes on
`B(x₀, R)`, its source vanishes on the cone and `c` is a propagation speed.

* **Transport.** For `∂ₜu + a ∂ₓu = 0` and zero source, a classical solution whose initial value
  vanishes on `|x − x₀| < R` vanishes where `|x − x₀| < R − |a| t`. That the speed cannot be lowered
  is checked in `Examples/Analysis/PDE/SymmetricHyperbolic/PropagationSharpness.lean`.
* **Speed `0`.** With propagation speed `0` the cone is a cylinder: the solution at `x₀` is
  determined by its initial value and the source on an arbitrarily small ball about `x₀`
  (`Examples.eq_zero_of_isPropagationSpeed_zero_of_dist_lt`). Every symmetric `Aʲ` then vanishes
  (`Examples.eq_zero_of_isPropagationSpeed_zero` in `ConeWeight.lean`), so the system is an
  ordinary differential equation at each point.
* **The cone must be open.** For `c = 0` and `R = 0` the closed cone is the line `x = x₀`, on which
  the hypotheses, stated on empty open sets, say nothing: the constant solution `1` of `∂ₜu = 0`
  satisfies them and does not vanish at `x₀` (`Examples.not_eq_zero_on_closed_cone`).
-/

public section

open Matrix Set

namespace TauCeti.SymmetricHyperbolic.Examples

/-- **Transport.** A classical solution of `∂ₜu + a ∂ₓu = 0` whose initial value vanishes on
`|x − x₀| < R` vanishes where `|x − x₀| < R − |a| t`. -/
example {a T R t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin 1)} (hu : (transportSystem a).IsClassicalSolution 0 T u)
    (h0 : ∀ y, dist y x₀ < R → u 0 y = 0) (ht : t ∈ Icc 0 T) (hx : dist x x₀ < R - |a| * t) :
    u t x = 0 :=
  hu.eq_zero_of_dist_lt (isSymmetricHyperbolic_transportSystem a)
    (by simpa only [transportSystem_A0] using contDiff_const)
    (fun j ↦ by simpa only [transportSystem_A] using contDiff_const)
    (by simpa only [transportSystem_B] using continuous_const)
    ((isPropagationSpeed_transportSystem_iff a _).2 le_rfl) h0 (fun _ _ _ _ ↦ rfl) ht hx

variable {n N : ℕ}

/-- **Speed `0`.** If `0` is a propagation speed, a classical solution on `[0, T]` whose initial
value and source vanish on a ball about `x₀` vanishes on that ball at every time of `[0, T]`. -/
theorem eq_zero_of_isPropagationSpeed_zero_of_dist_lt {S : LinearSystem n N} {lam T R t : ℝ}
    {F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hu : S.IsClassicalSolution F T u) (hS : S.IsSymmetricHyperbolic lam)
    (hA0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A0 p.1 p.2))
    (hA : ∀ j, ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ of.symm (S.A j p.1 p.2))
    (hB : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ S.B p.1 p.2)
    (hc : S.IsPropagationSpeed 0) (h0 : ∀ y, dist y x₀ < R → u 0 y = 0)
    (hF : ∀ s ∈ Ioo 0 T, ∀ y, dist y x₀ < R → F s y = 0) (ht : t ∈ Icc 0 T)
    (hx : dist x x₀ < R) : u t x = 0 :=
  hu.eq_zero_of_dist_lt hS hA0 hA hB hc h0 (by simpa using hF) ht (by simpa using hx)

/-- **The cone must be open.** For transport with speed `0`, that is `∂ₜu = 0`, the constant
function `1` is a classical solution with zero source which satisfies the hypotheses of finite
propagation speed for `c = 0` and `R = 0`, and does not vanish on the closed cone
`‖x − x₀‖ ≤ R − c t`, the line `x = x₀`. -/
theorem not_eq_zero_on_closed_cone (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem 0).IsPropagationSpeed 0 ∧
      (transportSystem 0).IsClassicalSolution 0 T 1 ∧
      (∀ x, dist x x₀ < 0 → (1 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) 0 x = 0) ∧
      ∀ t x, dist x x₀ ≤ 0 - 0 * t →
        (1 : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) t x ≠ 0 := by
  refine ⟨(isPropagationSpeed_transportSystem_iff 0 0).2 abs_zero.le, ?_,
    fun x hx ↦ absurd hx dist_nonneg.not_gt, fun t x _ ↦ one_ne_zero⟩
  have h : transportSolution 0 (1 : ℝ → Fin 1 → ℝ) = 1 := by
    ext t x i
    simp
  exact h ▸ isClassicalSolution_transportSolution 0 T contDiff_const

end TauCeti.SymmetricHyperbolic.Examples
