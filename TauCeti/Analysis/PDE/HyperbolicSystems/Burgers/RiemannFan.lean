/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HyperbolicSystems.ScalarSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Burgers' equation as a hyperbolic system

Burgers' equation `∂ₜu + ∂ₓ(u² / 2) = 0`, as a scalar system with states `Fin 1 → ℝ`, is strictly
hyperbolic with speed `λ(u) = u`, and its field is genuinely nonlinear. It has no Lax shock from
a state `a` to a state `b ≥ a`, since a Lax shock needs `b < s < a`: so the jump from `0` to `1`
with speed `1 / 2` satisfies the Rankine–Hugoniot condition but is not a Lax shock. For `a ≤ b`
the Riemann problem from `a` to `b` is solved by the rarefaction fan `W ξ = ξ` on `[a, b]`, which
is no wave at all when `a = b`.

## Main definitions

* `TauCeti.burgersFlux`, `TauCeti.burgersSpeed`: the flux `u² / 2` and the speed `u` of Burgers'
  equation as a system with one component.

## Main statements

* `TauCeti.isStrictlyHyperbolicOn_burgers`, `TauCeti.isGenuinelyNonlinearOn_burgers`.
* `TauCeti.not_isLaxShock_burgers_of_le`: there is no Lax shock from a state to a larger one.
* `TauCeti.isRarefactionFan_burgers`, `TauCeti.isRiemannFan_burgers_rarefaction` and
  `TauCeti.isWeakConservationLaw_burgers_rarefaction`: the rarefaction from `a` to `b ≥ a`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, § 3.4 and § 11.1.
* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Applied Mathematical Sciences 152, Springer, 2015, Chapter 5.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The flux `u² / 2` of Burgers' equation, as a system with one component. -/
def burgersFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ u 0 ^ 2 / 2

/-- The characteristic speed `u` of Burgers' equation. -/
def burgersSpeed (_ : Fin 1) (u : Fin 1 → ℝ) : ℝ := u 0

/-- Unfolds `TauCeti.burgersFlux`. -/
@[simp]
theorem burgersFlux_apply (u : Fin 1 → ℝ) (i : Fin 1) : burgersFlux u i = u 0 ^ 2 / 2 :=
  (rfl)

/-- Unfolds `TauCeti.burgersSpeed`. -/
@[simp]
theorem burgersSpeed_apply (k : Fin 1) (u : Fin 1 → ℝ) : burgersSpeed k u = u 0 :=
  (rfl)

/-- The Jacobian of the Burgers flux at `u` is multiplication by `u`. -/
theorem hasFDerivAt_burgersFlux (u : Fin 1 → ℝ) :
    HasFDerivAt burgersFlux (u 0 • ContinuousLinearMap.pi fun _ : Fin 1 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
  refine hasFDerivAt_pi'.2 fun _ ↦ ?_
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) u).pow 2).mul_const (1 / 2 : ℝ)
  convert h using 1
  · funext x
    simp only [burgersFlux]
    ring
  · ext v
    simp
    ring

/-- The speed of Burgers' equation has derivative the projection. -/
theorem hasFDerivAt_burgersSpeed (k : Fin 1) (u : Fin 1 → ℝ) :
    HasFDerivAt (burgersSpeed k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
      u :=
  hasFDerivAt_apply 0 u

/-- **Burgers' equation is strictly hyperbolic**, with speed `u` and eigenvector `1`. -/
theorem isStrictlyHyperbolicOn_burgers :
    IsStrictlyHyperbolicOn burgersFlux univ burgersSpeed scalarEigenvector := by
  refine isStrictlyHyperbolicOn_scalar isOpen_univ ?_ fun u _ _ ↦ ?_
  · unfold burgersFlux
    fun_prop
  · rw [(hasFDerivAt_burgersFlux u).fderiv]
    ext i
    simp

/-- **The field of Burgers' equation is genuinely nonlinear**: `∇λ · r = 1`. -/
theorem isGenuinelyNonlinearOn_burgers (k : Fin 1) :
    IsGenuinelyNonlinearOn burgersSpeed scalarEigenvector k univ :=
  isGenuinelyNonlinearOn_iff.2 fun u _ ↦ by
  simp [(hasFDerivAt_burgersSpeed k u).fderiv]

/-- **Burgers' equation has no Lax shock from a state to a larger one.** A Lax shock from `a` to
`b` needs `λ(b) < s < λ(a)`, that is `b < s < a`. -/
theorem not_isLaxShock_burgers_of_le {a b : Fin 1 → ℝ} (hab : a 0 ≤ b 0) (k : Fin 1) (s : ℝ) :
    ¬IsLaxShock burgersFlux burgersSpeed k a b s := fun h ↦ by
  have h₁ := h.speed_right_lt
  have h₂ := h.lt_speed_left
  simp only [burgersSpeed_apply] at h₁ h₂
  linarith

/-- The Lax condition is not implied by Rankine–Hugoniot: for Burgers' equation the jump from `0`
to `1` with speed `1 / 2` satisfies the Rankine–Hugoniot condition but is not a Lax shock. -/
example : burgersFlux 1 - burgersFlux 0 = (1 / 2 : ℝ) • (1 - 0) ∧
    ¬IsLaxShock burgersFlux burgersSpeed 0 0 1 (1 / 2) :=
  ⟨funext fun _ ↦ by norm_num, not_isLaxShock_burgers_of_le (by simp) _ _⟩

/-- **A rarefaction fan of Burgers' equation.** For `a < b`, the profile `ξ ↦ max a (min ξ b)`
is a rarefaction fan on the speeds `[a, b]`. -/
theorem isRarefactionFan_burgers {a b : ℝ} (hab : a < b) (k : Fin 1) :
    IsRarefactionFan burgersSpeed scalarEigenvector k (fun ξ _ ↦ max a (min ξ b)) a b where
  lt := hab
  speed_eq ξ hξ := by simp [hξ.1, hξ.2]
  exists_hasDerivWithinAt ξ hξ := by
    refine ⟨1, ?_⟩
    have h : HasDerivAt (fun ξ : ℝ ↦ fun _ : Fin 1 ↦ ξ) 1 ξ :=
      hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id ξ
    refine (h.hasDerivWithinAt.congr (fun η hη ↦ ?_) ?_).congr_deriv (by simp)
    · simp [hη.1, hη.2]
    · simp [hξ.1, hξ.2]

/-- **The rarefaction of Burgers' equation.** For `a ≤ b`, the profile `ξ ↦ max a (min ξ b)` is
a Riemann fan from `a` to `b`: a single rarefaction fan on the speeds `[a, b]`, or no wave at all
when `a = b`. -/
theorem isRiemannFan_burgers_rarefaction {a b : ℝ} (hab : a ≤ b) :
    IsRiemannFan burgersFlux burgersSpeed scalarEigenvector univ (fun _ ↦ a) (fun _ ↦ b)
      (fun ξ _ ↦ max a (min ξ b)) := by
  refine isRiemannFan_iff.2 ⟨![fun _ ↦ a, fun _ ↦ b], fun _ ↦ a, fun _ ↦ b, rfl, rfl, ?_⟩
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _, fun k k' h ↦ ?_,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun k k' h ↦ ?_, fun k ↦ ?_⟩
  · exact absurd h (Subsingleton.elim k k').not_lt
  · funext
    simp [max_eq_left (min_le_of_left_le (hξ 0).le)]
  · funext
    simp [min_eq_right (hξ 0).le, hab]
  · omega
  · have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rcases hab.eq_or_lt with rfl | hlt
    · exact .trivial _ _
    · have h := IsElementaryWave.rarefaction (f := burgersFlux) (isRarefactionFan_burgers hlt 0)
      convert h using 1 <;> funext <;> simp [hab]

/-- **The rarefaction of Burgers' equation is a weak solution**: for `a ≤ b`,
`u(t, x) = max a (min (x / t) b)` solves `∂ₜu + ∂ₓ(u² / 2) = 0` with the Riemann datum from `a`
to `b`. -/
theorem isWeakConservationLaw_burgers_rarefaction {a b : ℝ} (hab : a ≤ b) :
    IsWeakConservationLaw burgersFlux (riemannData (fun _ ↦ a) (fun _ ↦ b))
      fun t x _ ↦ max a (min (x / t) b) :=
  isWeakConservationLaw_of_isRiemannFan isStrictlyHyperbolicOn_burgers
    (isRiemannFan_burgers_rarefaction hab)

/-- The rarefaction `u(t, x) = max 0 (min (x / t) 1)` solves Burgers' equation with the Riemann
datum from `0` to `1`. -/
example : IsWeakConservationLaw burgersFlux (riemannData (fun _ ↦ 0) (fun _ ↦ 1))
    fun t x _ ↦ max 0 (min (x / t) 1) :=
  isWeakConservationLaw_burgers_rarefaction zero_le_one

end TauCeti
