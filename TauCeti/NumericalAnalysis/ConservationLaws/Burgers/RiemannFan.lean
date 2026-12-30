/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.ScalarSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Burgers' equation as a hyperbolic system

Burgers' equation `∂ₜu + ∂ₓ(u² / 2) = 0`, as a scalar system with states `Fin 1 → ℝ`, is strictly
hyperbolic with speed `λ(u) = u`, and its field is genuinely nonlinear. Its jump from `0` to `1`
with speed `1 / 2` satisfies the Rankine–Hugoniot condition but is not a Lax shock, since
`λ(1) = 1 > 1 / 2`; the Riemann problem from `0` to `1` is solved by the rarefaction fan
`W ξ = ξ` on `[0, 1]`.

## Main definitions

* `TauCeti.burgersFlux`, `TauCeti.burgersSpeed`: the flux `u² / 2` and the speed `u` of Burgers'
  equation as a system with one component.

## Main statements

* `TauCeti.isStrictlyHyperbolicOn_burgers`, `TauCeti.isGenuinelyNonlinearOn_burgers`.
* `TauCeti.not_isLaxShock_burgers_zero_one`: the Rankine–Hugoniot jump from `0` to `1` is not a
  Lax shock.
* `TauCeti.isRarefactionFan_burgers`, `TauCeti.isRiemannFan_burgers_rarefaction` and
  `TauCeti.isWeakConservationLaw_burgers_rarefaction`: the rarefaction from `0` to `1`.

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

/-- **The Lax condition is not implied by Rankine–Hugoniot.** For Burgers' equation the jump from
`0` to `1` with speed `1 / 2` satisfies the Rankine–Hugoniot condition, but it is not a Lax
shock: the speed `λ(1) = 1` on the right exceeds `1 / 2`. -/
theorem not_isLaxShock_burgers_zero_one :
    burgersFlux 1 - burgersFlux 0 = (1 / 2 : ℝ) • (1 - 0) ∧
      ¬IsLaxShock burgersFlux burgersSpeed 0 0 1 (1 / 2) := by
  refine ⟨funext fun _ ↦ ?_, fun h ↦ ?_⟩
  · simp [burgersFlux]
  · have := h.speed_right_lt
    simp [burgersSpeed] at this
    norm_num at this

/-- **A rarefaction fan of Burgers' equation.** The profile `ξ ↦ max 0 (min ξ 1)` is a
rarefaction fan on the speeds `[0, 1]`. -/
theorem isRarefactionFan_burgers :
    IsRarefactionFan burgersSpeed scalarEigenvector 0 (fun ξ _ ↦ max 0 (min ξ 1)) 0 1 where
  lt := one_pos
  speed_eq ξ hξ := by simp [burgersSpeed, hξ.1, hξ.2]
  exists_hasDerivWithinAt ξ hξ := by
    refine ⟨1, ?_⟩
    have h : HasDerivAt (fun ξ : ℝ ↦ fun _ : Fin 1 ↦ ξ) 1 ξ :=
      hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id ξ
    refine (h.hasDerivWithinAt.congr (fun η hη ↦ ?_) ?_).congr_deriv (by simp)
    · simp [hη.1, hη.2]
    · simp [hξ.1, hξ.2]

/-- **The rarefaction of Burgers' equation.** The profile `ξ ↦ max 0 (min ξ 1)` is a Riemann fan
from `0` to `1`: a single rarefaction fan on the speeds `[0, 1]`. -/
theorem isRiemannFan_burgers_rarefaction :
    IsRiemannFan burgersFlux burgersSpeed scalarEigenvector univ 0 1
      (fun ξ _ ↦ max 0 (min ξ 1)) := by
  refine isRiemannFan_iff.2 ⟨![0, 1], fun _ ↦ 0, fun _ ↦ 1, rfl, rfl, ?_⟩
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_univ _, fun k k' h ↦ ?_,
    fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, fun k k' h ↦ ?_, fun k ↦ ?_⟩
  · exact absurd h (Subsingleton.elim k k').not_lt
  · funext; simp [(hξ 0).le]
  · funext; simp [(hξ 0).le]
  · omega
  · have h := IsElementaryWave.rarefaction (f := burgersFlux) isRarefactionFan_burgers
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    convert h using 1 <;> funext <;> simp

/-- **The rarefaction of Burgers' equation is a weak solution**: `u(t, x) = max 0 (min (x / t) 1)`
solves `∂ₜu + ∂ₓ(u² / 2) = 0` with the Riemann datum from `0` to `1`. -/
theorem isWeakConservationLaw_burgers_rarefaction :
    IsWeakConservationLaw burgersFlux (riemannData 0 1) fun t x _ ↦ max 0 (min (x / t) 1) :=
  isWeakConservationLaw_of_isRiemannFan isStrictlyHyperbolicOn_burgers
    isRiemannFan_burgers_rarefaction

end TauCeti
