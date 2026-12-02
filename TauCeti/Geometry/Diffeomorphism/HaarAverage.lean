/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator

/-!
# Haar averages of operators over a group of diffeomorphisms

Let `ρ : G →* (M ≃ₘ M)` be an action of a group `G` on a manifold `M` by diffeomorphisms, and let
`ν` be a measure on `G`, such as a Haar measure. The **Haar average** of an operator `P` on the
complex-valued `C^n` functions on `M` is the operator

`avg(P) u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`,

where `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` is the pushforward
(`Diffeomorph.pushforwardOperator`). It is the analogue for infinite groups of the finite average
`|G|⁻¹ ∑_g (ρ g)_* P` of `TauCeti.Geometry.Diffeomorphism.PushforwardOperator`. This file proves
its two basic properties:

* `TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`: for a left-invariant measure `ν`,
  the Haar average of any operator commutes with the action, `(ρ h)_* avg(P) = avg(P)`.
* `TauCeti.integral_pushforwardOperator_apply_of_forall_eq`: for a probability measure `ν`, the
  Haar average of an invariant operator is the operator itself; in particular, for the trivial
  action, averaging does nothing.

The invariance is the left invariance of `ν`, through `(ρ h)_* (ρ g)_* = (ρ (h g))_*`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging operators over a compact group).
-/

public section

noncomputable section

open MeasureTheory Diffeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [MeasurableSpace G] {ν : Measure G} {ρ : G →* (M ≃ₘ^n⟮I, I⟯ M)}
  {P Q : Module.End ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **The Haar average is invariant.** If `ν` is left-invariant and `Q` is the Haar average of
`P`, that is `Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)` for all `u` and `x`, then `Q` commutes with the
action: `(ρ h)_* Q = Q` for every `h ∈ G`. -/
theorem pushforwardOperator_eq_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant]
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (h : G) :
    (ρ h).pushforwardOperator Q = Q := by
  ext u x
  rw [pushforwardOperator_apply_apply, hQ, hQ]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun g ↦ (ρ g).pushforwardOperator P u x) h)
  congr 1
  ext g
  have hmul : (ρ h * ρ g).pushforwardOperator P =
      (ρ h).pushforwardOperator ((ρ g).pushforwardOperator P) := by
    simpa using DFunLike.congr_fun (map_mul (pushforwardOperatorHom I M n) (ρ h) (ρ g)) P
  rw [map_mul, hmul, pushforwardOperator_apply_apply (ρ h)]

/-- **Averaging fixes invariant operators.** For a probability measure `ν`, the Haar average
`u ↦ ∫ ((ρ g)_* P) u dν(g)` of an operator `P` with `(ρ g)_* P = P` for every `g` is `P`. In
particular averaging over the trivial action does nothing. -/
theorem integral_pushforwardOperator_apply_of_forall_eq [IsProbabilityMeasure ν]
    (hP : ∀ g, (ρ g).pushforwardOperator P = P) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν = P u x := by
  simp [hP]

end TauCeti
