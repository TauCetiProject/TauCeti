/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Hamiltonians that are functions of a radial function of a Liouville field

Let `ω` be a symplectic form with primitive `α` and Liouville field `Z` (`ι_Z ω = α`), with the
convention `ι_{X_H} ω = dH`. A **radial function** of `Z` on an open set `U` is a function `ρ`,
differentiable on `U`, with `dρ(Z) = ρ` there, so that it is multiplied by `eˢ` along the time-`s`
flow of `Z`. Examples are the radial coordinate of the cylindrical end of a Liouville completion
(`TauCeti.IsLiouvilleCompletion.mvfderiv_liouvilleRadialCoordinate_apply`) and the radial
coordinate of the boundary collar of a Liouville domain inside the ambient manifold, on both sides
of the boundary (`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`); Hamiltonians that are
functions of the latter define the Viterbo transfer map of a Liouville subdomain. This file
computes the Hamiltonian dynamics of a Hamiltonian `F = φ ∘ ρ` on `U`:

* `α(X_F) = ω(Z, X_F) = -dF(Z) = -ρ φ'(ρ)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_of_eventuallyEq_comp`);
* an integral curve of `X_F` that meets `U` on a level `{ρ = c}` stays on it, as soon as the part
  of that level inside `U` is closed in `M`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mem_and_apply_eq_of_isMIntegralCurve`): `ρ` is constant
  along the orbit while it stays in `U`, and the orbit cannot leave `U` without leaving the closed
  level;
* such an orbit has action `-∫_γ α - ∫₀¹ F(γ(t)) dt = c φ'(c) - φ(c)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve`),
  also as a capped orbit
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_of_isMIntegralCurve`);
* `c φ'(c) - φ(c)` is minus the value at `0` of the tangent line of `φ` at `c`, so it is at least
  `a φ'(c) - φ(a)` where `φ` is convex on `[a, c]`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mul_deriv_sub_le_neg_pathIntegral_sub_integral`) and at
  most `b φ'(c) - φ(b)` where `φ` is concave on `[c, b]`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_le_mul_deriv_sub`). These
  two bounds separate into action windows the orbits of a Hamiltonian that rises steeply across a
  collar and then levels off, on the convex lower bend and the concave upper bend of `φ`.

These are assembled into the action windows of such a **step profile**. On a level `c` with
`φ'(c) ≠ 0` the `1`-periodic orbits of `X_F` are the `φ'(c)`-periodic orbits of `X_ρ` run at speed
`φ'(c)` (`TauCeti.SmoothTwoForm.exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp`), and on a
level with `φ'(c) = 0` every orbit is constant
(`TauCeti.SmoothTwoForm.IsNondegenerate.apply_eq_of_isMIntegralCurve_of_deriv_eq_zero`). So on the
lower bend `[a, c₀]`, where `φ` is convex and nondecreasing, an orbit is constant with action
`-φ(a)` or sits on a level where `φ'(c) > 0` is such a period and has action at least
`a φ'(c) - φ(a)`; on the upper bend `[c₀, b]`, where `φ` is concave and nondecreasing, it is
constant with action `-φ(b)` or has action at most `b φ'(c) - φ(b)`. Given a threshold `l` that
these bounds clear at the periods, the orbits on the lower bend have action `-φ(a)` or greater than
`l`, and those on the upper bend action `-φ(b)` or less than `l`. This is the separation of the
generators of a step Hamiltonian, nearly constant inside a Liouville subdomain, steep across the
collar of its boundary and nearly constant outside, on which the Viterbo transfer map rests.

The versions of these results for the radial coordinate of the cylindrical end of a completion are
in `TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian` and
`TauCeti.Geometry.Symplectic.Liouville.OrbitAction`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for a radial function `ρ` on `U`:

* `apply_hamiltonianVectorField_of_eventuallyEq_comp`: `α(X_F) = -ρ φ'(ρ)` where `F = φ ∘ ρ`.
* `mem_and_apply_eq_of_isMIntegralCurve`: the orbits of `X_F` stay on the levels of `ρ` in `U`;
  `mem_and_apply_eq_of_forall_hasMFDerivAt`: so do those of a time-dependent `F_t = φ_t ∘ ρ`.
* `neg_pathIntegral_sub_integral_of_isMIntegralCurve`,
  `contractibleLoopAction_of_isMIntegralCurve`: the action of an orbit on the level `c` is
  `c φ'(c) - φ(c)`.
* `mul_deriv_sub_le_neg_pathIntegral_sub_integral`,
  `neg_pathIntegral_sub_integral_le_mul_deriv_sub`: bounds on the action from convexity and from
  concavity of `φ`.
* `apply_eq_of_isMIntegralCurve_of_deriv_eq_zero`: the orbits on a critical level of `φ` are
  constant.
* `neg_pathIntegral_sub_integral_eq_or_mul_deriv_sub_le_of_convexOn`,
  `neg_pathIntegral_sub_integral_eq_or_le_mul_deriv_sub_of_concaveOn`: the orbits on a convex and on
  a concave nondecreasing part of `φ`.
* `neg_pathIntegral_sub_integral_eq_or_gt_of_convexOn`,
  `neg_pathIntegral_sub_integral_eq_or_lt_of_concaveOn`: the action windows of the lower and the
  upper bend of a step profile.

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp`: the `1`-periodic orbits of `X_F` on a
  level `c` with `φ'(c) ≠ 0` are the `φ'(c)`-periodic orbits of `X_ρ` there.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Sections 3 and 7(7a) (Hamiltonians linear at infinity and their periodic orbits, and the
  Hamiltonians defining the Viterbo transfer).
* A. Oancea, *A survey of Floer homology for manifolds with contact type boundary or symplectic
  homology*, Ensaios Matemáticos 7 (2004), Section 3 (radial Hamiltonians and the actions of
  their orbits).
* C. Viterbo, *Functors and computations in Floer homology with applications. I*, Geom. Funct.
  Anal. 9 (1999), 985–1033, Section 1 (the Hamiltonians defining the transfer map).
-/

public section

open Filter Function Set
open scoped Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {x : M} {F ρ : M → ℝ} {φ : ℝ → ℝ}

/-- **The primitive on the field of a radial Hamiltonian.** Let `Z` be the Liouville field of `ω`
for the primitive `α`, `ι_Z ω = α`, and let `ρ` be differentiable at `x` with `dρ(Z) = ρ` at `x`.
If a Hamiltonian `F` agrees with `φ ∘ ρ` near `x`, then `α(X_F) = -ρ φ'(ρ)` at `x`. -/
theorem apply_hamiltonianVectorField_of_eventuallyEq_comp (hω : ω.IsNondegenerate)
    (hZ : RoughForm.interior Z ω.val = α.val) (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x)
    (hρZ : mvfderiv I ρ x (Z x) = ρ x) (hF : F =ᶠ[𝓝 x] φ ∘ ρ) (hφ : DifferentiableAt ℝ φ (ρ x)) :
    α.val x ![ω.hamiltonianVectorField F x] = -(ρ x * deriv φ (ρ x)) := by
  rw [hF.hamiltonianVectorField_eq, SmoothTwoForm.hamiltonianVectorField_comp hφ hρ,
    ← SmoothForm.degreeOneEquiv_coe_apply, map_smul, SmoothForm.degreeOneEquiv_coe_apply,
    hω.apply_hamiltonianVectorField_of_interior_eq (z := Z x)
      (fun v ↦ by rw [← hZ, RoughForm.interior_apply]), hρZ, smul_eq_mul]
  ring

variable {U : Set M} {γ : ℝ → M} {t₀ : ℝ}

/-- **Orbits of time-dependent radial Hamiltonians stay on the levels.** Let `ρ` be differentiable
on an open set `U`, and let the Hamiltonians `G t` agree with `ψ t ∘ ρ` on `U`, where `ψ t` is
differentiable on `ρ(U)`. If a solution `γ` of `γ' t = X_{G t}(γ t)` meets `U` at time `t₀`, and the
part `{y ∈ U | ρ y = ρ (γ t₀)}` of its level inside `U` is closed in `M`, then `γ` stays in `U` on
that level for all time. -/
theorem mem_and_apply_eq_of_forall_hasMFDerivAt {G : ℝ → M → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hG : ∀ t, EqOn (G t) (ψ t ∘ ρ) U) (hψ : ∀ t, ∀ y ∈ U, DifferentiableAt ℝ (ψ t) (ρ y))
    (hγ : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ω.hamiltonianVectorField (G t) (γ t))))
    (ht₀ : γ t₀ ∈ U) (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (t : ℝ) :
    γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  -- While `γ` is in `U`, the derivative of `ρ ∘ γ` is `dρ(X_{G t}) = (ψ t)'(ρ) dρ(X_ρ) = 0`.
  have hd (u : ℝ) (hu : γ u ∈ U) : HasDerivAt (ρ ∘ γ) 0 u := by
    have h := TauCeti.Manifold.hasDerivWithinAt_comp_curve (s := univ) (hρ _ hu)
      (hγ u).hasMFDerivWithinAt
    rwa [((hG u).eventuallyEq_of_mem (hU.mem_nhds hu)).hamiltonianVectorField_eq,
      SmoothTwoForm.hamiltonianVectorField_comp (hψ u _ hu) (hρ _ hu), map_smul,
      (hω.isHamiltonianVectorField_hamiltonianVectorField _).mvfderiv_apply_self, smul_zero,
      hasDerivWithinAt_univ] at h
  -- The set of times at which `γ` is on the level inside `U` is clopen and nonempty.
  set S := {t | γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀)}
  have hclosed : IsClosed S := hK.preimage hγc
  have hopen : IsOpen S := by
    refine Metric.isOpen_iff.2 fun u hu ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγc) u hu.1
    refine ⟨ε, hε, fun v hv ↦ ⟨hball hv, Eq.trans ?_ hu.2⟩⟩
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected
      (fun w hw ↦ (hd w (hball hw)).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hd w (hball hw)).deriv) hv (Metric.mem_ball_self hε)
  have hS := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (Nonempty.ne_empty ⟨t₀, ht₀, rfl⟩)
  exact eq_univ_iff_forall.1 hS t

/-- **Orbits of radial Hamiltonians stay on the levels.** Let `F` agree with `φ ∘ ρ` on an open
set `U`, where `ρ` is differentiable on `U` and `φ` is differentiable on `ρ(U)`. If an integral
curve `γ` of `X_F` meets `U` at time `t₀`, and the part `{y ∈ U | ρ y = ρ (γ t₀)}` of its level
inside `U` is closed in `M`, then `γ` stays in `U` on that level for all time. -/
theorem mem_and_apply_eq_of_isMIntegralCurve (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (t : ℝ) :
    γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀) :=
  hω.mem_and_apply_eq_of_forall_hasMFDerivAt (G := fun _ ↦ F) (ψ := fun _ ↦ φ) hU hρ (fun _ ↦ hF)
    (fun _ ↦ hφ) hγ ht₀ hK t

variable (hZ : RoughForm.interior Z ω.val = α.val)

include hZ in
/-- **The primitive along an orbit of a radial Hamiltonian.** Let `ρ` be a radial function of the
Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`, with
`φ` differentiable on `ρ(U)`. Along an integral curve `γ` of `X_F` that meets `U` on the level `c`,
where the part of that level inside `U` is closed in `M`, the primitive takes the constant value
`-c φ'(c)` on the velocity of `γ`. -/
theorem apply_curveVelocity_of_isMIntegralCurve (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hF : EqOn F (φ ∘ ρ) U) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (t : ℝ) :
    α.val (γ t) (fun _ ↦ Manifold.curveVelocity I γ t) =
      -(ρ (γ t₀) * deriv φ (ρ (γ t₀))) := by
  obtain ⟨hU', hc⟩ := hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ hγ ht₀ hK t
  rw [(Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγ t).2, ← Matrix.vec_single_eq_const,
    hω.apply_hamiltonianVectorField_of_eventuallyEq_comp hZ (hρ _ hU') (hρZ _ hU')
      (hF.eventuallyEq_of_mem (hU.mem_nhds hU')) (hφ _ hU'), hc]

include hZ in
/-- **The line integral of the primitive along an orbit of a radial Hamiltonian.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.apply_curveVelocity_of_isMIntegralCurve`, the
integral of the primitive along `γ` over `[a, b]` is `-(b - a) c φ'(c)`, where `c` is the level
of `γ`. -/
theorem pathIntegral_of_isMIntegralCurve (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hF : EqOn F (φ ∘ ρ) U) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (a b : ℝ) :
    pathIntegral α.val γ a b = -((b - a) * (ρ (γ t₀) * deriv φ (ρ (γ t₀)))) := by
  simp only [pathIntegral_def,
    hω.apply_curveVelocity_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK,
    intervalIntegral.integral_const, smul_eq_mul, mul_neg]

include hZ in
/-- **The action of an orbit of a radial Hamiltonian.** Let `ρ` be a radial function of the
Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`, with
`φ` differentiable on `ρ(U)`. An integral curve `γ` of `X_F` that meets `U` on the level `c`, where
the part of that level inside `U` is closed in `M`, has action
`-∫_γ α - ∫₀¹ F(γ(t)) dt = c φ'(c) - φ(c)`. -/
theorem neg_pathIntegral_sub_integral_of_isMIntegralCurve (hω : ω.IsNondegenerate)
    (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) :
    -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) =
      ρ (γ t₀) * deriv φ (ρ (γ t₀)) - φ (ρ (γ t₀)) := by
  have hFγ : ∀ t, F (γ t) = φ (ρ (γ t₀)) := fun t ↦ by
    obtain ⟨hU', hc⟩ := hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ hγ ht₀ hK t
    rw [hF hU', comp_apply, hc]
  simp only [hω.pathIntegral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK, hFγ,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

include hZ in
/-- **The action of a capped orbit of a radial Hamiltonian.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve`, if
`dα = ω` and the orbit `γ` on the level `c` has a cap, its action as a contractible loop is
`c φ'(c) - φ(c)`. -/
theorem contractibleLoopAction_of_isMIntegralCurve (hω : ω.IsNondegenerate)
    (hα : mextDeriv α.val = ω.val) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) {u : ℝ × ℝ → M} (hu : IsCap I u γ) :
    contractibleLoopAction ω.val (fun _ ↦ F) γ =
      ρ (γ t₀) * deriv φ (ρ (γ t₀)) - φ (ρ (γ t₀)) := by
  rw [← hα, contractibleLoopAction_mextDeriv (α.isSmoothForm.of_le (by simp)) _ hu,
    exactLoopAction_def]
  exact hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK

include hZ in
/-- **The action on a convex part of the profile is bounded below.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve`, if the
orbit `γ` lies on the level `c` and `φ` is convex on `[a, c]` for some `a < c`, then the action of
`γ` is at least `a φ'(c) - φ(a)`: the tangent line of `φ` at `c` lies below `φ` at `a`. -/
theorem mul_deriv_sub_le_neg_pathIntegral_sub_integral (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hF : EqOn F (φ ∘ ρ) U) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) {a : ℝ} (ha : a < ρ (γ t₀))
    (hφc : ConvexOn ℝ (Icc a (ρ (γ t₀))) φ) :
    a * deriv φ (ρ (γ t₀)) - φ a ≤ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  rw [hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK]
  have hslope := hφc.slope_le_deriv (left_mem_Icc.2 ha.le) (right_mem_Icc.2 ha.le) ha
    (hφ _ ht₀)
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 ha)] at hslope
  linarith

include hZ in
/-- **The action on a concave part of the profile is bounded above.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve`, if the
orbit `γ` lies on the level `c` and `φ` is concave on `[c, b]` for some `b > c`, then the action of
`γ` is at most `b φ'(c) - φ(b)`: the tangent line of `φ` at `c` lies above `φ` at `b`. -/
theorem neg_pathIntegral_sub_integral_le_mul_deriv_sub (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y)
    (hF : EqOn F (φ ∘ ρ) U) (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) {b : ℝ} (hb : ρ (γ t₀) < b)
    (hφc : ConcaveOn ℝ (Icc (ρ (γ t₀)) b) φ) :
    -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) ≤ b * deriv φ (ρ (γ t₀)) - φ b := by
  rw [hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK]
  have hslope := hφc.slope_le_deriv (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le) hb
    (hφ _ ht₀)
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hb)] at hslope
  linarith

end IsNondegenerate

/-! ### Periodic orbits on a level and the action windows of a step profile -/

section Step

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {F ρ : M → ℝ} {φ : ℝ → ℝ} {U : Set M} {γ : ℝ → M} {t₀ c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Along a curve on the level `c` inside `U`, where `F = φ ∘ ρ`, the Hamiltonian vector field
of `F` is `φ'(c) X_ρ`. -/
private theorem isMIntegralCurve_hamiltonianVectorField_iff_smul (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : DifferentiableAt ℝ φ c) (hγc : ∀ t, γ t ∈ U ∧ ρ (γ t) = c) :
    IsMIntegralCurve γ (ω.hamiltonianVectorField F) ↔
      IsMIntegralCurve γ (deriv φ c • ω.hamiltonianVectorField ρ) :=
  isMIntegralCurve_congr_vectorField fun t ↦ by
    rw [Pi.smul_apply, (hF.eventuallyEq_of_mem (hU.mem_nhds (hγc t).1)).hamiltonianVectorField_eq,
      SmoothTwoForm.hamiltonianVectorField_comp ((hγc t).2 ▸ hφ) (hρ _ (hγc t).1), (hγc t).2]

omit [FiniteDimensional ℝ E] in
/-- **Periodic orbits of a radial Hamiltonian on a level.** Let `F` agree with `φ ∘ ρ` on an open
set `U`, where `ρ` is differentiable on `U`, and let `c` be a level at which `φ` is differentiable
with `φ'(c) ≠ 0`. Then `X_F` has a `1`-periodic integral curve on the level `{ρ = c}` of `U`
exactly when `X_ρ` has a `φ'(c)`-periodic one there: on that level `X_F = φ'(c) X_ρ`, and the two
curves are reparametrizations of each other. -/
theorem exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : DifferentiableAt ℝ φ c) (hc : deriv φ c ≠ 0) :
    (∃ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField F) ∧ Periodic γ 1 ∧
        ∀ t, γ t ∈ U ∧ ρ (γ t) = c) ↔
      ∃ δ : ℝ → M, IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c := by
  set a := deriv φ c
  constructor
  · -- Reparametrize a `1`-periodic orbit of `X_F` to an `a`-periodic orbit of `X_ρ`.
    rintro ⟨γ, hγ, hγ1, hγc⟩
    refine ⟨γ ∘ (· * a⁻¹), ?_, fun t ↦ ?_, fun t ↦ hγc _⟩
    · have := ((isMIntegralCurve_hamiltonianVectorField_iff_smul hU hρ hF hφ hγc).1 hγ).comp_mul
        a⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · simp only [comp_apply, add_mul, mul_inv_cancel₀ hc, hγ1 (t * a⁻¹)]
  · -- Reparametrize an `a`-periodic orbit of `X_ρ` to a `1`-periodic orbit of `X_F`.
    rintro ⟨δ, hδ, hδa, hδc⟩
    refine ⟨δ ∘ (· * a), (isMIntegralCurve_hamiltonianVectorField_iff_smul hU hρ hF hφ
      fun t ↦ hδc _).2 (hδ.comp_mul a), fun t ↦ ?_, fun t ↦ hδc _⟩
    simp only [comp_apply, add_mul, one_mul, hδa (t * a)]

namespace IsNondegenerate

/-- **Orbits on a critical level of the profile are constant.** Let `F` agree with `φ ∘ ρ` on an
open set `U`, where `ρ` is differentiable on `U` and `φ` is differentiable on `ρ(U)`. An integral
curve `γ` of `X_F` meeting `U` on a level `c` with `φ'(c) = 0`, where the part of that level inside
`U` is closed in `M`, is constant: `X_F = φ'(c) X_ρ` vanishes along it. -/
theorem apply_eq_of_isMIntegralCurve_of_deriv_eq_zero (hω : ω.IsNondegenerate)
    (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (hd : deriv φ (ρ (γ t₀)) = 0) (s t : ℝ) :
    γ t = γ s := by
  have hγc := hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ hγ ht₀ hK
  refine ((isMIntegralCurve_hamiltonianVectorField_iff_smul hU hρ hF (hφ _ ht₀) hγc).1 hγ)
    |>.apply_eq_of_forall_eq_zero (fun u ↦ ?_) s t
  rw [Pi.smul_apply, hd, zero_smul]

variable (hZ : RoughForm.interior Z ω.val = α.val)

include hZ in
/-- **The orbits on a convex rising part of the profile.** Let `ρ` be a radial function of the
Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`, with
`φ` differentiable on `ρ(U)`, convex and nondecreasing on `[a, c₀]` for some `a < c₀`. Let `γ` be
an integral curve of `X_F` meeting `U` on a level `c ∈ [a, c₀]`, where the part of that level
inside `U` is closed in `M`. Then either `γ` is constant with action `-φ(a)`, or `φ'(c) > 0` and the
action of `γ` is at least `a φ'(c) - φ(a)`. -/
theorem neg_pathIntegral_sub_integral_eq_or_mul_deriv_sub_le_of_convexOn
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) {a c₀ : ℝ} (hac₀ : a < c₀)
    (hc : ρ (γ t₀) ∈ Icc a c₀) (hφc : ConvexOn ℝ (Icc a c₀) φ) (hφm : MonotoneOn φ (Icc a c₀)) :
    ((∀ t, γ t = γ t₀) ∧ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ a) ∨
      (0 < deriv φ (ρ (γ t₀)) ∧
        a * deriv φ (ρ (γ t₀)) - φ a ≤ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t)) := by
  set c := ρ (γ t₀)
  have haction := hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK
  -- `φ` is nondecreasing on `[a, c₀]`, so `φ'(c) ≥ 0`.
  have hd : 0 ≤ deriv φ c := by
    rw [← (hφ _ ht₀).derivWithin (uniqueDiffOn_Icc hac₀ c hc)]
    exact hφm.derivWithin_nonneg
  -- The tangent line of `φ` at `c` lies below `φ` at `a`.
  have hlow : a * deriv φ c - φ a ≤ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
    rcases hc.1.eq_or_lt with hac | hac
    · rw [haction, hac]
    · exact hω.mul_deriv_sub_le_neg_pathIntegral_sub_integral hZ hU hρ hρZ hF hφ hγ ht₀ hK hac
        (hφc.subset (Icc_subset_Icc_right hc.2) (convex_Icc _ _))
  rcases hd.eq_or_lt with hd | hd
  · -- If `φ'(c) = 0`, the orbit is constant, and convexity and monotonicity give `φ(c) = φ(a)`.
    refine Or.inl ⟨fun t ↦
      hω.apply_eq_of_isMIntegralCurve_of_deriv_eq_zero hU hρ hF hφ hγ ht₀ hK hd.symm t₀ t, ?_⟩
    have hle : φ a ≤ φ c := hφm (left_mem_Icc.2 hac₀.le) hc hc.1
    rw [haction, ← hd] at hlow ⊢
    linarith
  · exact Or.inr ⟨hd, hlow⟩

include hZ in
/-- **The orbits on a concave rising part of the profile.** Let `ρ` be a radial function of the
Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`, with
`φ` differentiable on `ρ(U)`, concave and nondecreasing on `[c₀, b]` for some `c₀ < b`. Let `γ` be
an integral curve of `X_F` meeting `U` on a level `c ∈ [c₀, b]`, where the part of that level
inside `U` is closed in `M`. Then either `γ` is constant with action `-φ(b)`, or `φ'(c) > 0` and the
action of `γ` is at most `b φ'(c) - φ(b)`. -/
theorem neg_pathIntegral_sub_integral_eq_or_le_mul_deriv_sub_of_concaveOn
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) {c₀ b : ℝ} (hc₀b : c₀ < b)
    (hc : ρ (γ t₀) ∈ Icc c₀ b) (hφc : ConcaveOn ℝ (Icc c₀ b) φ) (hφm : MonotoneOn φ (Icc c₀ b)) :
    ((∀ t, γ t = γ t₀) ∧ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ b) ∨
      (0 < deriv φ (ρ (γ t₀)) ∧
        -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) ≤ b * deriv φ (ρ (γ t₀)) - φ b) := by
  set c := ρ (γ t₀)
  have haction := hω.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF hφ hγ ht₀ hK
  -- `φ` is nondecreasing on `[c₀, b]`, so `φ'(c) ≥ 0`.
  have hd : 0 ≤ deriv φ c := by
    rw [← (hφ _ ht₀).derivWithin (uniqueDiffOn_Icc hc₀b c hc)]
    exact hφm.derivWithin_nonneg
  -- The tangent line of `φ` at `c` lies above `φ` at `b`.
  have hup : -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) ≤ b * deriv φ c - φ b := by
    rcases hc.2.eq_or_lt with hcb | hcb
    · rw [haction, ← hcb]
    · exact hω.neg_pathIntegral_sub_integral_le_mul_deriv_sub hZ hU hρ hρZ hF hφ hγ ht₀ hK hcb
        (hφc.subset (Icc_subset_Icc_left hc.1) (convex_Icc _ _))
  rcases hd.eq_or_lt with hd | hd
  · -- If `φ'(c) = 0`, the orbit is constant, and concavity and monotonicity give `φ(c) = φ(b)`.
    refine Or.inl ⟨fun t ↦
      hω.apply_eq_of_isMIntegralCurve_of_deriv_eq_zero hU hρ hF hφ hγ ht₀ hK hd.symm t₀ t, ?_⟩
    have hle : φ c ≤ φ b := hφm hc (right_mem_Icc.2 hc₀b.le) hc.2
    rw [haction, ← hd] at hup ⊢
    linarith
  · exact Or.inr ⟨hd, hup⟩

include hZ in
/-- **The action window of the lower bend of a step profile.** Let `ρ` be a radial function of
the Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`,
with `φ` differentiable on `ρ(U)`, convex and nondecreasing on `[a, c₀]` for some `a < c₀`. Let `l`
be a threshold with `l < a φ'(c) - φ(a)` at every level `c ∈ [a, c₀]` with `φ'(c) > 0` on which `U`
carries a `φ'(c)`-periodic orbit of `X_ρ`. Then every `1`-periodic orbit of `X_F` meeting `U` on a
level in `[a, c₀]`, where the part of that level inside `U` is closed in `M`, is either constant
with action `-φ(a)` or has action greater than `l`.

The hypothesis on `l` holds as soon as `l + φ(a) < a T` for every period `T > 0` of a closed orbit
of `X_ρ` on these levels of `U`, since the nonconstant orbits sit on the levels where `φ'(c)` is
such a period (`TauCeti.SmoothTwoForm.exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp`).
This is the inner half of the separation of the orbits of a step Hamiltonian, nearly constant
inside a Liouville subdomain and rising steeply across the collar of its boundary: the orbits on
the convex lower bend have large action. -/
theorem neg_pathIntegral_sub_integral_eq_or_gt_of_convexOn
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y)) {a c₀ l : ℝ} (hac₀ : a < c₀)
    (hφc : ConvexOn ℝ (Icc a c₀) φ) (hφm : MonotoneOn φ (Icc a c₀))
    (hper : ∀ c ∈ Icc a c₀, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → l < a * deriv φ c - φ a)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (hγ1 : Periodic γ 1) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (hc : ρ (γ t₀) ∈ Icc a c₀) :
    ((∀ t, γ t = γ t₀) ∧ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ a) ∨
      l < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  refine (hω.neg_pathIntegral_sub_integral_eq_or_mul_deriv_sub_le_of_convexOn hZ hU hρ hρZ hF hφ hγ
    ht₀ hK hac₀ hc hφc hφm).imp_right fun ⟨hd, hlow⟩ ↦ ?_
  have hδ := (exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp hU hρ hF (hφ _ ht₀) hd.ne').1
    ⟨γ, hγ, hγ1, hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ hγ ht₀ hK⟩
  exact (hper _ hc hd hδ).trans_le hlow

include hZ in
/-- **The action window of the upper bend of a step profile.** Let `ρ` be a radial function of
the Liouville field on an open set `U`, `dρ(Z) = ρ` there, and let `F` agree with `φ ∘ ρ` on `U`,
with `φ` differentiable on `ρ(U)`, concave and nondecreasing on `[c₀, b]` for some `c₀ < b`. Let `l`
be a threshold with `b φ'(c) - φ(b) < l` at every level `c ∈ [c₀, b]` with `φ'(c) > 0` on which `U`
carries a `φ'(c)`-periodic orbit of `X_ρ`. Then every `1`-periodic orbit of `X_F` meeting `U` on a
level in `[c₀, b]`, where the part of that level inside `U` is closed in `M`, is either constant
with action `-φ(b)` or has action less than `l`.

The hypothesis on `l` holds as soon as `b T - φ(b) < l` for every period `T > 0` of a closed orbit
of `X_ρ` on these levels of `U` with `T ≤ μ`, where `μ` bounds `φ'` on `[c₀, b]`. This is the
outer half of the separation of the orbits of a step Hamiltonian, which rises steeply across the
collar of the boundary of a Liouville subdomain and then levels off. With
`TauCeti.SmoothTwoForm.IsNondegenerate.neg_pathIntegral_sub_integral_eq_or_gt_of_convexOn` for the
lower bend `[a, c₀]`, a threshold `l` with `-φ(b) < l < -φ(a)` that also satisfies the period
hypotheses of both bends separates the orbits meeting the levels in `[a, b]`: those on `[a, c₀]`
have action greater than `l`, and those on `[c₀, b]` have action less than `l`. -/
theorem neg_pathIntegral_sub_integral_eq_or_lt_of_concaveOn
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y)
    (hρZ : ∀ y ∈ U, mvfderiv I ρ y (Z y) = ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y)) {c₀ b l : ℝ} (hc₀b : c₀ < b)
    (hφc : ConcaveOn ℝ (Icc c₀ b) φ) (hφm : MonotoneOn φ (Icc c₀ b))
    (hper : ∀ c ∈ Icc c₀ b, 0 < deriv φ c → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField ρ) ∧ Periodic δ (deriv φ c) ∧
        ∀ t, δ t ∈ U ∧ ρ (δ t) = c) → b * deriv φ c - φ b < l)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (hγ1 : Periodic γ 1) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (hc : ρ (γ t₀) ∈ Icc c₀ b) :
    ((∀ t, γ t = γ t₀) ∧ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ b) ∨
      -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) < l := by
  refine (hω.neg_pathIntegral_sub_integral_eq_or_le_mul_deriv_sub_of_concaveOn hZ hU hρ hρZ hF hφ
    hγ ht₀ hK hc₀b hc hφc hφm).imp_right fun ⟨hd, hup⟩ ↦ ?_
  have hδ := (exists_periodic_hamiltonianVectorField_iff_of_eqOn_comp hU hρ hF (hφ _ ht₀) hd.ne').1
    ⟨γ, hγ, hγ1, hω.mem_and_apply_eq_of_isMIntegralCurve hU hρ hF hφ hγ ht₀ hK⟩
  exact hup.trans_lt (hper _ hc hd hδ)

end IsNondegenerate

end Step

end SmoothTwoForm

end TauCeti
