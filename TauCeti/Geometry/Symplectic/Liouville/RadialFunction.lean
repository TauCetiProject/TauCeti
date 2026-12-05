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

The versions of these results for the radial coordinate of the cylindrical end of a completion are
in `TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian` and
`TauCeti.Geometry.Symplectic.Liouville.OrbitAction`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for a radial function `ρ` on `U`:

* `apply_hamiltonianVectorField_of_eventuallyEq_comp`: `α(X_F) = -ρ φ'(ρ)` where `F = φ ∘ ρ`.
* `mem_and_apply_eq_of_isMIntegralCurve`: the orbits of `X_F` stay on the levels of `ρ` in `U`.
* `neg_pathIntegral_sub_integral_of_isMIntegralCurve`,
  `contractibleLoopAction_of_isMIntegralCurve`: the action of an orbit on the level `c` is
  `c φ'(c) - φ(c)`.
* `mul_deriv_sub_le_neg_pathIntegral_sub_integral`,
  `neg_pathIntegral_sub_integral_le_mul_deriv_sub`: bounds on the action from convexity and from
  concavity of `φ`.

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

/-- **Orbits of radial Hamiltonians stay on the levels.** Let `F` agree with `φ ∘ ρ` on an open
set `U`, where `ρ` is differentiable on `U` and `φ` is differentiable on `ρ(U)`. If an integral
curve `γ` of `X_F` meets `U` at time `t₀`, and the part `{y ∈ U | ρ y = ρ (γ t₀)}` of its level
inside `U` is closed in `M`, then `γ` stays in `U` on that level for all time. -/
theorem mem_and_apply_eq_of_isMIntegralCurve (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hρ : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) ρ y) (hF : EqOn F (φ ∘ ρ) U)
    (hφ : ∀ y ∈ U, DifferentiableAt ℝ φ (ρ y))
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (ht₀ : γ t₀ ∈ U)
    (hK : IsClosed {y | y ∈ U ∧ ρ y = ρ (γ t₀)}) (t : ℝ) :
    γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀) := by
  -- The set of times at which `γ` is on the level inside `U` is clopen and nonempty.
  set S := {t | γ t ∈ U ∧ ρ (γ t) = ρ (γ t₀)}
  have hclosed : IsClosed S := hK.preimage hγ.continuous
  have hopen : IsOpen S := by
    refine Metric.isOpen_iff.2 fun u hu ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγ.continuous) u hu.1
    refine ⟨ε, hε, fun v hv ↦ ⟨hball hv, ?_⟩⟩
    -- On the ball `γ` stays in `U`, where `dρ(X_F) = φ'(ρ) dρ(X_ρ) = 0`.
    have heq := (hγ.isMIntegralCurveOn (Metric.ball u ε)).apply_eq_of_mvfderiv_apply_eq_zero
      (convex_ball u ε).isPreconnected (fun w hw ↦ hρ _ (hball hw))
      (fun w hw ↦ by
        rw [(hF.eventuallyEq_of_mem (hU.mem_nhds (hball hw))).hamiltonianVectorField_eq,
          SmoothTwoForm.hamiltonianVectorField_comp (hφ _ (hball hw)) (hρ _ (hball hw)),
          map_smul,
          (hω.isHamiltonianVectorField_hamiltonianVectorField _).mvfderiv_apply_self, smul_zero])
      (Metric.mem_ball_self hε) hv
    exact heq.trans hu.2
  have hS := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (Nonempty.ne_empty ⟨t₀, ht₀, rfl⟩)
  exact eq_univ_iff_forall.1 hS t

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
  rw [← hα, contractibleLoopAction_mextDeriv (α.isSmoothForm.of_le (by simp)) _ hu]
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

end SmoothTwoForm

end TauCeti
