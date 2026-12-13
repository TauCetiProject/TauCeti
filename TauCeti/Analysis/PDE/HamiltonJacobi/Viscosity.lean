/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Viscosity solutions of the Hamilton–Jacobi equation `-∂ₜu + H(x, Dₓu) = 0`

For `φ` on `ℝ × E`, we use `timeFDeriv φ t x = Dφ(t, x)(1, 0)` and
`spatialFDeriv φ x t = Dφ(t, x) ∘ (v ↦ (0, v))` from `TauCeti.Analysis.Calculus.ParametricFDeriv`.
For a Hamiltonian `H : E → (E →L[ℝ] ℝ) → ℝ`, a set `Ω ⊆ ℝ × E` and `u : ℝ × E → ℝ`, the
function `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` when
`-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0` for every `C¹` function `φ` and every `z = (t, x) ∈ Ω` at which
`u - φ` has a local maximum relative to `Ω`. It is a viscosity supersolution when
`0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))` at local minima, and a viscosity solution when it is both. This is the
equation solved by the value function of a finite-horizon optimal control problem, which is given
at the final time.

No regularity of `u` is assumed in these definitions. For `u` of class `C¹` and `Ω` open they
reduce to the pointwise equation and inequalities: testing with `φ = u` gives one direction, and
at a local extremum of `u - φ` in an open set the derivatives of `u` and `φ` agree, which gives
the other.

## Main definitions

* `TauCeti.IsHamiltonJacobiViscositySubsolution`,
  `TauCeti.IsHamiltonJacobiViscositySupersolution` and
  `TauCeti.IsHamiltonJacobiViscositySolution`: viscosity sub-, super- and solutions of
  `-∂ₜu + H(x, Dₓu) = 0` on `Ω`.

## Main statements

* `TauCeti.IsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero` and its
  supersolution counterpart: a `C¹` viscosity subsolution (supersolution) is a classical one.
* `TauCeti.isHamiltonJacobiViscositySubsolution_of_differentiableOn` and its supersolution
  counterpart: on an open set, a function differentiable there that satisfies the inequality
  pointwise is a viscosity subsolution (supersolution).
* `TauCeti.isHamiltonJacobiViscositySolution_iff_of_contDiff`: on an open set, a `C¹` function is
  a viscosity solution exactly when it is a classical solution.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `69b65dd`, `PDE/Hyperbolic/HamiltonJacobi/Control/Viscosity.lean`,
Apache-2.0.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.2, p. 140, and §5.3.3, p. 141.
* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), 487–502.
* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, 2018, Definition 2.1.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local maximum relative to `Ω` at `z ∈ Ω`, `-∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySubsolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local maximum of `u - φ` relative to `Ω`. -/
  le_zero ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmax : IsLocalMaxOn (fun w ↦ u w - φ w) Ω z) :
    -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1) ≤ 0

/-- `u` is a viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is `C¹` and
`u - φ` has a local minimum relative to `Ω` at `z ∈ Ω`, `0 ≤ -∂ₜφ(z) + H(x, Dₓφ(z))`, where `x` is
the state coordinate of `z`. -/
structure IsHamiltonJacobiViscositySupersolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local minimum of `u - φ` relative to `Ω`. -/
  zero_le ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmin : IsLocalMinOn (fun w ↦ u w - φ w) Ω z) :
    0 ≤ -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1)

/-- A viscosity solution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is both a viscosity subsolution and a
viscosity supersolution. -/
structure IsHamiltonJacobiViscositySolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop
    extends IsHamiltonJacobiViscositySubsolution H Ω u,
      IsHamiltonJacobiViscositySupersolution H Ω u

section Properties

variable {H : E → (E →L[ℝ] ℝ) → ℝ} {Ω Ω' : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- A viscosity subsolution on `Ω` is one on every open subset of `Ω`. -/
theorem IsHamiltonJacobiViscositySubsolution.mono (h : IsHamiltonJacobiViscositySubsolution H Ω u)
    (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) : IsHamiltonJacobiViscositySubsolution H Ω' u :=
  ⟨fun _ hφ _ hz hmax ↦
    h.le_zero hφ (hΩ'Ω hz) ((hmax.isLocalMax (hΩ'.mem_nhds hz)).isLocalMaxOn Ω)⟩

/-- A viscosity supersolution on `Ω` is one on every open subset of `Ω`. -/
theorem IsHamiltonJacobiViscositySupersolution.mono
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) :
    IsHamiltonJacobiViscositySupersolution H Ω' u :=
  ⟨fun _ hφ _ hz hmin ↦
    h.zero_le hφ (hΩ'Ω hz) ((hmin.isLocalMin (hΩ'.mem_nhds hz)).isLocalMinOn Ω)⟩

/-- A viscosity solution on `Ω` is one on every open subset of `Ω`. -/
theorem IsHamiltonJacobiViscositySolution.mono (h : IsHamiltonJacobiViscositySolution H Ω u)
    (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) : IsHamiltonJacobiViscositySolution H Ω' u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      h.toIsHamiltonJacobiViscositySubsolution.mono hΩ' hΩ'Ω
    toIsHamiltonJacobiViscositySupersolution :=
      h.toIsHamiltonJacobiViscositySupersolution.mono hΩ' hΩ'Ω }

/-! ### Classical solutions -/

/-- A `C¹` viscosity subsolution satisfies `-∂ₜu + H(x, Dₓu) ≤ 0` at every point of `Ω`: test with
`φ = u`. -/
theorem IsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero
    (h : IsHamiltonJacobiViscositySubsolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0 :=
  h.le_zero hu hz (by simpa only [sub_self] using isLocalMaxOn_const)

/-- A `C¹` viscosity supersolution satisfies `0 ≤ -∂ₜu + H(x, Dₓu)` at every point of `Ω`: test
with `φ = u`. -/
theorem IsHamiltonJacobiViscositySupersolution.zero_le_neg_timeFDeriv_add
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) :=
  h.zero_le hu hz (by simpa only [sub_self] using isLocalMinOn_const)

/-- A `C¹` viscosity solution satisfies `-∂ₜu + H(x, Dₓu) = 0` at every point of `Ω`. -/
theorem IsHamiltonJacobiViscositySolution.neg_timeFDeriv_add_eq_zero
    (h : IsHamiltonJacobiViscositySolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0 :=
  le_antisymm (h.toIsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero hu hz)
    (h.toIsHamiltonJacobiViscositySupersolution.zero_le_neg_timeFDeriv_add hu hz)

/-- At a critical point of `u - φ`, for instance a local extremum, where `u` and `φ` are
differentiable, the left-hand sides of the equation for `u` and for `φ` agree. -/
private theorem neg_timeFDeriv_add_eq_of_fderiv_sub_eq_zero {φ : ℝ × E → ℝ} {z : ℝ × E}
    (hu : DifferentiableAt ℝ u z) (hφ : DifferentiableAt ℝ φ z)
    (h0 : fderiv ℝ (fun w ↦ u w - φ w) z = 0) :
    -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1) =
      -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) := by
  rw [fderiv_fun_sub hu hφ, sub_eq_zero] at h0
  rw [timeFDeriv_apply, timeFDeriv_apply, spatialFDeriv_def, spatialFDeriv_def, h0]

/-- On an open set `Ω`, a function differentiable on `Ω` with `-∂ₜu + H(x, Dₓu) ≤ 0` at every
point of `Ω` is a viscosity subsolution there. -/
theorem isHamiltonJacobiViscositySubsolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0) :
    IsHamiltonJacobiViscositySubsolution H Ω u :=
  ⟨fun _ hφ z hz hmax ↦ by
    rw [neg_timeFDeriv_add_eq_of_fderiv_sub_eq_zero (hu.differentiableAt (hΩ.mem_nhds hz))
      (hφ.differentiable one_ne_zero z) (hmax.isLocalMax (hΩ.mem_nhds hz)).fderiv_eq_zero]
    exact h z hz⟩

/-- On an open set `Ω`, a function differentiable on `Ω` with `0 ≤ -∂ₜu + H(x, Dₓu)` at every
point of `Ω` is a viscosity supersolution there. -/
theorem isHamiltonJacobiViscositySupersolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1)) :
    IsHamiltonJacobiViscositySupersolution H Ω u :=
  ⟨fun _ hφ z hz hmin ↦ by
    rw [neg_timeFDeriv_add_eq_of_fderiv_sub_eq_zero (hu.differentiableAt (hΩ.mem_nhds hz))
      (hφ.differentiable one_ne_zero z) (hmin.isLocalMin (hΩ.mem_nhds hz)).fderiv_eq_zero]
    exact h z hz⟩

/-- On an open set `Ω`, a function differentiable on `Ω` with `-∂ₜu + H(x, Dₓu) = 0` at every
point of `Ω` is a viscosity solution there. -/
theorem isHamiltonJacobiViscositySolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0) :
    IsHamiltonJacobiViscositySolution H Ω u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      isHamiltonJacobiViscositySubsolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).le
    toIsHamiltonJacobiViscositySupersolution :=
      isHamiltonJacobiViscositySupersolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).ge }

/-- On an open set, a `C¹` function is a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` exactly
when it is a classical one. -/
theorem isHamiltonJacobiViscositySubsolution_iff_of_contDiff (hΩ : IsOpen Ω)
    (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySubsolution H Ω u ↔
      ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0 :=
  ⟨fun h _ hz ↦ h.neg_timeFDeriv_add_le_zero hu hz,
    isHamiltonJacobiViscositySubsolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a `C¹` function is a viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` exactly
when it is a classical one. -/
theorem isHamiltonJacobiViscositySupersolution_iff_of_contDiff (hΩ : IsOpen Ω)
    (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySupersolution H Ω u ↔
      ∀ z ∈ Ω, 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) :=
  ⟨fun h _ hz ↦ h.zero_le_neg_timeFDeriv_add hu hz,
    isHamiltonJacobiViscositySupersolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a `C¹` function is a viscosity solution of `-∂ₜu + H(x, Dₓu) = 0` exactly when
it is a classical solution. -/
theorem isHamiltonJacobiViscositySolution_iff_of_contDiff (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySolution H Ω u ↔
      ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0 :=
  ⟨fun h _ hz ↦ h.neg_timeFDeriv_add_eq_zero hu hz,
    isHamiltonJacobiViscositySolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

end Properties

end TauCeti
