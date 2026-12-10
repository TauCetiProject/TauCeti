/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Viscosity solutions of evolutionary Hamilton–Jacobi equations

Let `E` be a real normed space, the state space, and let `H : E → (E →L[ℝ] ℝ) → ℝ` be a
Hamiltonian, a function of a state `x` and a covector `p`. This file sets up the viscosity theory
of the first-order equation

`−∂ₜu + H(x, Dₓu) = 0`

for a function `u` of time and state on a set `Ω ⊆ ℝ × E`. This is the form in which the
Hamilton–Jacobi–Bellman equation of a finite-horizon optimal control problem is solved by its
value function, which in general is not differentiable; the sign convention matters, since the
value function solves this equation in the viscosity sense and, in general, not the equation
multiplied by `−1`.

Partial derivatives are read off the Fréchet derivative of a function on `ℝ × E`: the time
derivative is `∂ₜφ(z) = Dφ(z)(1, 0)` and the spatial derivative is the covector
`Dₓφ(z) = Dφ(z) ∘ (v ↦ (0, v))`.

Viscosity solutions are tested with functions `φ : ℝ × E → ℝ` of class `C¹` on the whole space,
at local extrema of `u − φ` relative to `Ω`:

* `u` is a **viscosity subsolution** on `Ω` if `−∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0` whenever `u − φ` has a
  local maximum relative to `Ω` at `z = (t, x) ∈ Ω`;
* `u` is a **viscosity supersolution** on `Ω` if `−∂ₜφ(z) + H(x, Dₓφ(z)) ≥ 0` whenever `u − φ` has
  a local minimum relative to `Ω` at `z = (t, x) ∈ Ω`;
* `u` is a **viscosity solution** if it is both.

No regularity of `u` is assumed in these definitions. For `u` of class `C¹` and `Ω` open they
reduce to the pointwise equation and inequalities: testing with `φ = u` gives one direction, and
at a local extremum of `u − φ` in an open set the derivatives of `u` and `φ` agree, which gives
the other.

## Main definitions

* `TauCeti.timeDeriv φ z` and `TauCeti.spaceDeriv φ z`: the partial derivatives in time and in
  state of a function `φ` on `ℝ × E`.
* `TauCeti.IsViscositySubsolution H Ω u`, `TauCeti.IsViscositySupersolution H Ω u` and
  `TauCeti.IsViscositySolution H Ω u`: viscosity sub-, super- and solutions of
  `−∂ₜu + H(x, Dₓu) = 0` on `Ω`.

## Main statements

* `TauCeti.fderiv_apply_eq_smul_timeDeriv_add_spaceDeriv`: the Fréchet derivative splits into its
  partial derivatives.
* `TauCeti.IsViscositySubsolution.neg_timeDeriv_add_nonpos` and its supersolution counterpart: a
  `C¹` viscosity subsolution (supersolution) is a classical one.
* `TauCeti.isViscositySubsolution_of_differentiableOn` and its supersolution counterpart: on an
  open set, a function differentiable there that satisfies the inequality pointwise is a viscosity
  subsolution (supersolution).
* `TauCeti.isViscositySolution_iff_of_contDiff`: on an open set, a `C¹` function is a viscosity
  solution exactly when it is a classical solution.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.2–§5.3.3.
* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), 487–502.
* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, 2018, Definition 2.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter
open scoped Topology

section PartialDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {φ ψ : ℝ × E → F} {φ' : ℝ × E →L[ℝ] F} {z : ℝ × E}

/-- The time derivative `∂ₜφ(z) = Dφ(z)(1, 0)` of a function `φ` on space-time `ℝ × E`, read off
its Fréchet derivative. It is `0` where `φ` is not differentiable. -/
def timeDeriv (φ : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ φ z (1, 0)

/-- The spatial derivative `Dₓφ(z) = Dφ(z) ∘ (v ↦ (0, v))` of a function `φ` on space-time
`ℝ × E`, a continuous linear map on the state space `E`, read off its Fréchet derivative. It is
`0` where `φ` is not differentiable. -/
def spaceDeriv (φ : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ E)

theorem timeDeriv_def (φ : ℝ × E → F) (z : ℝ × E) : timeDeriv φ z = fderiv ℝ φ z (1, 0) :=
  (rfl)

theorem spaceDeriv_def (φ : ℝ × E → F) (z : ℝ × E) :
    spaceDeriv φ z = (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (rfl)

theorem spaceDeriv_apply (φ : ℝ × E → F) (z : ℝ × E) (v : E) :
    spaceDeriv φ z v = fderiv ℝ φ z (0, v) :=
  (rfl)

/-- The Fréchet derivative of a function on `ℝ × E` in the direction `(s, v)` is
`s ∂ₜφ(z) + Dₓφ(z) v`. -/
theorem fderiv_apply_eq_smul_timeDeriv_add_spaceDeriv (φ : ℝ × E → F) (z v : ℝ × E) :
    fderiv ℝ φ z v = v.1 • timeDeriv φ z + spaceDeriv φ z v.2 := by
  have hv : v = v.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v.2) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, timeDeriv_def, spaceDeriv_apply]

theorem _root_.HasFDerivAt.timeDeriv (h : HasFDerivAt φ φ' z) : timeDeriv φ z = φ' (1, 0) := by
  rw [timeDeriv_def, h.fderiv]

theorem _root_.HasFDerivAt.spaceDeriv (h : HasFDerivAt φ φ' z) :
    spaceDeriv φ z = φ'.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  rw [spaceDeriv_def, h.fderiv]

theorem _root_.Filter.EventuallyEq.timeDeriv_eq (h : φ =ᶠ[𝓝 z] ψ) :
    timeDeriv φ z = timeDeriv ψ z := by
  rw [timeDeriv_def, timeDeriv_def, h.fderiv_eq]

theorem _root_.Filter.EventuallyEq.spaceDeriv_eq (h : φ =ᶠ[𝓝 z] ψ) :
    spaceDeriv φ z = spaceDeriv ψ z := by
  rw [spaceDeriv_def, spaceDeriv_def, h.fderiv_eq]

end PartialDeriv

section Viscosity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → (E →L[ℝ] ℝ) → ℝ}
  {Ω Ω' : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- `u` is a **viscosity subsolution** of `−∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is of class
`C¹` and `u − φ` has a local maximum relative to `Ω` at `z ∈ Ω`, the test function satisfies
`−∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0`, where `x = z.2` is the state coordinate of `z`. -/
structure IsViscositySubsolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The subsolution inequality `−∂ₜφ(z) + H(x, Dₓφ(z)) ≤ 0` for a `C¹` test function `φ`
  touching `u` from above at `z`. -/
  nonpos ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmax : IsLocalMaxOn (fun w ↦ u w - φ w) Ω z) :
    -timeDeriv φ z + H z.2 (spaceDeriv φ z) ≤ 0

/-- `u` is a **viscosity supersolution** of `−∂ₜu + H(x, Dₓu) = 0` on `Ω`: whenever `φ` is of
class `C¹` and `u − φ` has a local minimum relative to `Ω` at `z ∈ Ω`, the test function satisfies
`−∂ₜφ(z) + H(x, Dₓφ(z)) ≥ 0`, where `x = z.2` is the state coordinate of `z`. -/
structure IsViscositySupersolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The supersolution inequality `−∂ₜφ(z) + H(x, Dₓφ(z)) ≥ 0` for a `C¹` test function `φ`
  touching `u` from below at `z`. -/
  nonneg ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmin : IsLocalMinOn (fun w ↦ u w - φ w) Ω z) :
    0 ≤ -timeDeriv φ z + H z.2 (spaceDeriv φ z)

/-- `u` is a **viscosity solution** of `−∂ₜu + H(x, Dₓu) = 0` on `Ω`: it is both a viscosity
subsolution and a viscosity supersolution. -/
structure IsViscositySolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E)) (u : ℝ × E → ℝ) : Prop
    extends IsViscositySubsolution H Ω u, IsViscositySupersolution H Ω u

/-- A viscosity subsolution on `Ω` is one on every open subset of `Ω`. -/
theorem IsViscositySubsolution.mono (h : IsViscositySubsolution H Ω u) (hΩ' : IsOpen Ω')
    (hΩ'Ω : Ω' ⊆ Ω) : IsViscositySubsolution H Ω' u :=
  ⟨fun _ hφ _ hz hmax ↦
    h.nonpos hφ (hΩ'Ω hz) ((hmax.isLocalMax (hΩ'.mem_nhds hz)).isLocalMaxOn Ω)⟩

/-- A viscosity supersolution on `Ω` is one on every open subset of `Ω`. -/
theorem IsViscositySupersolution.mono (h : IsViscositySupersolution H Ω u) (hΩ' : IsOpen Ω')
    (hΩ'Ω : Ω' ⊆ Ω) : IsViscositySupersolution H Ω' u :=
  ⟨fun _ hφ _ hz hmin ↦
    h.nonneg hφ (hΩ'Ω hz) ((hmin.isLocalMin (hΩ'.mem_nhds hz)).isLocalMinOn Ω)⟩

/-- A viscosity solution on `Ω` is one on every open subset of `Ω`. -/
theorem IsViscositySolution.mono (h : IsViscositySolution H Ω u) (hΩ' : IsOpen Ω')
    (hΩ'Ω : Ω' ⊆ Ω) : IsViscositySolution H Ω' u :=
  { toIsViscositySubsolution := h.toIsViscositySubsolution.mono hΩ' hΩ'Ω
    toIsViscositySupersolution := h.toIsViscositySupersolution.mono hΩ' hΩ'Ω }

/-! ### Classical solutions -/

/-- A `C¹` viscosity subsolution satisfies `−∂ₜu + H(x, Dₓu) ≤ 0` at every point of `Ω`: test with
`φ = u`. -/
theorem IsViscositySubsolution.neg_timeDeriv_add_nonpos (h : IsViscositySubsolution H Ω u)
    (hu : ContDiff ℝ 1 u) {z : ℝ × E} (hz : z ∈ Ω) :
    -timeDeriv u z + H z.2 (spaceDeriv u z) ≤ 0 :=
  h.nonpos hu hz (by simpa only [sub_self] using isLocalMaxOn_const)

/-- A `C¹` viscosity supersolution satisfies `−∂ₜu + H(x, Dₓu) ≥ 0` at every point of `Ω`: test
with `φ = u`. -/
theorem IsViscositySupersolution.neg_timeDeriv_add_nonneg (h : IsViscositySupersolution H Ω u)
    (hu : ContDiff ℝ 1 u) {z : ℝ × E} (hz : z ∈ Ω) :
    0 ≤ -timeDeriv u z + H z.2 (spaceDeriv u z) :=
  h.nonneg hu hz (by simpa only [sub_self] using isLocalMinOn_const)

/-- A `C¹` viscosity solution satisfies `−∂ₜu + H(x, Dₓu) = 0` at every point of `Ω`. -/
theorem IsViscositySolution.neg_timeDeriv_add_eq_zero (h : IsViscositySolution H Ω u)
    (hu : ContDiff ℝ 1 u) {z : ℝ × E} (hz : z ∈ Ω) :
    -timeDeriv u z + H z.2 (spaceDeriv u z) = 0 :=
  le_antisymm (h.toIsViscositySubsolution.neg_timeDeriv_add_nonpos hu hz)
    (h.toIsViscositySupersolution.neg_timeDeriv_add_nonneg hu hz)

/-- At a local extremum of `u − φ` relative to an open set, where `u` and `φ` are differentiable,
the left-hand sides of the equation for `u` and for `φ` agree. -/
private theorem neg_timeDeriv_add_eq_of_isLocalExtrOn {φ : ℝ × E → ℝ} {z : ℝ × E}
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (hu : DifferentiableAt ℝ u z) (hφ : DifferentiableAt ℝ φ z)
    (hext : IsLocalExtrOn (fun w ↦ u w - φ w) Ω z) :
    -timeDeriv φ z + H z.2 (spaceDeriv φ z) = -timeDeriv u z + H z.2 (spaceDeriv u z) := by
  have h0 := (hext.isLocalExtr (hΩ.mem_nhds hz)).fderiv_eq_zero
  rw [fderiv_fun_sub hu hφ, sub_eq_zero] at h0
  rw [timeDeriv_def, timeDeriv_def, spaceDeriv_def, spaceDeriv_def, h0]

/-- On an open set `Ω`, a function differentiable on `Ω` with `−∂ₜu + H(x, Dₓu) ≤ 0` at every
point of `Ω` is a viscosity subsolution there. -/
theorem isViscositySubsolution_of_differentiableOn (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeDeriv u z + H z.2 (spaceDeriv u z) ≤ 0) : IsViscositySubsolution H Ω u :=
  ⟨fun _ hφ z hz hmax ↦ by
    rw [neg_timeDeriv_add_eq_of_isLocalExtrOn hΩ hz (hu.differentiableAt (hΩ.mem_nhds hz))
      (hφ.differentiable one_ne_zero z) (Or.inr hmax)]
    exact h z hz⟩

/-- On an open set `Ω`, a function differentiable on `Ω` with `−∂ₜu + H(x, Dₓu) ≥ 0` at every
point of `Ω` is a viscosity supersolution there. -/
theorem isViscositySupersolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω) (h : ∀ z ∈ Ω, 0 ≤ -timeDeriv u z + H z.2 (spaceDeriv u z)) :
    IsViscositySupersolution H Ω u :=
  ⟨fun _ hφ z hz hmin ↦ by
    rw [neg_timeDeriv_add_eq_of_isLocalExtrOn hΩ hz (hu.differentiableAt (hΩ.mem_nhds hz))
      (hφ.differentiable one_ne_zero z) (Or.inl hmin)]
    exact h z hz⟩

/-- On an open set `Ω`, a function differentiable on `Ω` with `−∂ₜu + H(x, Dₓu) = 0` at every
point of `Ω` is a viscosity solution there. -/
theorem isViscositySolution_of_differentiableOn (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeDeriv u z + H z.2 (spaceDeriv u z) = 0) : IsViscositySolution H Ω u :=
  { toIsViscositySubsolution :=
      isViscositySubsolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).le
    toIsViscositySupersolution :=
      isViscositySupersolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).ge }

/-- On an open set, a `C¹` function is a viscosity subsolution of `−∂ₜu + H(x, Dₓu) = 0` exactly
when it is a classical one. -/
theorem isViscositySubsolution_iff_of_contDiff (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) :
    IsViscositySubsolution H Ω u ↔ ∀ z ∈ Ω, -timeDeriv u z + H z.2 (spaceDeriv u z) ≤ 0 :=
  ⟨fun h _ hz ↦ h.neg_timeDeriv_add_nonpos hu hz,
    isViscositySubsolution_of_differentiableOn hΩ (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a `C¹` function is a viscosity supersolution of `−∂ₜu + H(x, Dₓu) = 0` exactly
when it is a classical one. -/
theorem isViscositySupersolution_iff_of_contDiff (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) :
    IsViscositySupersolution H Ω u ↔ ∀ z ∈ Ω, 0 ≤ -timeDeriv u z + H z.2 (spaceDeriv u z) :=
  ⟨fun h _ hz ↦ h.neg_timeDeriv_add_nonneg hu hz,
    isViscositySupersolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a `C¹` function is a viscosity solution of `−∂ₜu + H(x, Dₓu) = 0` exactly when
it is a classical solution. -/
theorem isViscositySolution_iff_of_contDiff (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) :
    IsViscositySolution H Ω u ↔ ∀ z ∈ Ω, -timeDeriv u z + H z.2 (spaceDeriv u z) = 0 :=
  ⟨fun h _ hz ↦ h.neg_timeDeriv_add_eq_zero hu hz,
    isViscositySolution_of_differentiableOn hΩ (hu.differentiable one_ne_zero).differentiableOn⟩

end Viscosity

end TauCeti
