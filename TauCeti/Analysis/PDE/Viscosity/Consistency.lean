/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Consistency of viscosity solutions with classical solutions

A function `u` that is `C¹` at a point `x` of `Ω` is its own test function there, so a viscosity
subsolution of `F(x, u, Du) = 0` satisfies `F(x, u(x), Du(x)) ≤ 0` at `x`. Conversely, if `u` is
differentiable at `x₀` and `u - φ` has a local maximum at `x₀` for a function `φ` differentiable at
`x₀`, then `Dφ(x₀) = Du(x₀)`, so a function differentiable in `Ω` satisfying `F(x, u, Du) ≤ 0`
pointwise is a viscosity subsolution. In particular a function that is `C¹` at every point of
`Ω` is a viscosity solution exactly when `F(x, u, Du) = 0` pointwise in `Ω` (Evans, §10.1.2).

On a finite-dimensional space the differential form improves the first statement: a viscosity
subsolution satisfies `F(x, u(x), Du(x)) ≤ 0` at every point of `Ω` where `u` is merely
differentiable, since `Du(x) ∈ D⁺u(x)` there. By Rademacher's theorem, a viscosity solution that
is locally Lipschitz on an open set `Ω` therefore satisfies the equation almost everywhere in `Ω`.

## Main statements

* `TauCeti.isViscositySolution_iff_forall_eq_zero`, with its sub- and supersolution counterparts:
  a function `C¹` at every point of `Ω` is a viscosity solution exactly when it solves the
  equation pointwise in `Ω`;
* `TauCeti.isViscositySubsolution_of_forall_le_zero` and
  `TauCeti.isViscositySupersolution_of_forall_zero_le`: a function differentiable in `Ω` that is
  a pointwise sub- or supersolution is a viscosity one;
* `TauCeti.IsViscositySolution.eq_zero_of_differentiableAt`, with its sub- and supersolution
  counterparts: on a finite-dimensional space a viscosity solution satisfies the equation at
  every point of differentiability in `Ω`;
* `TauCeti.IsViscositySolution.ae_eq_zero`, with its sub- and supersolution counterparts: a
  locally Lipschitz viscosity solution satisfies the equation almost everywhere in an open `Ω`.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit `69b65dd`, Apache-2.0):
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Consistency.lean`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.2, Theorem 1 and
  Lemma.
-/

public section

namespace TauCeti

open Filter Set MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω : Set V} {u : V → ℝ} {x : V}

/-! ### Functions of class `C¹` -/

/-- A viscosity subsolution satisfies `F(x, u(x), Du(x)) ≤ 0` at every point `x ∈ Ω` at which `u`
is `C¹`, with `u` itself as the test function. -/
theorem IsViscositySubsolution.le_zero_of_contDiffAt (h : IsViscositySubsolution F Ω u)
    (hx : x ∈ Ω) (hu : ContDiffAt ℝ 1 u x) : F x (u x) (fderiv ℝ u x) ≤ 0 :=
  h.le_zero hx hu (isLocalMax_const.congr (.of_forall fun y ↦ (sub_self (u y)).symm))

/-- A viscosity supersolution satisfies `0 ≤ F(x, u(x), Du(x))` at every point `x ∈ Ω` at which
`u` is `C¹`, with `u` itself as the test function. -/
theorem IsViscositySupersolution.zero_le_of_contDiffAt (h : IsViscositySupersolution F Ω u)
    (hx : x ∈ Ω) (hu : ContDiffAt ℝ 1 u x) : 0 ≤ F x (u x) (fderiv ℝ u x) :=
  h.zero_le hx hu (isLocalMin_const.congr (.of_forall fun y ↦ (sub_self (u y)).symm))

/-- A viscosity solution satisfies `F(x, u(x), Du(x)) = 0` at every point `x ∈ Ω` at which `u` is
`C¹`. -/
theorem IsViscositySolution.eq_zero_of_contDiffAt (h : IsViscositySolution F Ω u) (hx : x ∈ Ω)
    (hu : ContDiffAt ℝ 1 u x) : F x (u x) (fderiv ℝ u x) = 0 :=
  le_antisymm (h.le_zero_of_contDiffAt hx hu) (h.zero_le_of_contDiffAt hx hu)

/-- A function differentiable at every point of `Ω` with `F(x, u(x), Du(x)) ≤ 0` in `Ω` is a
viscosity subsolution: a test function touching `u` from above at `x₀` has derivative `Du(x₀)`
there. -/
theorem isViscositySubsolution_of_forall_le_zero (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (h : ∀ x ∈ Ω, F x (u x) (fderiv ℝ u x) ≤ 0) : IsViscositySubsolution F Ω u := by
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hp := hmax.mem_frechetSuperdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt
  rw [(hu x₀ hx₀).frechetSuperdifferential_eq, mem_singleton_iff] at hp
  exact hp ▸ h x₀ hx₀

/-- A function differentiable at every point of `Ω` with `0 ≤ F(x, u(x), Du(x))` in `Ω` is a
viscosity supersolution: a test function touching `u` from below at `x₀` has derivative `Du(x₀)`
there. -/
theorem isViscositySupersolution_of_forall_zero_le (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (h : ∀ x ∈ Ω, 0 ≤ F x (u x) (fderiv ℝ u x)) : IsViscositySupersolution F Ω u := by
  refine ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  have hp := hmin.mem_frechetSubdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt
  rw [(hu x₀ hx₀).frechetSubdifferential_eq, mem_singleton_iff] at hp
  exact hp ▸ h x₀ hx₀

/-- **Consistency** (Evans, §10.1.2): a function `C¹` at every point of `Ω` is a
viscosity subsolution of `F = 0` in `Ω` exactly when `F(x, u(x), Du(x)) ≤ 0` for every `x ∈ Ω`. -/
theorem isViscositySubsolution_iff_forall_le_zero (hu : ∀ x ∈ Ω, ContDiffAt ℝ 1 u x) :
    IsViscositySubsolution F Ω u ↔ ∀ x ∈ Ω, F x (u x) (fderiv ℝ u x) ≤ 0 :=
  ⟨fun h x hx ↦ h.le_zero_of_contDiffAt hx (hu x hx), isViscositySubsolution_of_forall_le_zero
    fun x hx ↦ (hu x hx).differentiableAt one_ne_zero⟩

/-- **Consistency** (Evans, §10.1.2): a function `C¹` at every point of `Ω` is a
viscosity supersolution of `F = 0` in `Ω` exactly when `0 ≤ F(x, u(x), Du(x))` for every
`x ∈ Ω`. -/
theorem isViscositySupersolution_iff_forall_zero_le (hu : ∀ x ∈ Ω, ContDiffAt ℝ 1 u x) :
    IsViscositySupersolution F Ω u ↔ ∀ x ∈ Ω, 0 ≤ F x (u x) (fderiv ℝ u x) :=
  ⟨fun h x hx ↦ h.zero_le_of_contDiffAt hx (hu x hx), isViscositySupersolution_of_forall_zero_le
    fun x hx ↦ (hu x hx).differentiableAt one_ne_zero⟩

/-- **Consistency** (Evans, §10.1.2): a function `C¹` at every point of `Ω` is a
viscosity solution of `F = 0` in `Ω` exactly when `F(x, u(x), Du(x)) = 0` for every `x ∈ Ω`. -/
theorem isViscositySolution_iff_forall_eq_zero (hu : ∀ x ∈ Ω, ContDiffAt ℝ 1 u x) :
    IsViscositySolution F Ω u ↔ ∀ x ∈ Ω, F x (u x) (fderiv ℝ u x) = 0 :=
  ⟨fun h x hx ↦ h.eq_zero_of_contDiffAt hx (hu x hx), fun h ↦
    ⟨(isViscositySubsolution_iff_forall_le_zero hu).2 fun x hx ↦ (h x hx).le,
      (isViscositySupersolution_iff_forall_zero_le hu).2 fun x hx ↦ (h x hx).ge⟩⟩

/-! ### Points of differentiability -/

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- On a finite-dimensional space, a viscosity subsolution satisfies `F(x, u(x), Du(x)) ≤ 0` at
every point `x ∈ Ω` at which `u` is differentiable. -/
theorem IsViscositySubsolution.le_zero_of_differentiableAt (h : IsViscositySubsolution F Ω u)
    (hx : x ∈ Ω) (hu : DifferentiableAt ℝ u x) : F x (u x) (fderiv ℝ u x) ≤ 0 :=
  (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).1 h x hx _
    hu.hasFDerivAt.mem_frechetSuperdifferential

/-- On a finite-dimensional space, a viscosity supersolution satisfies `0 ≤ F(x, u(x), Du(x))` at
every point `x ∈ Ω` at which `u` is differentiable. -/
theorem IsViscositySupersolution.zero_le_of_differentiableAt (h : IsViscositySupersolution F Ω u)
    (hx : x ∈ Ω) (hu : DifferentiableAt ℝ u x) : 0 ≤ F x (u x) (fderiv ℝ u x) :=
  (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).1 h x hx _
    hu.hasFDerivAt.mem_frechetSubdifferential

/-- On a finite-dimensional space, a viscosity solution satisfies `F(x, u(x), Du(x)) = 0` at every
point `x ∈ Ω` at which `u` is differentiable (Evans, §10.1.2, Theorem 1). -/
theorem IsViscositySolution.eq_zero_of_differentiableAt (h : IsViscositySolution F Ω u)
    (hx : x ∈ Ω) (hu : DifferentiableAt ℝ u x) : F x (u x) (fderiv ℝ u x) = 0 :=
  le_antisymm (h.le_zero_of_differentiableAt hx hu) (h.zero_le_of_differentiableAt hx hu)

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- A viscosity subsolution in an open set `Ω` that is locally Lipschitz on `Ω` satisfies
`F(x, u(x), Du(x)) ≤ 0` at almost every point of `Ω`. -/
theorem IsViscositySubsolution.ae_le_zero (h : IsViscositySubsolution F Ω u) (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) : ∀ᵐ x ∂μ, x ∈ Ω → F x (u x) (fderiv ℝ u x) ≤ 0 := by
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := μ) hΩ] with x hx hxΩ
  exact h.le_zero_of_differentiableAt hxΩ (hx hxΩ)

/-- A viscosity supersolution in an open set `Ω` that is locally Lipschitz on `Ω` satisfies
`0 ≤ F(x, u(x), Du(x))` at almost every point of `Ω`. -/
theorem IsViscositySupersolution.ae_zero_le (h : IsViscositySupersolution F Ω u) (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) : ∀ᵐ x ∂μ, x ∈ Ω → 0 ≤ F x (u x) (fderiv ℝ u x) := by
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := μ) hΩ] with x hx hxΩ
  exact h.zero_le_of_differentiableAt hxΩ (hx hxΩ)

/-- A viscosity solution in an open set `Ω` that is locally Lipschitz on `Ω` satisfies
`F(x, u(x), Du(x)) = 0` at almost every point of `Ω` (Evans, §10.1.2). -/
theorem IsViscositySolution.ae_eq_zero (h : IsViscositySolution F Ω u) (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) : ∀ᵐ x ∂μ, x ∈ Ω → F x (u x) (fderiv ℝ u x) = 0 := by
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := μ) hΩ] with x hx hxΩ
  exact h.eq_zero_of_differentiableAt hxΩ (hx hxΩ)

end FiniteDimensional

end TauCeti
