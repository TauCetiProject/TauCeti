/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.PDE.Viscosity.Basic
import TauCeti.Analysis.PDE.Viscosity.Consistency
import TauCeti.Topology.Order.LocalExtr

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

No regularity of `u` is assumed in these definitions. On an open set, a viscosity subsolution
(supersolution) of the general first-order equation `F(z, u, Du) = 0` of
`TauCeti.Analysis.PDE.Viscosity.Basic`, with `F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))`,
is one of `-∂ₜu + H(x, Dₓu) = 0`; on a finite-dimensional space the converse holds on every set,
so the viscosity inequalities extend to test functions that are only `C¹` near the point, as
doubling-of-variables arguments need. For `u` of class `C¹` and `Ω` open the definitions reduce to
the pointwise equation and inequalities: testing with `φ = u` gives one direction, and the other
is the consistency of the general predicates (`TauCeti.Analysis.PDE.Viscosity.Consistency`)
transported along this bridge.

## Main definitions

* `TauCeti.IsHamiltonJacobiViscositySubsolution`,
  `TauCeti.IsHamiltonJacobiViscositySupersolution` and
  `TauCeti.IsHamiltonJacobiViscositySolution`: viscosity sub-, super- and solutions of
  `-∂ₜu + H(x, Dₓu) = 0` on `Ω`.

## Main statements

* `TauCeti.IsViscositySubsolution.isHamiltonJacobiViscositySubsolution` and its supersolution and
  solution counterparts: on an open set, a viscosity sub- (super-) solution of the general
  first-order equation with the evolution operator is one of `-∂ₜu + H(x, Dₓu) = 0`.
* `TauCeti.IsHamiltonJacobiViscositySubsolution.isViscositySubsolution` and its supersolution and
  solution counterparts: on a finite-dimensional space, the converse, on any set.
* `TauCeti.IsHamiltonJacobiViscositySolution.congr` and its sub- and supersolution counterparts:
  the predicates only depend on the values of `u` on `Ω`.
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

/-- Being a viscosity subsolution on `Ω` only depends on the values of `u` on `Ω`. -/
theorem IsHamiltonJacobiViscositySubsolution.congr
    (h : IsHamiltonJacobiViscositySubsolution H Ω u) {v : ℝ × E → ℝ} (huv : Set.EqOn u v Ω) :
    IsHamiltonJacobiViscositySubsolution H Ω v :=
  ⟨fun _ hφ _ hz hmax ↦ h.le_zero hφ hz
    (hmax.congr (eventuallyEq_nhdsWithin_of_eqOn fun w hw ↦ by simp [huv hw]) hz)⟩

/-- Being a viscosity supersolution on `Ω` only depends on the values of `u` on `Ω`. -/
theorem IsHamiltonJacobiViscositySupersolution.congr
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) {v : ℝ × E → ℝ} (huv : Set.EqOn u v Ω) :
    IsHamiltonJacobiViscositySupersolution H Ω v :=
  ⟨fun _ hφ _ hz hmin ↦ h.zero_le hφ hz
    (hmin.congr (eventuallyEq_nhdsWithin_of_eqOn fun w hw ↦ by simp [huv hw]) hz)⟩

/-- Being a viscosity solution on `Ω` only depends on the values of `u` on `Ω`. -/
theorem IsHamiltonJacobiViscositySolution.congr (h : IsHamiltonJacobiViscositySolution H Ω u)
    {v : ℝ × E → ℝ} (huv : Set.EqOn u v Ω) : IsHamiltonJacobiViscositySolution H Ω v :=
  { toIsHamiltonJacobiViscositySubsolution :=
      h.toIsHamiltonJacobiViscositySubsolution.congr huv
    toIsHamiltonJacobiViscositySupersolution :=
      h.toIsHamiltonJacobiViscositySupersolution.congr huv }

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

/-- On an open set `Ω`, a viscosity subsolution of the general first-order equation
`F(z, u, Du) = 0` with `F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` is a viscosity
subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`. -/
theorem IsViscositySubsolution.isHamiltonJacobiViscositySubsolution (hΩ : IsOpen Ω)
    (h : IsViscositySubsolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySubsolution H Ω u :=
  ⟨fun _ hφ _ hz hmax ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.le_zero hz hφ.contDiffAt (hmax.isLocalMax (hΩ.mem_nhds hz))⟩

/-- On an open set `Ω`, a viscosity supersolution of the general first-order equation
`F(z, u, Du) = 0` with `F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` is a viscosity
supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`. -/
theorem IsViscositySupersolution.isHamiltonJacobiViscositySupersolution (hΩ : IsOpen Ω)
    (h : IsViscositySupersolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySupersolution H Ω u :=
  ⟨fun _ hφ _ hz hmin ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.zero_le hz hφ.contDiffAt (hmin.isLocalMin (hΩ.mem_nhds hz))⟩

/-- On an open set `Ω`, a viscosity solution of the general first-order equation
`F(z, u, Du) = 0` with `F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` is a viscosity solution
of `-∂ₜu + H(x, Dₓu) = 0` on `Ω`. -/
theorem IsViscositySolution.isHamiltonJacobiViscositySolution (hΩ : IsOpen Ω)
    (h : IsViscositySolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySolution H Ω u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      h.toIsViscositySubsolution.isHamiltonJacobiViscositySubsolution hΩ
    toIsHamiltonJacobiViscositySupersolution :=
      h.toIsViscositySupersolution.isHamiltonJacobiViscositySupersolution hΩ }

/-- On a finite-dimensional space, a viscosity subsolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is a
viscosity subsolution of the general first-order equation `F(z, u, Du) = 0` with
`F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` on `Ω`: the viscosity inequality also holds for
test functions that are only `C¹` near the point. -/
theorem IsHamiltonJacobiViscositySubsolution.isViscositySubsolution [FiniteDimensional ℝ E]
    (h : IsHamiltonJacobiViscositySubsolution H Ω u) :
    IsViscositySubsolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u :=
  isViscositySubsolution_iff_forall_contDiff.2 fun _ hz _ hφ hφu hlt ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.le_zero hφ hz ((isLocalMax_sub_of_eventually_lt hφu hlt).isLocalMaxOn Ω)

/-- On a finite-dimensional space, a viscosity supersolution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is a
viscosity supersolution of the general first-order equation `F(z, u, Du) = 0` with
`F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` on `Ω`: the viscosity inequality also holds for
test functions that are only `C¹` near the point. -/
theorem IsHamiltonJacobiViscositySupersolution.isViscositySupersolution [FiniteDimensional ℝ E]
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) :
    IsViscositySupersolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u :=
  isViscositySupersolution_iff_forall_contDiff.2 fun _ hz _ hφ hφu hlt ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.zero_le hφ hz ((isLocalMin_sub_of_eventually_lt hφu hlt).isLocalMinOn Ω)

/-- On a finite-dimensional space, a viscosity solution of `-∂ₜu + H(x, Dₓu) = 0` on `Ω` is a
viscosity solution of the general first-order equation `F(z, u, Du) = 0` with
`F(z, r, p) = -p(1, 0) + H(x, p ∘ (v ↦ (0, v)))` on `Ω`. -/
theorem IsHamiltonJacobiViscositySolution.isViscositySolution [FiniteDimensional ℝ E]
    (h : IsHamiltonJacobiViscositySolution H Ω u) :
    IsViscositySolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u :=
  { toIsViscositySubsolution := h.toIsHamiltonJacobiViscositySubsolution.isViscositySubsolution
    toIsViscositySupersolution :=
      h.toIsHamiltonJacobiViscositySupersolution.isViscositySupersolution }

/-- On an open set `Ω`, a function differentiable on `Ω` with `-∂ₜu + H(x, Dₓu) ≤ 0` at every
point of `Ω` is a viscosity subsolution there. -/
theorem isHamiltonJacobiViscositySubsolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0) :
    IsHamiltonJacobiViscositySubsolution H Ω u :=
  IsViscositySubsolution.isHamiltonJacobiViscositySubsolution hΩ <|
    isViscositySubsolution_of_forall_le_zero (fun z hz ↦ hu.differentiableAt (hΩ.mem_nhds hz))
      (by simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using h)

/-- On an open set `Ω`, a function differentiable on `Ω` with `0 ≤ -∂ₜu + H(x, Dₓu)` at every
point of `Ω` is a viscosity supersolution there. -/
theorem isHamiltonJacobiViscositySupersolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1)) :
    IsHamiltonJacobiViscositySupersolution H Ω u :=
  IsViscositySupersolution.isHamiltonJacobiViscositySupersolution hΩ <|
    isViscositySupersolution_of_forall_zero_le (fun z hz ↦ hu.differentiableAt (hΩ.mem_nhds hz))
      (by simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using h)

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
