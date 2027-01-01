/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Space
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.CylinderSpace
import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.Exact

/-!
# Broken Floer trajectories as broken orbits of the translation flow

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, `(H, J)` Floer data and `Q ⊆ M`.
The Floer trajectories with values in `Q`, up to translation, are the orbits of the translation flow
on the space of Floer cylinders with values in `Q` (`TauCeti.SmoothTwoForm.floerCylinderFlow`). The
action of the loop at `s = 0` decreases strictly along the orbits that are not rest points. So the
broken Floer trajectories with values in `Q` are the broken orbits of this flow, recorded on levels
of the action (`Flow.brokenOrbitSpace`).

## Main definitions

* `TauCeti.SmoothTwoForm.floerBrokenCylinderSpace`: the space of broken Floer trajectories with
  values in `Q`, recorded on levels of the action.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exactLoopAction_floerCylinderFlow_lt`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace`: the action
  is a continuous strict Lyapunov function of the translation flow, for compact `Q`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the translations of the space of connecting trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9, on broken Floer trajectories.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M}

/-- **The space of broken Floer trajectories** with values in `Q` between two Floer cylinders `p`
and `q`, which are stationary if the space is not empty: the space of broken orbits of the
translation flow, recorded on the levels `c` of the action. -/
noncomputable abbrev floerBrokenCylinderSpace {ι : Type*} (ω : SmoothTwoForm I M)
    (α : SmoothForm I M ℝ 1) (H : ℝ → M → ℝ)
    (J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (c : ι → ℝ) (p q : floerCylinderSpace ω H J Q) :=
  Flow.brokenOrbitSpace (floerCylinderFlow ω H J Q)
    (fun u ↦ exactLoopAction α.val H fun t ↦ u.val (0, t)) c p q

/-- **The action decreases strictly along the translation flow on Floer cylinders**, away from its
rest points. -/
theorem IsNondegenerate.exactLoopAction_floerCylinderFlow_lt [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M] (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (u : floerCylinderSpace ω H J Q)
    (c : ℝ) (hc : 0 < c) (hu : floerCylinderFlow ω H J Q c u ≠ u) :
    exactLoopAction α.val H (fun t ↦ (floerCylinderFlow ω H J Q c u).val (0, t)) <
      exactLoopAction α.val H fun t ↦ u.val (0, t) := by
  have hns : ∃ s t, u.val (s, t) ≠ u.val (0, t) := by
    by_contra! hst
    exact hu (forall_floerCylinderFlow_eq_iff.2 hst c)
  simpa using (mem_floerCylinderSpace.1 u.property).1.strictAnti_exactLoopAction hω hα hH hJ hJt
    hns hc

/-- **The action is continuous on the space of Floer cylinders** with values in the compact set `Q`:
the action of the loop at `s = 0` depends continuously on the Floer cylinder. This is
`TauCeti.SmoothTwoForm.IsNondegenerate.continuousOn_exactLoopAction_floerCylinderSpace`, read on
the subspace. -/
theorem IsNondegenerate.continuous_exactLoopAction_floerCylinderSpace [FiniteDimensional ℝ E]
    [I.Boundaryless] [T2Space M] (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hQ : IsCompact Q) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) :
    Continuous fun u : floerCylinderSpace ω H J Q ↦ exactLoopAction α.val H fun t ↦ u.val (0, t) :=
  (hω.continuousOn_exactLoopAction_floerCylinderSpace hα hQ hH hJ hJt 0).domRestrict

end TauCeti.SmoothTwoForm
