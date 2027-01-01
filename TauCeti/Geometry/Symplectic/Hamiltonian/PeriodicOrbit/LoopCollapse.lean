/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Geometry.Manifold.Flow.Periodic.LoopCollapse

/-!
# Collapsing the generators of the contractible Floer complex

Let `σ` be a nondegenerate two-form on a closed connected manifold `M` and `H` a time-dependent
Hamiltonian all of whose contractible 1-periodic orbits are nondegenerate. These orbits generate
the Floer complex of the contractible sector. For every `x₀ ∈ M`, some self-map `θ` of the free loop
space `C(AddCircle 1, M)`, homotopic to the identity relative to the constant loop at `x₀`, sends
the loops of all these orbits to this constant loop
(`IsNondegenerate.exists_homotopicRel_id_apply_eq_const_of_mem_contractiblePeriodicSolutions` in the
namespace `TauCeti.SmoothTwoForm`).

The map `θ` turns paths in the free loop space between two orbits, such as Floer trajectories, into
loops at the constant loop, in the form which `TauCeti.mooreLoopEvaluation` takes. Any two choices
of `θ` are homotopic, since both are homotopic to the identity.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}

/-- **Collapsing the contractible 1-periodic orbits of a Hamiltonian to a constant loop.** Let `σ`
be a nondegenerate two-form on a closed connected manifold `M`, `H` a jointly `C²` time-dependent
Hamiltonian all of whose contractible 1-periodic orbits are nondegenerate, and `x₀ ∈ M`. Then some
self-map `θ` of the free loop space `C(AddCircle 1, M)`, homotopic to the identity relative to the
constant loop at `x₀`, sends the loop of every contractible 1-periodic orbit of `H` to this constant
loop. -/
theorem exists_homotopicRel_id_apply_eq_const_of_mem_contractiblePeriodicSolutions
    (h : σ.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry H))
    (hnd : ∀ γ ∈ contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1)
        (γ 0)) (x₀ : M) :
    ∃ θ : C(C(AddCircle (1 : ℝ), M), C(AddCircle (1 : ℝ), M)),
      θ.HomotopicRel (ContinuousMap.id _) {ContinuousMap.const _ x₀} ∧
        ∀ g : C(AddCircle (1 : ℝ), M),
          (fun t : ℝ ↦ g t) ∈ contractiblePeriodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (H t)) 1 →
          θ g = ContinuousMap.const _ x₀ :=
  (h.finite_contractiblePeriodicSolutions_hamiltonianVectorField hH
    hnd).exists_homotopicRel_id_apply_eq_const_of_mem_contractiblePeriodicSolutions x₀

end TauCeti.SmoothTwoForm.IsNondegenerate
