/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.LocallyEquiconnected
import TauCeti.Topology.Homotopy.LocallyEquiconnected.Collapse
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Collapsing the contractible periodic solutions in the free loop space

Let `X` be a time-dependent vector field on a closed connected manifold `M` with finitely many
contractible `T`-periodic solutions, for instance because they are all nondegenerate
(`TauCeti.finite_contractiblePeriodicSolutions`). Read on the circle `ℝ ⧸ Tℤ`, these solutions are
finitely many points of the free loop space `C(AddCircle T, M)`, in the path component of the
constant loops. For every `x₀ ∈ M`, some self-map `θ` of the free loop space, homotopic to the
identity relative to the constant loop at `x₀`, sends all of them to this constant loop
(`Set.Finite.exists_homotopicRel_id_apply_eq_const_of_mem_contractiblePeriodicSolutions`).

In Floer homology with differential graded coefficients, a trajectory between two contractible
periodic orbits is a path in the free loop space between their loops, and its image under `θ` is a
loop at the constant loop. This is how the spaces of Floer trajectories are evaluated into the
based loop space of the free loop space. In the construction of Barraud and Cornea, `θ` is the
collapse of an embedded tree through the orbits, followed by a homotopy inverse of the collapse.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ} [Fact (0 < T)]

/-- **Collapsing the contractible periodic solutions to a constant loop.** Let `X` be a
time-dependent vector field on a closed connected manifold `M` with finitely many contractible
`T`-periodic solutions, and `x₀ ∈ M`. Then some self-map `θ` of the free loop space
`C(AddCircle T, M)`, homotopic to the identity relative to the constant loop at `x₀`, sends the
loop of every contractible `T`-periodic solution to this constant loop. -/
theorem _root_.Set.Finite.exists_homotopicRel_id_apply_eq_const_of_mem_contractiblePeriodicSolutions
    (h : (contractiblePeriodicSolutions X T).Finite) (x₀ : M) :
    ∃ θ : C(C(AddCircle T, M), C(AddCircle T, M)),
      θ.HomotopicRel (ContinuousMap.id _) {ContinuousMap.const _ x₀} ∧
        ∀ g : C(AddCircle T, M), (fun t : ℝ ↦ g t) ∈ contractiblePeriodicSolutions X T →
          θ g = ContinuousMap.const _ x₀ := by
  have : Nonempty M := ⟨x₀⟩
  have : FiniteDimensional ℝ E := .of_locallyCompact_manifold M I
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have : LocallyEquiconnectedSpace M := Manifold.locallyEquiconnectedSpace I M
  -- A loop is determined by its values at the points of `ℝ`.
  have hinj : Function.Injective fun (g : C(AddCircle T, M)) (t : ℝ) ↦ g t :=
    fun _ _ hg ↦ AddCircle.continuousMap_ext_coe (congrFun hg)
  refine (h.preimage hinj.injOn).exists_homotopicRel_id_apply_eq_const_of_nullhomotopic
    (fun g hg ↦ ?_) x₀
  obtain ⟨g', hg', hgg'⟩ := (mem_contractiblePeriodicSolutions.1 hg).2
  rwa [← AddCircle.continuousMap_ext_coe hgg']

end TauCeti
