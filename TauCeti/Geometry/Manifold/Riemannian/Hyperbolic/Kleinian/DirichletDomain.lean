/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Covolume
public import TauCeti.MeasureTheory.Group.DirichletDomain.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Equidistant
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Dirichlet domains of Kleinian groups

Let `Γ ≤ PSL(2, ℂ)` be a discrete subgroup and let `p₀` be a point of hyperbolic three-space
`ℍ³ = UpperHalfSpace ℂ` with trivial stabilizer in `Γ`. The Dirichlet domain
`TauCeti.dirichletDomain Γ p₀` is the set of points of `ℍ³` at least as close to `p₀` as to every
point `g • p₀` of its orbit. It is a measurable fundamental domain for the action of `Γ` on `ℍ³`
with its hyperbolic volume.

This is the generic theorem `TauCeti.isFundamentalDomain_dirichletDomain` for this action. The
action is isometric, `ℍ³` is a proper metric space, a discrete subgroup acts properly
discontinuously (`TauCeti.UpperHalfSpace.properlyDiscontinuousSMul_of_discrete`), and the
equidistant set of two distinct points is null
(`TauCeti.UpperHalfSpace.volume_setOfPred_dist_eq_dist`). Points with trivial stabilizer exist
(`TauCeti.UpperHalfSpace.freeLocus_nonempty`), so every discrete subgroup has a Dirichlet
fundamental domain.

The file follows its `PSL(2, ℝ)` counterpart for Fuchsian groups,
`TauCeti/Analysis/Complex/Fuchsian/DirichletDomain/Basic.lean`.

## Main statements

* `Subgroup.isFundamentalDomain_dirichletDomain_kleinian`: the Dirichlet domain of a
  discrete subgroup at a point with trivial stabilizer is a fundamental domain.
* `Subgroup.exists_isFundamentalDomain_dirichletDomain_kleinian`: every discrete subgroup of
  `PSL(2, ℂ)` has a Dirichlet domain that is a fundamental domain.

## References

* Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, for fundamental polyhedra and
  Dirichlet domains.
-/

public section

open MeasureTheory MulAction TauCeti

open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

variable (Γ : Subgroup PSL(2, ℂ)) [DiscreteTopology Γ]

/-- **Dirichlet domains of Kleinian groups are fundamental domains.** For a discrete subgroup
`Γ ≤ PSL(2, ℂ)`, the Dirichlet domain centred at a point of `ℍ³` with trivial stabilizer is a
measurable fundamental domain for the action of `Γ` on `ℍ³`. -/
theorem _root_.Subgroup.isFundamentalDomain_dirichletDomain_kleinian {p₀ : UpperHalfSpace ℂ}
    (hp₀ : p₀ ∈ (freeLocus Γ (UpperHalfSpace ℂ) : Set (UpperHalfSpace ℂ))) :
    IsFundamentalDomain Γ (dirichletDomain Γ p₀) volume :=
  TauCeti.isFundamentalDomain_dirichletDomain volume ((mem_freeLocus Γ _).mp hp₀)
    fun _ _ ↦ volume_setOfPred_dist_eq_dist

/-- Every discrete subgroup of `PSL(2, ℂ)` has a Dirichlet domain in `ℍ³` that is a measurable
fundamental domain for the action of `Γ` on `ℍ³`: there is a centre `p₀` such that
`dirichletDomain Γ p₀` is a fundamental domain. -/
theorem _root_.Subgroup.exists_isFundamentalDomain_dirichletDomain_kleinian :
    ∃ p₀ : UpperHalfSpace ℂ, IsFundamentalDomain Γ (dirichletDomain Γ p₀) volume :=
  let ⟨p₀, hp₀⟩ := freeLocus_nonempty Γ
  ⟨p₀, Γ.isFundamentalDomain_dirichletDomain_kleinian hp₀⟩

end TauCeti.UpperHalfSpace
