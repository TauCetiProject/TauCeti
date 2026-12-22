/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Eigenvalues are isolated

An endomorphism of a finite torsion-free module over an integral domain, such as a
finite-dimensional vector space, has only finitely many eigenvalues
(`Module.End.finite_hasEigenvalue`). Over a domain with a `T1` topology, such as `ℝ` or `ℂ`, every
scalar `a` therefore has a punctured neighbourhood free of eigenvalues
(`Module.End.eventually_nhdsNE_not_hasEigenvalue`); over a metric domain this is a punctured ball
`0 < dist μ a < ε` (`Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue`). For `a = 0` over
a normed domain this is the spectral gap at zero: some `g > 0` bounds the norm of every nonzero
eigenvalue from below (`Module.End.exists_pos_forall_le_norm_of_hasEigenvalue`). It is used to
choose exponential weights below the smallest absolute value of a nonzero eigenvalue of a limiting
operator.
-/

public section

open Filter Topology

namespace Module.End

section CommRing

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [IsTorsionFree R M]

section Topology

variable [TopologicalSpace R] [T1Space R]

/-- **Eigenvalues are isolated.** For an endomorphism `f` of a finite torsion-free module over an
integral domain with a `T1` topology, the scalars near `a` other than `a` itself are not eigenvalues
of `f`. -/
theorem eventually_nhdsNE_not_hasEigenvalue (f : End R M) (a : R) :
    ∀ᶠ μ in 𝓝[≠] a, ¬f.HasEigenvalue μ := by
  have hS : ({μ | f.HasEigenvalue μ} \ {a})ᶜ ∈ 𝓝 a :=
    (f.finite_hasEigenvalue.sdiff).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with μ hμ hμa hμf
  exact hμ ⟨hμf, hμa⟩

end Topology

/-- **Eigenvalues are isolated**, in metric form: for an endomorphism `f` of a finite torsion-free
module over a metric integral domain, some punctured ball around `a` contains no eigenvalue of
`f`. -/
theorem exists_pos_forall_dist_lt_not_hasEigenvalue [MetricSpace R] (f : End R M) (a : R) :
    ∃ ε > 0, ∀ μ, μ ≠ a → dist μ a < ε → ¬f.HasEigenvalue μ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (f.eventually_nhdsNE_not_hasEigenvalue a))
  exact ⟨ε, hε, fun μ hμ hμε ↦ h hμε hμ⟩

end CommRing

variable {R M : Type*} [NormedCommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [IsTorsionFree R M]

/-- **Spectral gap at zero.** For an endomorphism `f` of a finite torsion-free module over a normed
integral domain, the norms of the nonzero eigenvalues of `f` are bounded below by some `g > 0`. -/
theorem exists_pos_forall_le_norm_of_hasEigenvalue (f : End R M) :
    ∃ g > 0, ∀ μ, f.HasEigenvalue μ → μ ≠ 0 → g ≤ ‖μ‖ := by
  obtain ⟨g, hg, h⟩ := f.exists_pos_forall_dist_lt_not_hasEigenvalue 0
  exact ⟨g, hg, fun μ hμ hμ0 ↦ not_lt.1 fun hlt ↦ h μ hμ0 (by rwa [dist_zero_right]) hμ⟩

end Module.End
