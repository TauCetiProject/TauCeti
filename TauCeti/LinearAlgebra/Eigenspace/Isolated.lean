/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Eigenvalues are isolated

An endomorphism of a finite-dimensional vector space has only finitely many eigenvalues
(`Module.End.finite_hasEigenvalue`). Over a field with a `T1` topology, such as `ℝ` or `ℂ`, every
scalar `a` therefore has a punctured neighbourhood free of eigenvalues
(`Module.End.eventually_nhdsNE_not_hasEigenvalue`); over a metric field this is a punctured ball
`0 < dist μ a < ε` (`Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue`). For `a = 0` this is
the spectral gap at zero used to choose exponential weights below the smallest nonzero eigenvalue
of a limiting operator.
-/

public section

open Filter Topology

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

section Topology

variable [TopologicalSpace K] [T1Space K]

/-- **Eigenvalues are isolated.** For an endomorphism `f` of a finite-dimensional vector space
over a field with a `T1` topology, the scalars near `a` other than `a` itself are not eigenvalues
of `f`. -/
theorem eventually_nhdsNE_not_hasEigenvalue (f : End K V) (a : K) :
    ∀ᶠ μ in 𝓝[≠] a, ¬f.HasEigenvalue μ := by
  have hS : ({μ | f.HasEigenvalue μ} \ {a})ᶜ ∈ 𝓝 a :=
    (f.finite_hasEigenvalue.sdiff).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with μ hμ hμa hμf
  exact hμ ⟨hμf, hμa⟩

end Topology

/-- **Eigenvalues are isolated**, in metric form: for an endomorphism `f` of a finite-dimensional
vector space over a metric field, some punctured ball around `a` contains no eigenvalue of `f`. -/
theorem exists_pos_forall_dist_lt_not_hasEigenvalue [MetricSpace K] (f : End K V) (a : K) :
    ∃ ε > 0, ∀ μ, μ ≠ a → dist μ a < ε → ¬f.HasEigenvalue μ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (f.eventually_nhdsNE_not_hasEigenvalue a))
  exact ⟨ε, hε, fun μ hμ hμε ↦ h hμε hμ⟩

end Module.End
