/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.Dual.Codimension

/-!
# Conormal covectors of a codimension-one immersion

A *conormal* at `x` of an immersion `f : M → N` is a nonzero covector on `T_{f x} N` that vanishes
on the tangent image `df_x(T_x M)`. For an immersion of codimension one, the conormals at a point
form a line without its origin: there is one, and any two are nonzero multiples of each other.

## Main results

* `Manifold.IsImmersion.finrank_range_mfderiv_add_one`: the tangent image has codimension one.
* `Manifold.IsImmersion.exists_ne_zero_range_mfderiv_le_ker`: a codimension-one immersion has a
  conormal at every point.
* `Manifold.IsImmersion.exists_smul_eq_of_range_mfderiv_le_ker`: two conormals at a point are
  nonzero multiples of each other.
-/

public section

open Module
open scoped Manifold ContDiff

namespace Manifold.IsImmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N}

/-- The tangent image of a codimension-one immersion has codimension one in the tangent space. -/
theorem finrank_range_mfderiv_add_one (hf : IsImmersion I J n f) (hn : n ≠ 0)
    (hcodim : finrank 𝕜 E + 1 = finrank 𝕜 F) (x : M) :
    finrank 𝕜 (mfderiv I J f x).range + 1 = finrank 𝕜 (TangentSpace J (f x)) := by
  rw [LinearMap.finrank_range_of_inj (hf.mfderiv_injective hn x), TauCeti.finrank_tangentSpace,
    TauCeti.finrank_tangentSpace, hcodim]

/-- A codimension-one immersion has a conormal at every point. -/
theorem exists_ne_zero_range_mfderiv_le_ker [CompleteSpace 𝕜] (hf : IsImmersion I J n f)
    (hn : n ≠ 0) (hcodim : finrank 𝕜 E + 1 = finrank 𝕜 F) (x : M) :
    ∃ ξ : TangentSpace J (f x) →L[𝕜] 𝕜, ξ ≠ 0 ∧ (mfderiv I J f x).range ≤ ξ.ker := by
  have : FiniteDimensional 𝕜 F := Module.finite_of_finrank_eq_succ hcodim.symm
  have hdim := hf.finrank_range_mfderiv_add_one hn hcodim x
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _
    (Submodule.lt_top_of_finrank_lt_finrank (s := (mfderiv I J f x).range) (by omega))
  refine ⟨LinearMap.toContinuousLinearMap φ, fun h ↦ hφ ?_, by simpa using hle⟩
  simpa using congrArg ContinuousLinearMap.toLinearMap h

/-- The conormals of a codimension-one immersion at a point are nonzero multiples of each other. -/
theorem exists_smul_eq_of_range_mfderiv_le_ker (hf : IsImmersion I J n f) (hn : n ≠ 0)
    (hcodim : finrank 𝕜 E + 1 = finrank 𝕜 F) {x : M} {ξ η : TangentSpace J (f x) →L[𝕜] 𝕜}
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (hξf : (mfderiv I J f x).range ≤ ξ.ker)
    (hηf : (mfderiv I J f x).range ≤ η.ker) : ∃ c : 𝕜, c ≠ 0 ∧ η = c • ξ := by
  obtain ⟨c, hc, h⟩ := Module.Dual.exists_smul_eq_of_le_ker_of_finrank_add_one
    (ContinuousLinearMap.coe_injective.ne hξ) (ContinuousLinearMap.coe_injective.ne hη) hξf hηf
    (hf.finrank_range_mfderiv_add_one hn hcodim x)
  exact ⟨c, hc, ContinuousLinearMap.coe_injective h⟩

end Manifold.IsImmersion
