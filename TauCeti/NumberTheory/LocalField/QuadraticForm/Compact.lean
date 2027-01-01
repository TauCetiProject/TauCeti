/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Compact sublevel sets of anisotropic quadratic forms over a local field

An anisotropic quadratic form `Q` on a finite-dimensional space over a nonarchimedean local field
has compact sublevel sets `{x | |Q x| ≤ r}`. The corresponding statement for normed fields is
`QuadraticMap.Anisotropic.isCompact_setOf_norm_apply_le`.

## Main results

* `QuadraticMap.Anisotropic.isCompact_setOf_normalizedAbsoluteValue_apply_le`: the sublevel sets of
  an anisotropic quadratic form, for the normalized absolute value, are compact.
-/

public section

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The sublevel sets `{x | |Q x| ≤ r}` of an anisotropic quadratic form on a finite-dimensional
space over a nonarchimedean local field are compact, for the normalized absolute value. -/
theorem QuadraticMap.Anisotropic.isCompact_setOf_normalizedAbsoluteValue_apply_le
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [TopologicalSpace V]
    [IsModuleTopology K V] {Q : QuadraticForm K V} (hQ : Q.Anisotropic) (r : ℝ) :
    IsCompact {x | (normalizedAbsoluteValue K (Q x) : ℝ) ≤ r} := by
  -- The norm topology of `K` agrees with the given topology only propositionally, so the instances
  -- on it are transported along `normalizedNormedField_topology_eq`.
  let _ := normalizedNontriviallyNormedField K
  have : @WeaklyLocallyCompactSpace K (normalizedNormedFieldTopology K) := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  have : @IsModuleTopology K (normalizedNormedFieldTopology K) V _ _ _ := by
    rwa [normalizedNormedField_topology_eq]
  simpa only [normalizedNormedField_norm_def] using hQ.isCompact_setOf_norm_apply_le r
