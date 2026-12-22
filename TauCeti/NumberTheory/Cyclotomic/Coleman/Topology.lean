/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Tower
import Mathlib.Topology.Algebra.Module.Compact
public import TauCeti.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Module.AutomaticContinuity

/-!
# Topology of the integral cyclotomic levels

The levels inherit the additive uniformity of the ambient ring. For finite levels
over a compact base, continuity of addition and the scalar action give compactness.
In a Hausdorff ambient space the module topology then gives continuous multiplication
when the base is a topological ring, and a linear topology when the base is also
totally disconnected. These are the topologies used for integral root translation.
-/

public section

namespace TauCeti.Coleman

variable (p : ℕ) (R Ω : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω] (n : ℕ)

/-- Each integral level inherits the additive uniformity of the ambient ring. -/
instance isUniformAddGroup_level [UniformSpace Ω] [IsUniformAddGroup Ω] :
    IsUniformAddGroup (level p R Ω n) :=
  inferInstanceAs (IsUniformAddGroup (level p R Ω n).toSubring.toAddSubgroup)

variable [TopologicalSpace Ω] [ContinuousAdd Ω]

instance continuousAdd_level : ContinuousAdd (level p R Ω n) :=
  continuousAdd_induced (level p R Ω n).val

variable [TopologicalSpace R] [CompactSpace R] [ContinuousSMul R Ω]
  [Module.Finite R (level p R Ω n)]

/-- A module-finite integral level over a compact base is compact. -/
instance compactSpace_level : CompactSpace (level p R Ω n) :=
  Module.Finite.compactSpace R (level p R Ω n)

variable [IsTopologicalRing R] [T2Space Ω]

/-- The ring operations on a finite level are continuous for its module topology. -/
instance isTopologicalRing_level : IsTopologicalRing (level p R Ω n) :=
  haveI := isModuleTopology_of_finite_of_compactSpace (R := R) (M := level p R Ω n)
  IsModuleTopology.isTopologicalRing R _

/-- The topology on a finite level over a profinite base is linear. -/
instance isLinearTopology_level [TotallyDisconnectedSpace R] :
    IsLinearTopology (level p R Ω n) (level p R Ω n) :=
  haveI := (IsCompactModule.of_finite (R := R) (M := level p R Ω n)).nonarchimedeanAddGroup
  inferInstance

end TauCeti.Coleman
