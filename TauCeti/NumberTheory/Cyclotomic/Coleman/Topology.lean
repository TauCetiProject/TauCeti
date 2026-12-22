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

A finite level over compact coefficients is compact for continuous addition and scalar
action. In a Hausdorff ambient space the module topology gives continuous multiplication
over a topological ring and a linear topology over a totally disconnected one.
-/

public section

namespace TauCeti.Coleman
variable (p : ℕ) (R Ω : Type*) [CommRing R] [CommRing Ω] [Algebra R Ω] (n : ℕ)
variable [TopologicalSpace Ω] [ContinuousAdd Ω]

instance continuousAdd_level : ContinuousAdd (level p R Ω n) :=
  continuousAdd_induced (level p R Ω n).val

variable [TopologicalSpace R] [CompactSpace R] [ContinuousSMul R Ω]
  [Module.Finite R (level p R Ω n)]

/-- Continuous addition and scalar action make finite levels over compact bases compact. -/
instance compactSpace_level : CompactSpace (level p R Ω n) :=
  Module.Finite.compactSpace R (level p R Ω n)

variable [IsTopologicalRing R] [T2Space Ω]

/-- Over a compact topological ring, continuous addition and scalar action in a
Hausdorff algebra give a topological ring structure on each finite level. -/
instance isTopologicalRing_level : IsTopologicalRing (level p R Ω n) :=
  haveI := isModuleTopology_of_finite_of_compactSpace (R := R) (M := level p R Ω n)
  IsModuleTopology.isTopologicalRing R _

/-- With the same continuity and separation hypotheses, a profinite base gives linear topology. -/
instance isLinearTopology_level [TotallyDisconnectedSpace R] :
    IsLinearTopology (level p R Ω n) (level p R Ω n) :=
  haveI := (IsCompactModule.of_finite (R := R) (M := level p R Ω n)).nonarchimedeanAddGroup
  inferInstance

end TauCeti.Coleman
