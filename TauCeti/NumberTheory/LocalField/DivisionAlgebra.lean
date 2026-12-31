/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Smooth.FiniteDimensional
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The unit group of a division algebra over a local field

Let `D` be a finite-dimensional division algebra over a nonarchimedean local field `K`, with its
`K`-module topology. The algebra need not be central. The group `Dˣ` is compact modulo the powers of
some central element, hence modulo its centre, and so its irreducible smooth representations are
finite-dimensional, over any field. For the powers of a given topologically nilpotent scalar, such
as a uniformizer of `K`, compactness is `IsModuleTopology.compactSpace_units_quotient_zpowers`.

## Main results

* `TauCeti.exists_mem_center_compactSpace_units_quotient_zpowers`: `Dˣ` is compact modulo the powers
  of a central element.
* `TauCeti.compactSpace_units_quotient_center`: `Dˣ` is compact modulo its centre.
* `Representation.finiteDimensional_of_isIrreducible_of_isSmooth_units`: irreducible smooth
  representations of `Dˣ` are finite-dimensional.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §54.
-/

public section

section DivisionAlgebra

variable (K D : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring D] [IsDomain D] [Algebra K D] [FiniteDimensional K D]
  [TopologicalSpace D] [IsModuleTopology K D]

namespace TauCeti

include K

/-- The unit group of a finite-dimensional division algebra over a nonarchimedean local field is
compact modulo the powers of some central element. For the powers of a given topologically nilpotent
scalar, use `IsModuleTopology.compactSpace_units_quotient_zpowers`. -/
theorem exists_mem_center_compactSpace_units_quotient_zpowers :
    ∃ z ∈ Subgroup.center Dˣ, CompactSpace (Dˣ ⧸ Subgroup.zpowers z) := by
  obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
  exact ⟨_, Subgroup.mem_center_iff.2 fun _ ↦ Units.ext (Algebra.commutes _ _).symm,
    IsModuleTopology.compactSpace_units_quotient_zpowers K D
      (t := Units.mk0 y (by simpa using hy0)) (isTopologicallyNilpotent_of_valuation_lt_one hy1)⟩

/-- The unit group of a finite-dimensional division algebra over a nonarchimedean local field is
compact modulo its centre. -/
theorem compactSpace_units_quotient_center : CompactSpace (Dˣ ⧸ Subgroup.center Dˣ) :=
  have ⟨_, hz, _⟩ := exists_mem_center_compactSpace_units_quotient_zpowers K D
  Subgroup.compactSpace_quotient_of_le (Subgroup.zpowers_le.2 hz)

end TauCeti

variable {D}

include K in
/-- **The irreducible smooth representations of the units of a division algebra are
finite-dimensional.** Here the division algebra `D` is finite-dimensional over a nonarchimedean
local field `K`, and the field `k` of coefficients is arbitrary. -/
theorem Representation.finiteDimensional_of_isIrreducible_of_isSmooth_units {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k Dˣ V) [ρ.IsSmooth] [ρ.IsIrreducible] :
    FiniteDimensional k V := by
  have := IsModuleTopology.isTopologicalRing K D
  obtain ⟨z, hz, _⟩ := TauCeti.exists_mem_center_compactSpace_units_quotient_zpowers K D
  exact IsIrreducible.finiteDimensional_of_compactSpace_quotient ρ (.zpowers z)
    (Subgroup.zpowers_le.2 hz)

end DivisionAlgebra
