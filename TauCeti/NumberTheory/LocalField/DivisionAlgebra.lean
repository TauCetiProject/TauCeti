/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Continuous.Unitary.CompactModCenter
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.FiniteDimensional
import TauCeti.RepresentationTheory.Smooth.FiniteDimensional
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The unit group of a division algebra over a local field

Let `D` be a finite-dimensional division algebra over a nonarchimedean local field `K`, with its
`K`-module topology. The algebra need not be central. The group `Dˣ` is compact modulo the powers of
some central element, hence modulo its centre, and so its irreducible smooth representations are
finite-dimensional, over any field. Since `Dˣ` is also a nonarchimedean group, its strongly
continuous irreducible unitary representations are the irreducible smooth complex representations
with unitary central character. For `D` the quaternion division algebra, these are the
representations of `Dˣ` that the local Jacquet–Langlands correspondence relates to the discrete
series of `GL₂(K)`.

For the powers of a given topologically nilpotent scalar, such as a uniformizer of `K`, compactness
is `IsModuleTopology.compactSpace_units_quotient_zpowers`.

## Main results

* `TauCeti.exists_mem_center_compactSpace_units_quotient_zpowers`: `Dˣ` is compact modulo the powers
  of a central element.
* `TauCeti.compactSpace_units_quotient_center`: `Dˣ` is compact modulo its centre.
* `Representation.finiteDimensional_of_isIrreducible_of_isSmooth_units`: irreducible smooth
  representations of `Dˣ` are finite-dimensional.
* `TauCeti.nonarchimedeanGroup_units`: the units of a finite-dimensional algebra over a
  nonarchimedean local field form a nonarchimedean group.
* `ContRepresentation.IsTopologicallyIrreducible.finiteDimensional_units`,
  `ContRepresentation.IsTopologicallyIrreducible.isIrreducible_toRepresentation_units`,
  `ContRepresentation.IsTopologicallyIrreducible.isSmooth_toRepresentation_units`: irreducible
  unitary representations of `Dˣ` are finite-dimensional, algebraically irreducible and smooth.
* `ContRepresentation.IsTopologicallyIrreducible.unitarilyEquivalent_iff_nonempty_equiv_units`: two
  of them are unitarily equivalent if and only if they are algebraically equivalent.
* `Representation.IsIrreducible.exists_isUnitary_nonempty_equiv_units_iff`: an irreducible smooth
  complex representation of `Dˣ` has a unitary model if and only if its central character is
  unitary.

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

omit [IsDomain D] in
/-- The units of a finite-dimensional algebra over a nonarchimedean local field form a
nonarchimedean group: they are locally compact and totally disconnected. -/
theorem nonarchimedeanGroup_units : NonarchimedeanGroup Dˣ := by
  have := IsModuleTopology.isTopologicalRing K D
  have := IsModuleTopology.isOpenUnits K D
  have := ModuleTopology.locallyCompactSpace (Module.finBasis K D)
  have : TotallyDisconnectedSpace D :=
    (ModuleTopology.equivFunHomeomorph (Module.finBasis K D)).symm.totallyDisconnectedSpace
  exact IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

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

section Unitary

variable {V : Type*}

namespace ContRepresentation.IsTopologicallyIrreducible

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ Dˣ V}

include K in
/-- **The irreducible unitary representations of the units of a division algebra are
finite-dimensional.** Here the division algebra `D` is finite-dimensional over a nonarchimedean
local field `K`, and the representation is on a complex Hilbert space, strongly continuous and
topologically irreducible. -/
theorem finiteDimensional_units (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : FiniteDimensional ℂ V := by
  have := IsModuleTopology.isTopologicalRing K D
  have := TauCeti.compactSpace_units_quotient_center K D
  exact hirr.finiteDimensional_of_compactSpace_quotient le_rfl hu hπ

include K in
/-- The irreducible unitary representations of the units of a division algebra over a nonarchimedean
local field are irreducible as algebraic representations. -/
theorem isIrreducible_toRepresentation_units (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) :
    π.toRepresentation.IsIrreducible := by
  have := IsModuleTopology.isTopologicalRing K D
  have := TauCeti.compactSpace_units_quotient_center K D
  exact hirr.isIrreducible_toRepresentation hu hπ

include K in
/-- **The irreducible unitary representations of the units of a division algebra** over a
nonarchimedean local field **are smooth**. -/
theorem isSmooth_toRepresentation_units (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : π.toRepresentation.IsSmooth := by
  have := TauCeti.nonarchimedeanGroup_units K D
  have := TauCeti.compactSpace_units_quotient_center K D
  exact hirr.isSmooth_toRepresentation hu hπ

include K in
/-- **Unitary and algebraic equivalence agree for the irreducible unitary representations of the
units of a division algebra** over a nonarchimedean local field. -/
theorem unitarilyEquivalent_iff_nonempty_equiv_units {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {ρ : ContRepresentation ℂ Dˣ W} (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ρ.IsUnitary) :
    π.UnitarilyEquivalent ρ ↔ Nonempty (π.toRepresentation.Equiv ρ.toRepresentation) := by
  have := IsModuleTopology.isTopologicalRing K D
  have := TauCeti.compactSpace_units_quotient_center K D
  exact hirr.unitarilyEquivalent_iff_nonempty_equiv hu hπ hρ

end ContRepresentation.IsTopologicallyIrreducible

include K in
/-- **The unitary representations among the irreducible smooth representations of the units of a
division algebra.** An irreducible smooth complex representation `ρ` of `Dˣ`, of dimension `n`, is
equivalent to a continuous unitary representation on `EuclideanSpace ℂ (Fin n)` if and only if the
centre of `Dˣ` acts by scalars of absolute value one. The dimension is finite by
`Representation.finiteDimensional_of_isIrreducible_of_isSmooth_units`. -/
theorem Representation.IsIrreducible.exists_isUnitary_nonempty_equiv_units_iff [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ Dˣ V} [ρ.IsSmooth] (hirr : ρ.IsIrreducible) {n : ℕ}
    (hn : Module.finrank ℂ V = n) :
    (∃ π : ContRepresentation ℂ Dˣ (EuclideanSpace ℂ (Fin n)),
        Continuous π ∧ π.IsUnitary ∧ Nonempty (ρ.Equiv π.toRepresentation)) ↔
      ∀ z ∈ Subgroup.center Dˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, ρ z v = c • v := by
  have := IsModuleTopology.isTopologicalRing K D
  have := TauCeti.compactSpace_units_quotient_center K D
  exact hirr.exists_isUnitary_nonempty_equiv_iff_of_isSmooth hn

end Unitary

end DivisionAlgebra
