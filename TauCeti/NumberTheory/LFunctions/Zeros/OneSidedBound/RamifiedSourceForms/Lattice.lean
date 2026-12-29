/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSourceForms
public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.Analysis.Normed.Ring.IntegralScalars

/-!
# The lattice of ramified source forms at a fixed embedding

For an embedding `j : ℂ → F` into an ultrametric normed field over `ℚ_[p]`, the ramified
source forms that are integral at `j` form a full lattice over `𝒪 = {z | ‖j z‖ ≤ 1}`.
This lattice is free and finitely generated with rank equal to the complex dimension of
ramified source forms. Any `𝒪`-basis gives a complex basis via
`Module.Basis.extendOfIsFullLattice`. The lattice provides integral coordinates for
quotients of ramified source forms at the chosen embedding.
-/

public section

open NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j

/-- The submodule of ramified source forms integral at the embedding `j`. -/
noncomputable abbrev ramifiedSourceLattice : Submodule 𝒪 D.ramifiedSourceForms :=
  (D.integralSourceForms p j).comap (D.ramifiedSourceForms.subtype.restrictScalars 𝒪)

/-- The ramified source lattice is finitely generated over `𝒪`. -/
instance finite_ramifiedSourceLattice : Module.Finite 𝒪 (D.ramifiedSourceLattice p j) :=
  Submodule.IsLattice.finite (V := D.ramifiedSourceForms) ℂ _

/-- The ramified source lattice is free over `𝒪`. -/
instance free_ramifiedSourceLattice : Module.Free 𝒪 (D.ramifiedSourceLattice p j) :=
  Submodule.IsLattice.free_of_valuationRing (V := D.ramifiedSourceForms) ℂ _

/-- The rank of the ramified source lattice over `𝒪` is the complex dimension of ramified forms. -/
theorem finrank_ramifiedSourceLattice :
    Module.finrank 𝒪 (D.ramifiedSourceLattice p j) = Module.finrank ℂ D.ramifiedSourceForms :=
  Submodule.IsFullLattice.finrank_eq (V := D.ramifiedSourceForms) ℂ _

end TauCeti.OneSidedBound.AdmissibleData
