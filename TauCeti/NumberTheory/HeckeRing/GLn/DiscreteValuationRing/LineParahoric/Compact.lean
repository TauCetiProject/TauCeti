/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Compactness of a line parahoric

Over a valued field with compact valuation subring, the subgroup stabilizing a coordinate
line after reduction is compact. It is the preimage of the line stabilizer under the
residue map on integral matrices.
-/

public section

open IsLocalRing Matrix

namespace HeckeRing.GLn

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [Fintype ι] [DecidableEq ι]
    [CompactSpace (Valued.v (R := K)).valuationSubring]

local notation "O" => Valuation.valuationSubring (Valued.v (R := K))

/-- If the valuation subring is compact, the line parahoric is compact. -/
theorem isCompact_lineParahoric (i : ι) : IsCompact (lineParahoric O K i : Set (GL ι K)) := by
  have h : lineParahoric O K i =
      ((TauCeti.lineStabilizer (ResidueField O) i).comap
        (GeneralLinearGroup.map (residue O))).map (GeneralLinearGroup.map (algebraMap O K)) := by
    ext g
    simp only [mem_lineParahoric_iff, Subgroup.mem_map, Subgroup.mem_comap,
      map_residue_mem_lineStabilizer_iff]
    exact exists_congr fun γ ↦ and_comm
  rw [h]
  exact TauCeti.isCompact_map_comap_residue (TauCeti.lineStabilizer (ResidueField O) i)

end HeckeRing.GLn
