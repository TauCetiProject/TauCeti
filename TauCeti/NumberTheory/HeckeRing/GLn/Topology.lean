/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.HeckeRing.Commensurated

/-!
# The topology of the integral points of `GL_n`

Let `O` be a valuation subring of a topological field `F`. This file records when the subgroup
`HeckeRing.GLn.integralGL O F n` of `GL n F` is open, compact, and commensurated by `GL n F`.

## Main results

* `ValuationSubring.isOpen_integralGL`: `integralGL O F n` is open when `O` is.
* `ValuationSubring.compactSpace_integralGL`: `integralGL O F n` is compact when `O` is.
* `ValuationSubring.isHeckeTriple_integralGL`: `integralGL O F n` is commensurated by `GL n F`
  when `O` is compact and open.
-/

public section

open Matrix HeckeRing.GLn

namespace ValuationSubring

variable {F : Type*} [Field F] (O : ValuationSubring F) (n : Type*) [Fintype n] [DecidableEq n]

/-- The integral points `integralGL O F n` are the range of the entrywise inclusion
`GL_n(O) → GL_n(F)`. -/
theorem coe_integralGL :
    (integralGL O F n : Set (GL n F)) = Set.range (GeneralLinearGroup.map (n := n) O.subtype) := by
  have h : algebraMap O F = O.subtype := RingHom.ext O.algebraMap_apply
  rw [MonoidHom.coe_range, h]

variable [TopologicalSpace F]

/-- `GL_n(O)` is open in `GL_n(F)` when `O` is an open valuation subring of `F`. -/
theorem isOpen_integralGL (hO : IsOpen (O : Set F)) :
    IsOpen (integralGL O F n : Set (GL n F)) := by
  rw [coe_integralGL]
  exact O.isOpen_range_generalLinearGroup_map n hO

variable [IsTopologicalRing F] [T2Space F] [CompactSpace O]

/-- `GL_n(O)` is a compact group when `O` is a compact valuation subring of `F`. -/
instance compactSpace_integralGL : CompactSpace (integralGL O F n) := by
  refine isCompact_iff_compactSpace.1 ?_
  rw [coe_integralGL]
  exact O.isCompact_range_generalLinearGroup_map n

/-- `GL_n(O)` is commensurated by `GL_n(F)` when `O` is a compact open valuation subring of `F`, so
every double coset of it is a finite union of left cosets. -/
theorem isHeckeTriple_integralGL (hO : IsOpen (O : Set F)) :
    IsHeckeTriple (⊤ : Submonoid (GL n F)) (integralGL O F n) (integralGL O F n) :=
  .top_of_isCompact_of_isOpen (isCompact_iff_compactSpace.2 (O.compactSpace_integralGL n))
    (O.isOpen_integralGL n hO)

end ValuationSubring
