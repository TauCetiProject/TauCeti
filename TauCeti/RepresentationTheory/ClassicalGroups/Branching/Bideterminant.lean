/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Representation
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Branching in bideterminant coordinates

Restrict the determinant-twisted Schur action to the upper-left block. The ordinary
multiplicity-free branching rule then gives the dimension of the space of projections from
the larger bideterminant Weyl module to a smaller one. Equivariance can be tested on the
compact block subgroup, without changing this dimension.

The branching decomposition used here is `nonempty_equiv_rationalWeylRep_comp_glBlockSucc`
(Goodman and Wallach, *Symmetry, Representations, and Invariants*, §8.1).
-/

public section

open Matrix Module Representation

namespace TauCeti.DualWeylModule

variable {n : ℕ}

/-- The restriction of the bideterminant representation of shape `μ` and determinant exponent
`e` to the upper-left block is the direct sum of the bideterminant representations for the
interlacing weights, each occurring once. The summands use their determinant-shifted shapes. -/
theorem nonempty_equiv_schurRepresentation_comp_glBlockSucc {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (e : ℤ) :
    let l := (weightOfShape (n + 1) μ).shift e
    Nonempty (Representation.Equiv ((schurRepresentation (R := ℂ) μ e).comp (glBlockSucc ℂ n))
      (directSum fun m : interlacingWeights l ↦
        schurRepresentation (m : DominantWeight n).detShiftShape
          (m : DominantWeight n).detShift)) := by
  intro l
  let _ (m : interlacingWeights l) :
      AddCommGroup (weylModuleOfShape ℂ n (m : DominantWeight n).detShiftShape).toSubmodule :=
    inferInstance
  obtain ⟨eqμ⟩ := nonempty_equiv_schurRepresentation_rationalWeylRep hμ e
  obtain ⟨br⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc n l
  have h (m : interlacingWeights l) : Nonempty
      ((schurRepresentation (R := ℂ) (m : DominantWeight n).detShiftShape
        (m : DominantWeight n).detShift).Equiv (rationalWeylRep ℂ n m)) := by
    let w : DominantWeight n := m
    have hw := nonempty_equiv_schurRepresentation_rationalWeylRep
      w.colLen_zero_detShiftShape_le w.detShift
    exact Eq.mp (congrArg (fun v : DominantWeight n ↦ Nonempty
      ((schurRepresentation (R := ℂ) w.detShiftShape w.detShift).Equiv
        (rationalWeylRep ℂ n v))) w.shift_weightOfShape_detShiftShape) hw
  exact ⟨((eqμ.res (glBlockSucc ℂ n)).trans br).trans
    (directSumEquivCongr fun m ↦ (h m).some.symm)⟩

/-- In bideterminant coordinates, the space of maps from the larger representation to the
smaller one that intertwine the unitary block action is a line precisely when the two shifted
weights interlace; otherwise every such map is zero. -/
theorem finrank_intertwiningMap_schurRepresentation_unitaryBlock {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hν : ν.colLen 0 ≤ n) (e e' : ℤ) :
    let u : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ := Unitary.toUnits
    finrank ℂ (IntertwiningMap
      ((schurRepresentation μ e).comp ((glBlockSucc ℂ n).comp u))
      ((schurRepresentation ν e').comp u)) =
        if (weightOfShape n ν).shift e' ∈ interlacingWeights ((weightOfShape (n + 1) μ).shift e)
          then 1 else 0 := by
  intro u
  obtain ⟨eqμ⟩ := nonempty_equiv_schurRepresentation_rationalWeylRep hμ e
  obtain ⟨eqν⟩ := nonempty_equiv_schurRepresentation_rationalWeylRep hν e'
  have hμrat := (isRationalRep_schurRepresentation (n := n + 1) μ e).comp_glBlockSucc
  have hνrat := isRationalRep_schurRepresentation (n := n) ν e'
  exact (hμrat.intertwiningMapEquiv hνrat).finrank_eq.trans <|
    ((eqμ.res (glBlockSucc ℂ n)).intertwiningMapCongr eqν).finrank_eq.trans
      (finrank_intertwiningMap_from_rationalWeylRep_comp_glBlockSucc _ _)

end TauCeti.DualWeylModule
