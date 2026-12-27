/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
public import Mathlib.NumberTheory.HeckeRing.Defs
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Hecke triples for integral points

Two smooth models of the same affine group over a nonarchimedean local field
give compact open subgroups of its group of points. This permits Hecke operators
between the two levels. For a single reductive model it gives the Hecke pair
at a hyperspecial level used in the Satake relation.
-/

public section

open ValuativeRel

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The integral points of two smooth models of the same generic fibre form a
Hecke triple with the whole group of rational points. -/
instance isHeckeTriple_integralPoints (M N : SmoothModel 𝒪[k] k H) :
    IsHeckeTriple ⊤ M.integralPoints N.integralPoints where
  left_le := le_top
  right_le := le_top
  commensurable := Subgroup.Commensurable.of_isCompact_of_isOpen M.isCompact_integralPoints
    M.isOpen_integralPoints N.isCompact_integralPoints N.isOpen_integralPoints
  le_commensurator_right := (IsHeckeTriple.top_of_isCompact_of_isOpen
    N.isCompact_integralPoints N.isOpen_integralPoints).le_commensurator_right

end TauCeti.IntegralModel.SmoothModel
