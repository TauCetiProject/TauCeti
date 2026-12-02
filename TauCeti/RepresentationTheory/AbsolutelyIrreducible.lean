/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of representations

`Representation.IsAbsolutelyIrreducible` expresses absolute irreducibility by Burnside's
span criterion. The theorem `Representation.isAbsolutelyIrreducible_of_finrank_eq_one`
uses `Representation.span_range_eq_top_of_finrank_eq_one` to verify it on a line.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation `ρ` over a field is absolutely irreducible in Burnside's formulation if
`V` is nonzero and finite-dimensional, and the linear span of the image of `ρ` is all of
`Module.End k V` (Serre 1987, §1.1, p. 180). -/
structure IsAbsolutelyIrreducible (ρ : Representation k G V) : Prop where
  /-- Positive `Module.finrank` excludes both the zero space and infinite-dimensional spaces. -/
  finrank_pos : 0 < Module.finrank k V
  /-- The operators `ρ g` span `Module.End k V`. -/
  span_range_eq_top : Submodule.span k (Set.range ρ) = ⊤

/-- A representation on a one-dimensional vector space `V` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_finrank_eq_one (ρ : Representation k G V)
    (h : Module.finrank k V = 1) : ρ.IsAbsolutelyIrreducible := by
  have hpos : 0 < Module.finrank k V := h.symm ▸ Nat.zero_lt_one
  have hspan : Submodule.span k (Set.range ρ) = ⊤ := span_range_eq_top_of_finrank_eq_one ρ h
  exact ⟨hpos, hspan⟩

end Representation
