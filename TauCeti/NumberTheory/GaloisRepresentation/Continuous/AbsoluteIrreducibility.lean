/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of continuous representations

`ContinuousRep.IsAbsolutelyIrreducible` uses the span of the action operators
on a nonzero carrier. The one-dimensional case follows from
`Representation.span_range_eq_top_of_finrank_eq_one` for the underlying representation.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ k V : Type*} [Monoid Γ] [TopologicalSpace Γ] [Field k]
  [AddCommMonoid V] [Module k V] [TopologicalSpace V]

/-- A continuous representation `ρ` over a field is absolutely irreducible in the span
formulation if its carrier is nonzero and the operators `ρ g` span `Module.End k V`
(Serre 1987, §1.1, p. 180). -/
structure IsAbsolutelyIrreducible (ρ : ContinuousRep Γ k V) : Prop where
  /-- The carrier is nonzero; the span condition alone would accept the zero representation. -/
  nontrivial : Nontrivial V
  /-- The action operators span all linear endomorphisms of the carrier. -/
  span_range_eq_top : Submodule.span k (Set.range ρ) = ⊤

/-- The absolute irreducibility predicate is equivalent to a nonzero carrier and a spanning
family of action operators. -/
@[simp]
theorem isAbsolutelyIrreducible_iff (ρ : ContinuousRep Γ k V) :
    ρ.IsAbsolutelyIrreducible ↔ Nontrivial V ∧ Submodule.span k (Set.range ρ) = ⊤ := by
  constructor
  · intro h
    exact ⟨h.nontrivial, h.span_range_eq_top⟩
  · rintro ⟨hV, hspan⟩
    exact ⟨hV, hspan⟩

/-- A continuous representation on a one-dimensional vector space is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_finrank_eq_one (ρ : ContinuousRep Γ k V)
    (h : Module.finrank k V = 1) : ρ.IsAbsolutelyIrreducible := by
  have hV : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  have hspan : Submodule.span k (Set.range ρ.toRepresentation) = ⊤ :=
    Representation.span_range_eq_top_of_finrank_eq_one ρ.toRepresentation h
  exact ⟨hV, by simpa only [coe_toRepresentation] using hspan⟩

end TauCeti.ContinuousRep
