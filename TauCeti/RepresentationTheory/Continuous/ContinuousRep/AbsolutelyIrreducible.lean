/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility of continuous representations

`ContinuousRep.IsAbsolutelyIrreducible` uses the span of the action operators
on a nonzero carrier. The one-dimensional case follows from
`Representation.span_range_eq_top_of_finrank_eq_one` for the underlying representation. On a
finite-dimensional carrier it is absolute irreducibility of the underlying representation
(`ContinuousRep.isAbsolutelyIrreducible_toRepresentation_iff`), so the criteria proved for
`Representation.IsAbsolutelyIrreducible` apply.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ k V : Type*} [Monoid Γ] [TopologicalSpace Γ] [Field k]
  [AddCommMonoid V] [Module k V] [TopologicalSpace V]

/-- The span formulation of absolute irreducibility: the carrier of `ρ` is nonzero and
the operators `ρ g` span `Module.End k V`. In finite dimension, Burnside’s theorem
identifies this condition with irreducibility after extending scalars to an algebraic closure. -/
@[mk_iff isAbsolutelyIrreducible_iff]
structure IsAbsolutelyIrreducible (ρ : ContinuousRep Γ k V) : Prop where
  /-- The carrier is nonzero; the span condition alone would accept the zero representation. -/
  nontrivial : Nontrivial V
  /-- The action operators span all linear endomorphisms of the carrier. -/
  span_range_eq_top : Submodule.span k (Set.range ρ) = ⊤

/-- A continuous representation on a one-dimensional vector space is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_finrank_eq_one (ρ : ContinuousRep Γ k V)
    (h : Module.finrank k V = 1) : ρ.IsAbsolutelyIrreducible := by
  have hV : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  have hspan : Submodule.span k (Set.range ρ.toRepresentation) = ⊤ :=
    Representation.span_range_eq_top_of_finrank_eq_one ρ.toRepresentation h
  exact ⟨hV, by simpa only [coe_toRepresentation] using hspan⟩

/-- On a finite-dimensional carrier, a continuous representation is absolutely irreducible exactly
when its underlying representation is. -/
theorem isAbsolutelyIrreducible_toRepresentation_iff {V : Type*} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [FiniteDimensional k V] {ρ : ContinuousRep Γ k V} :
    ρ.toRepresentation.IsAbsolutelyIrreducible ↔ ρ.IsAbsolutelyIrreducible := by
  rw [Representation.isAbsolutelyIrreducible_iff, isAbsolutelyIrreducible_iff, coe_toRepresentation,
    Module.finrank_pos_iff]

end TauCeti.ContinuousRep
