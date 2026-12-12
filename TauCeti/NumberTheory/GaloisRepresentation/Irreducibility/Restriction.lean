/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction

/-!
# Descent of absolute irreducibility after adjoining elements

Let `K ⊆ F ⊆ M` be fields and `S ⊆ M`. Absolute irreducibility of a representation of
`Gal(M/K)` on the subgroup fixing `F(S)` implies absolute irreducibility on the subgroup
fixing `K(S)`. With `M` an algebraic closure and `S = {ζ}` for a primitive root of unity,
this descends the cyclotomic absolute-irreducibility condition used in modularity lifting.

## References

* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  Hexagon preprint 2610.00156v1 (2026), §4.4.
-/

public section

open IntermediateField

namespace Representation

/-- Absolute irreducibility on the subgroup fixing `F(S)` descends to the subgroup fixing
`K(S)` for an intermediate field `F` of `M/K` and a set `S` of elements of `M`. -/
theorem IsAbsolutelyIrreducible.of_comp_fixingSubgroup_restrictScalars_adjoin
    {K M k V : Type*} [Field K] [Field M] [Algebra K M]
    [Field k] [AddCommGroup V] [Module k V]
    {ρ : Representation k (M ≃ₐ[K] M) V} {F : IntermediateField K M} {S : Set M}
    (h : IsAbsolutelyIrreducible
      (ρ.comp ((adjoin F S).restrictScalars K).fixingSubgroup.subtype)) :
    IsAbsolutelyIrreducible (ρ.comp (adjoin K S).fixingSubgroup.subtype) := by
  have hle : adjoin K S ≤ (adjoin F S).restrictScalars K := by
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_right
  apply IsAbsolutelyIrreducible.of_comp
    (f := Subgroup.inclusion (fixingSubgroup_antitone hle))
  rwa [MonoidHom.comp_assoc, Subgroup.subtype_comp_inclusion]

end Representation
