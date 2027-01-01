/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Semisimple

/-!
# Equivalence criteria for semisimplicity under base change

`TauCeti.RepresentationTheory.BaseChange.Semisimple` proves the two directions of semisimplicity
under scalar extension separately: semisimplicity descends along every field extension
(`Representation.isSemisimpleRepresentation_of_baseChange`), and it ascends over a perfect field
(`Representation.isSemisimpleRepresentation_baseChange`), together with two special ascent
criteria over an arbitrary field (a plane with a nonscalar operator having a rational eigenvalue,
and a semisimple representation whose atoms are absolutely irreducible). This file packages those
statements as equivalences, matching the "if and only if" formulation of
`SurfaceGroupCharacterVarieties` §6.2.

## Main results

* `Representation.isSemisimpleRepresentation_baseChange_iff`: over a perfect field and for a
  finite-dimensional representation, semisimplicity is equivalent to semisimplicity after scalar
  extension.
* `Representation.isSemisimpleRepresentation_baseChange_iff_of_forall_isAtom`: over an arbitrary
  field, if all atoms of `ρ` are absolutely irreducible, semisimplicity is equivalent to
  semisimplicity after scalar extension.
* `Representation.isSemisimpleRepresentation_baseChange_iff_of_hasEigenvalue_of_finrank_eq_two`:
  over an arbitrary field, a plane with a nonscalar operator having a rational eigenvalue is
  semisimple if and only if its scalar extension is.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (L : Type*) [Field L] [Algebra k L]

/-- **Semisimplicity under base change over a perfect field.** For a finite-dimensional
representation of a monoid over a perfect field `k` and any field extension `L / k`, the base
change `L ⊗[k] ρ` is semisimple if and only if `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_baseChange_iff [PerfectField k] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    (ρ.baseChange L).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  constructor
  · intro h
    exact @isSemisimpleRepresentation_of_baseChange k G V _ _ _ _ L _ _ ρ h
  · intro h
    exact @isSemisimpleRepresentation_baseChange k G V _ _ _ _ L _ _ _ _ ρ h

/-- **Semisimplicity under base change when the atoms are absolutely irreducible.** Over an
arbitrary field `k`, if every atom of `ρ` is absolutely irreducible, then `ρ` is semisimple if and
only if its scalar extension to `L` is semisimple. -/
theorem isSemisimpleRepresentation_baseChange_iff_of_forall_isAtom
    (ρ : Representation k G V)
    (h : ∀ S : Subrepresentation ρ, IsAtom S → IsAbsolutelyIrreducible S.toRepresentation) :
    (ρ.baseChange L).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  constructor
  · intro h'
    exact @isSemisimpleRepresentation_of_baseChange k G V _ _ _ _ L _ _ ρ h'
  · intro hss
    exact @isSemisimpleRepresentation_baseChange_of_forall_isAtom k G V _ _ _ _ L _ _ ρ hss h

/-- **Semisimplicity under base change for a plane with a rational eigenvalue.** Let `ρ` be a
representation of a monoid over an arbitrary field `k` on a plane, and suppose some operator
`ρ g` has an eigenvalue `a ∈ k` without being the scalar `a`. Then `ρ` is semisimple if and only
if its scalar extension to `L` is semisimple. -/
theorem isSemisimpleRepresentation_baseChange_iff_of_hasEigenvalue_of_finrank_eq_two
    (ρ : Representation k G V) (hdim : Module.finrank k V = 2) {g : G} {a : k}
    (ha : Module.End.HasEigenvalue (ρ g) a)
    (hne : ρ g ≠ algebraMap k (Module.End k V) a) :
    (ρ.baseChange L).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation := by
  constructor
  · intro h'
    exact @isSemisimpleRepresentation_of_baseChange k G V _ _ _ _ L _ _ ρ h'
  · intro hss
    exact @isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two
      k G V _ _ _ _ L _ _ ρ hss hdim g a ha hne

end Representation
