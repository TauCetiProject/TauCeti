/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Tori over algebraically closed and separably closed fields

Every torus over a separably closed field is split, because a torus over any field splits over a
finite Galois extension. In particular this holds over an algebraically closed field. This
identifies the geometric torus predicate with its split counterpart, so results proved for split
tori apply to all tori over such a field. In particular, it removes the splitting assumption from
conjugacy of maximal tori in general linear groups.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17, Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- Every torus over a separably closed field is split. -/
@[grind →]
theorem torusCommHopfAlgProperty.split
    (k : Type u) [Field k] [IsSepClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k H) : splitTorusCommHopfAlgProperty k H := by
  obtain ⟨E, hE⟩ := hH.exists_finiteGalois_split
  exact FiniteTypeCommHopfAlgCat.prop_of_prop_baseChange_of_bijective_algebraMap
    (IsSepClosed.algebraMap_bijective k E) (fun _ h ↦ h.baseChange k) hE

/-- Over a separably closed field, the torus and split-torus predicates coincide. -/
theorem torusCommHopfAlgProperty_iff_split
    (k : Type u) [Field k] [IsSepClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    torusCommHopfAlgProperty k H ↔ splitTorusCommHopfAlgProperty k H :=
  ⟨torusCommHopfAlgProperty.split k H, splitTorusCommHopfAlgProperty.torus k H⟩

end TauCeti
