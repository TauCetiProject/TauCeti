/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphism ring is one-dimensional over the ground field
is *absolutely simple*: it stays simple after every scalar extension. This file
proves that statement for representations of a monoid over any field: if
`ρ` is a finite-dimensional representation of a monoid `G` over a field
`k`, the module `ρ.asModule` over the monoid algebra `k[G]` is simple, and its
endomorphism ring has dimension one over `k`, then for every field extension
`L` of `k` the base-changed module `(baseChange L ρ).asModule` is a simple
module over `L[G]`
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

The proof goes through absolute irreducibility, not semisimplicity. Simplicity
of `ρ.asModule` is irreducibility of `ρ`
(`Representation.irreducible_iff_isSimpleModule_asModule`), and the
one-dimensionality hypothesis transports along
`Representation.IntertwiningMap.equivAlgEnd` to the intertwining space
`IntertwiningMap ρ ρ`, and Mathlib's
`Algebra.finrank_eq_one_iff_bijective_algebraMap` then says that
`algebraMap k (IntertwiningMap ρ ρ)` is surjective, so every intertwiner is a
scalar. Jacobson density in spanning form (over any field) then says the
operators `ρ g` span `Module.End k V`, which is `ρ.IsAbsolutelyIrreducible`
(the general lemma
`Representation.IsIrreducible.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective`
in `Irreducible/Absolute.lean`). This step is
`Representation.IsIrreducible.isAbsolutelyIrreducible_of_finrank_end_eq_one`.
Absolute irreducibility is invariant under extension of scalars
(`Representation.isAbsolutelyIrreducible_baseChange_iff`),
and an absolutely irreducible representation is irreducible, hence simple as a
module over the monoid algebra. No perfectness hypothesis is needed: the
density route never asks scalar extension to preserve semisimplicity.

## Main results

* `Representation.IsIrreducible.isAbsolutelyIrreducible_of_finrank_end_eq_one`:
  an irreducible representation whose endomorphism ring is one-dimensional over
  the ground field is absolutely irreducible.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`:
  a Schurian simple representation over any field stays simple under
  scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension of
  simple modules.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {k L G V : Type*} [Field k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **An irreducible representation with one-dimensional endomorphism ring is absolutely
irreducible.** The hypothesis is stated for the `k[G]`-linear endomorphisms of `ρ.asModule`, which
are the self-intertwiners of `ρ` (`Representation.IntertwiningMap.equivAlgEnd`). -/
theorem IsIrreducible.isAbsolutelyIrreducible_of_finrank_end_eq_one {ρ : Representation k G V}
    (hρ : ρ.IsIrreducible) (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    ρ.IsAbsolutelyIrreducible :=
  hρ.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective fun f ↦
    let ⟨c, hc⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
      (IntertwiningMap.equivAlgEnd ρ f)
    ⟨c, (IntertwiningMap.equivAlgEnd ρ).injective (by rw [AlgEquiv.commutes, hc])⟩

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a
finite-dimensional representation of a monoid `G` over a field `k`,
simple as a module over the monoid algebra `k[G]`, and suppose its
endomorphism ring over `k[G]` has dimension one over `k`. Then for every field
extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as
a module over `L[G]`. -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  have habs : ρ.IsAbsolutelyIrreducible :=
    ((irreducible_iff_isSimpleModule_asModule ρ).mpr
      inferInstance).isAbsolutelyIrreducible_of_finrank_end_eq_one h
  exact (irreducible_iff_isSimpleModule_asModule _).mp
    (isAbsolutelyIrreducible_baseChange_iff.mpr habs).isIrreducible

end Representation
