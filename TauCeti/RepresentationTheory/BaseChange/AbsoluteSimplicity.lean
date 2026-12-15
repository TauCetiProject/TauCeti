/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
-- Private: the intertwiner/endomorphism comparison is used only inside a proof.
import TauCeti.RepresentationTheory.AsAlgebraHom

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
`IntertwiningMap ρ ρ`: a one-dimensional space is spanned by `1`, so every
intertwiner is a scalar, that is, `algebraMap k (IntertwiningMap ρ ρ)` is
surjective. Jacobson density in spanning form
(`Representation.span_range_eq_top_of_algebraMap_intertwiningMap_surjective`,
over any field) then says the operators `ρ g` span `Module.End k V`, which is
`ρ.IsAbsolutelyIrreducible`; absolute irreducibility is invariant under
extension of scalars (`Representation.isAbsolutelyIrreducible_baseChange_iff`),
and an absolutely irreducible representation is irreducible, hence simple as a
module over the monoid algebra. No perfectness hypothesis is needed: the
density route never asks scalar extension to preserve semisimplicity.

## Main results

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
  have hirr : ρ.IsIrreducible :=
    (irreducible_iff_isSimpleModule_asModule ρ).mpr inferInstance
  have : Nontrivial V := hirr.nontrivial
  have hid : (1 : IntertwiningMap ρ ρ) ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact fun h0 ↦ hv (by simpa using congrArg (fun f : IntertwiningMap ρ ρ ↦ f v) h0)
  have hfin : Module.finrank k (IntertwiningMap ρ ρ) = 1 := by
    rw [(IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq]
    exact h
  have hsurj : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) := by
    intro f
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hid).mp hfin f
    exact ⟨c, by rw [IntertwiningMap.algebraMap_apply]; exact hc⟩
  have habs : ρ.IsAbsolutelyIrreducible :=
    ⟨hirr.finrank_pos, span_range_eq_top_of_algebraMap_intertwiningMap_surjective hirr hsurj⟩
  exact (irreducible_iff_isSimpleModule_asModule _).mp
    (isAbsolutelyIrreducible_baseChange_iff.mpr habs).isIrreducible

end Representation
