/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Endomorphism
public import TauCeti.RepresentationTheory.BaseChange.Semisimple
public import TauCeti.RingTheory.SimpleModule.Endomorphism
-- Non-public: the irreducibility criterion for a semisimple representation with
-- one-dimensional intertwining space is used only inside the proof.
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute simplicity of Schurian simple modules under scalar extension

A simple module whose endomorphism ring is one-dimensional over the ground field
is *absolutely simple*: it stays simple after every scalar extension. This file
proves that statement for representations of a monoid over a perfect field: if
`ρ` is a finite-dimensional representation of a monoid `G` over a perfect field
`k`, the module `ρ.asModule` over the monoid algebra `k[G]` is simple, and its
endomorphism ring has dimension one over `k`, then for every field extension
`L` of `k` the base-changed module `(baseChange L ρ).asModule` is a simple
module over `L[G]`
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).

The proof separates into a general module-theoretic step and the scalar
extension inputs. The general step, now in
`TauCeti.RingTheory.SimpleModule.Endomorphism`: a nonzero semisimple module
over a ring `A` whose endomorphism ring has dimension one over a field `K`
acting compatibly is simple. Indeed, a one-dimensional endomorphism ring has
no idempotents other than `0` and `1`
(`TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self`), since every
endomorphism is then a scalar multiple of the identity and a scalar
idempotent in a field is `0` or `1`; and a nonzero semisimple module with no
nontrivial idempotent endomorphisms is simple
(`TauCeti.isSimpleModule_of_isSemisimpleModule_of_forall_idempotent_end`),
since the projection onto a complemented submodule along a complement would
be such an idempotent. The scalar extension inputs are that semisimplicity
of a representation over a perfect field is preserved by base change
(`Representation.isSemisimpleRepresentation_baseChange`, available here as
an instance for the base-changed representation) and that the
one-dimensionality of the endomorphism ring is preserved by base change
(`Representation.finrank_end_asModule_baseChange`, composed with the
one-dimensionality hypothesis and transported along
`IntertwiningMap.equivAlgEnd`); the assembly then applies the existing
criterion `Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one`
to the semisimple base change and concludes by
`Representation.irreducible_iff_isSimpleModule_asModule`.

The perfectness hypothesis cannot be dropped from this route: over an
imperfect field, scalar extension of a semisimple representation need not be
semisimple (see `TauCeti.RepresentationTheory.BaseChange.Semisimple`).

## Main results

* `TauCeti.eq_zero_or_eq_one_of_finrank_end_eq_one_of_mul_self`: a
  one-dimensional endomorphism ring has no idempotents other than `0` and `1`.
* `TauCeti.isSimpleModule_of_isSemisimpleModule_of_finrank_end_eq_one`: a
  semisimple module with a one-dimensional endomorphism ring is simple.
* `Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`:
  a Schurian simple representation over a perfect field stays simple under
  scalar extension to any field extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension of
  simple modules.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {k L G V : Type*} [Field k] [PerfectField k] [Field L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Absolute simplicity of a Schurian simple representation.** Let `ρ` be a
finite-dimensional representation of a monoid `G` over a perfect field `k`,
simple as a module over the monoid algebra `k[G]`, and suppose its
endomorphism ring over `k[G]` has dimension one over `k`. Then for every field
extension `L` of `k`, the base-changed representation `L ⊗[k] ρ` is simple as
a module over `L[G]`. -/
theorem isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    (ρ : Representation k G V) [IsSimpleModule k[G] ρ.asModule]
    (h : Module.finrank k (Module.End k[G] ρ.asModule) = 1) :
    IsSimpleModule L[G] (baseChange L ρ).asModule := by
  have hfin : Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 :=
    (finrank_end_asModule_baseChange ρ).trans h
  have hfin' : Module.finrank L (IntertwiningMap (baseChange L ρ) (baseChange L ρ)) = 1 := by
    rw [(IntertwiningMap.equivAlgEnd (baseChange L ρ)).toLinearEquiv.finrank_eq]
    exact hfin
  have hρ : ρ.IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr inferInstance
  have := hρ
  have : (baseChange L ρ).IsSemisimpleRepresentation := inferInstance
  exact (irreducible_iff_isSimpleModule_asModule _).mp
    (isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin')

end Representation
