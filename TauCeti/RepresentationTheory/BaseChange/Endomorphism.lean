/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Intertwiner

/-!
# Endomorphism rings of representations under scalar extension

Scalar extension does not change the dimension of the endomorphism ring of a
finite-dimensional representation: for a representation `ρ` of a monoid `G` over a field `k`
and a nonzero commutative `k`-algebra `L`, the endomorphism ring of the base-changed representation
`L ⊗[k] ρ`, as a module over the group algebra `L[G]`, has the same dimension over `L` as
the endomorphism ring of `ρ` has over `k`
(`Representation.finrank_end_asModule_baseChange`).

In particular, `ρ` has a one-dimensional endomorphism ring if and only if its base change
does (`Representation.finrank_end_asModule_baseChange_eq_one_iff`): the Schurian condition
of having a one-dimensional endomorphism ring is preserved and reflected by every nonzero
commutative `k`-algebra. (This condition alone does not imply simplicity for a general monoid
representation; for a simple module it is the endomorphism-ring half of absolute
simplicity.) Applied to a simple module, this is the endomorphism comparison for scalar
extension of simple modules: the scalar extension of a simple module with endomorphism
ring `k` still has endomorphism ring of dimension one, over any nonzero commutative
`k`-algebra.

## Main results

* `Representation.finrank_end_asModule_baseChange`: the dimension of the endomorphism ring
  of a finite-dimensional representation is unchanged by scalar extension.
* `Representation.finrank_end_asModule_baseChange_eq_one_iff`: a finite-dimensional
  representation has a one-dimensional endomorphism ring if and only if its base change
  to any nonzero commutative `k`-algebra does.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), Chapter 9: splitting fields and scalar extension of simple modules.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k L G V : Type*} [Field k] [CommRing L] [Nontrivial L] [Algebra k L] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Scalar extension preserves the dimension of the endomorphism ring.** For a
finite-dimensional representation `ρ` of a monoid `G` over a field `k` and a nonzero
commutative `k`-algebra `L`, the endomorphism ring of the base-changed representation, as a
module over `L[G]`, has the same dimension over `L` as the endomorphism ring of `ρ` has
over `k`. -/
theorem finrank_end_asModule_baseChange (ρ : Representation k G V) :
    Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) =
      Module.finrank k (Module.End k[G] ρ.asModule) := by
  rw [← (IntertwiningMap.equivAlgEnd (baseChange L ρ)).toLinearEquiv.finrank_eq,
    ← (IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq]
  exact finrank_intertwiningMap_baseChange ρ ρ

/-- **The Schurian condition is preserved and reflected by scalar extension.** A
finite-dimensional representation of a monoid over a field has a one-dimensional
endomorphism ring if and only if its base change to any nonzero commutative `k`-algebra
does. For a simple representation this is the endomorphism-ring half of absolute simplicity;
the condition on its own does not imply simplicity. -/
theorem finrank_end_asModule_baseChange_eq_one_iff (ρ : Representation k G V) :
    Module.finrank L (Module.End L[G] (baseChange L ρ).asModule) = 1 ↔
      Module.finrank k (Module.End k[G] ρ.asModule) = 1 := by
  rw [finrank_end_asModule_baseChange]

end Representation
