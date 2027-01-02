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

In particular, by `Representation.finrank_end_asModule_baseChange`, `ρ` has a
one-dimensional endomorphism ring if and only if its base change does: the Schurian condition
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
* `Representation.algebraMap_intertwiningMap_surjective_of_baseChange`: if the endomorphisms of a
  base-changed representation are scalars, then so are those of the representation. The space may
  have infinite dimension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), Chapter 9: splitting fields and scalar extension of simple modules.
-/

public section

open scoped MonoidAlgebra

namespace Representation

/-- **Descent of scalar endomorphisms.** Let `L` be a commutative algebra over a commutative
semiring `k` with a `k`-linear functional `φ` such that `φ 1 = 1`, for instance a nonzero algebra
over a field. If every endomorphism of the base change of `ρ` to `L` is a scalar of `L`, then every
endomorphism of `ρ` is a scalar of `k`. -/
theorem algebraMap_intertwiningMap_surjective_of_baseChange {k L G V : Type*} [CommSemiring k]
    [CommSemiring L] [Algebra k L] [Monoid G] [AddCommMonoid V] [Module k V]
    {ρ : Representation k G V} {φ : Module.Dual k L} (hφ : φ 1 = 1)
    (h : Function.Surjective
      (algebraMap L (IntertwiningMap (ρ.baseChange L) (ρ.baseChange L)))) :
    Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) := fun f ↦ by
  obtain ⟨c, hc⟩ := h (f.baseChange L)
  refine ⟨φ c, DFunLike.ext _ _ fun v ↦ ?_⟩
  -- contract both sides of `c • (1 ⊗ v) = 1 ⊗ f v` with `φ`
  simpa [TensorProduct.smul_tmul', hφ] using congr(($hc).contract φ v)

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

end Representation
