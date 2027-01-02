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

More precisely, over commutative rings, free scalar extension commutes with the algebra of
self-intertwiners of a finitely generated representation
(`Representation.intertwiningMapBaseChangeAlgEquivOfFree`).

## Main definitions

* `Representation.intertwiningMapBaseChangeAlgEquivOfFree`: the isomorphism of `L`-algebras
  `L ⊗[K] End_G(ρ) ≃ End_G(L ⊗[K] ρ)`.

## Main results

* `Representation.finrank_end_asModule_baseChange`: the dimension of the endomorphism ring
  of a finite-dimensional representation is unchanged by scalar extension.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), Chapter 9: splitting fields and scalar extension of simple modules.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

section Free

variable {K L G V : Type*} [CommRing K] [CommRing L] [Algebra K L] [Module.Free K L] [Monoid G]
  [AddCommGroup V] [Module K V]

/-- **Free scalar extension commutes with the algebra of self-intertwiners** of a representation
that is finitely generated over the group algebra. This is
`Representation.intertwiningMapBaseChangeEquivOfFree`, which respects composition. -/
noncomputable def intertwiningMapBaseChangeAlgEquivOfFree (ρ : Representation K G V)
    [Module.Finite K[G] ρ.asModule] :
    L ⊗[K] IntertwiningMap ρ ρ ≃ₐ[L] IntertwiningMap (baseChange L ρ) (baseChange L ρ) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (intertwiningMapBaseChangeEquivOfFree ρ ρ)
    (fun a b f g ↦ IntertwiningMap.ext <| TensorProduct.AlgebraTensorModule.ext fun c v ↦ by
      simp [mul_smul, smul_comm a b])
    (by ext; simp)

/-- Scalar extension of the algebra of self-intertwiners sends a pure tensor `a ⊗ f` to
`a • (L ⊗ f)`. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquivOfFree_tmul (ρ : Representation K G V)
    [Module.Finite K[G] ρ.asModule] (a : L) (f : IntertwiningMap ρ ρ) :
    intertwiningMapBaseChangeAlgEquivOfFree ρ (a ⊗ₜ[K] f) = a • f.baseChange L :=
  intertwiningMapBaseChangeEquivOfFree_tmul ρ ρ a f

/-- The inverse of the scalar extension of the algebra of self-intertwiners sends a base-changed
intertwiner `L ⊗ f` to `1 ⊗ f`. -/
@[simp]
theorem intertwiningMapBaseChangeAlgEquivOfFree_symm_baseChange (ρ : Representation K G V)
    [Module.Finite K[G] ρ.asModule] (f : IntertwiningMap ρ ρ) :
    (intertwiningMapBaseChangeAlgEquivOfFree ρ).symm (f.baseChange L) = 1 ⊗ₜ[K] f := by
  rw [AlgEquiv.symm_apply_eq, intertwiningMapBaseChangeAlgEquivOfFree_tmul, one_smul]

end Free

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
