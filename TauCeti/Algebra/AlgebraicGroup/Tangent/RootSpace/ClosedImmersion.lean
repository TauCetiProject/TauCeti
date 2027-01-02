/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.Group.AddSubgroup.ToIntSubmodule

/-!
# Tori which are closed subgroups by their adjoint weights

Let `G` be an affine group over a field whose cotangent space at the identity is finite-dimensional,
and let `T → G` be a homomorphism from a split torus. If the characters of `T` that occur in the Lie
algebra of `G` generate the character group, then `T → G` is a closed immersion. This file states
this for the characters of a root datum whose roots span them, as for the maximal torus of an
adjoint group.

## Main results

* `BialgHom.surjective_of_rootSpan_eq_top`: if the roots span the characters of `T` and the negative
  simple roots are weights of `T` on the Lie algebra, then `T → G` is a closed immersion.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c and §21.a.
-/

public section

open TauCeti Derivation

/-- **The torus of an adjoint group is a closed subgroup**, over a field: if the roots span the
characters of `T` and the weight space `𝔤_{-αᵢ}` is nonzero for every simple root `αᵢ`, then `T → G`
is a closed immersion. -/
theorem BialgHom.surjective_of_rootSpan_eq_top {k H ι M N : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] [AddCommGroup M]
    [AddCommGroup N] {P : RootDatum ι M N} {b : P.Base}
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
    (he : ∀ i ∈ b.support, adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))) ≠ ⊥)
    (hspan : P.rootSpan ℤ = ⊤) : Function.Surjective π := by
  let _ : Comodule k H (Module.Dual k (Bialgebra.CotangentSpace k H)) := adjointComodule
  refine surjective_of_closure_setOf_weightSpace_ne_bot_eq_top
    (V := Module.Dual k (Bialgebra.CotangentSpace k H)) (top_unique ?_)
  rw [← Subgroup.closure_preimage_toAdd_eq_top_iff.mpr (b.span_root_support.trans hspan),
    Subgroup.closure_le]
  rintro x ⟨i, hi, hx⟩
  obtain rfl : Multiplicative.ofAdd (P.root i) = x := congrArg Multiplicative.ofAdd hx
  refine inv_mem_iff.mp (Subgroup.subset_closure ?_)
  rw [Set.mem_ofPred, ← adjointWeightSpace_eq_weightSpace, ← ofAdd_neg]
  exact he i hi
