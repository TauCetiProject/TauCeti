/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Cocommutative
import TauCeti.Algebra.Coalgebra.Primitive.BaseChange

/-!
# Groups of multiplicative type and additive characters

An affine group `G` of finite type over a field `k` is of multiplicative type exactly when it is
commutative and has no nonzero homomorphism to the additive group `𝔾ₐ`. On the coordinate Hopf
algebra `H` of `G`, commutativity of `G` is cocommutativity of `H`, and the homomorphisms
`G → 𝔾ₐ` are the primitive elements of `H`, the elements `a` with `Δ a = a ⊗ 1 + 1 ⊗ a`.

The field `k` is arbitrary, and `G` need not be reduced or connected. For example the group
`αₚ` in characteristic `p` is commutative, and it is not of multiplicative type because its
coordinate function is primitive.

## Main declarations

* `TauCeti.multiplicativeTypeCommHopfAlgProperty_iff_isCocomm_and_skewPrimitive_one_eq_bot`: a
  finite-type commutative Hopf algebra over a field is of multiplicative type exactly when it is
  cocommutative and has no nonzero primitive element.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.18, the equivalence of (a) and (c).
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **An affine group of finite type over a field is of multiplicative type exactly when it is
commutative and has no nonzero additive character.** In terms of the coordinate Hopf algebra `H`:
it is cocommutative and has no nonzero primitive element. The field is arbitrary and `H` need not
be reduced. -/
theorem multiplicativeTypeCommHopfAlgProperty_iff_isCocomm_and_skewPrimitive_one_eq_bot :
    multiplicativeTypeCommHopfAlgProperty k H ↔
      Coalgebra.IsCocomm k H ∧ Coalgebra.skewPrimitive k (1 : H) 1 = ⊥ := by
  let K := AlgebraicClosure k
  rw [multiplicativeTypeCommHopfAlgProperty_iff, DiagonalizableGroup.groupLikeSpannedProperty_iff]
  -- The base change of `H` is carried by `K ⊗[k] H`.
  change Subcoalgebra.groupLikeSetSpan (R := K) (C := K ⊗[k] H) Set.univ = ⊤ ↔ _
  rw [Subcoalgebra.groupLikeSetSpan_eq_top_iff_isCocomm_and_skewPrimitive_one_eq_bot,
    Algebra.TensorProduct.one_def,
    Coalgebra.skewPrimitive_one_tmul_eq_bot_iff Bialgebra.counit_one Bialgebra.counit_one]
  refine and_congr_left fun _ ↦ ⟨fun hc ↦ Coalgebra.IsCocomm.of_baseChange (K := K) (h := hc),
    fun hc ↦ ?_⟩
  let _ := hc
  infer_instance

end TauCeti
