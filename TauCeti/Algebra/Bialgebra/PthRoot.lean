/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Coalgebra.GroupLike
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.Algebra.CharP.Lemmas

/-!
# `p`-th roots of group-like and primitive elements

Let `A` be a commutative bialgebra over a commutative ring `R` of prime characteristic `p`, and
suppose that `A ⊗[R] A` is reduced. The `p`-th power map of a reduced ring in which `p` vanishes is
an injective ring homomorphism (`TauCeti.powRingHom_injective`), and it commutes with the
comultiplication. So a `p`-th root of a group-like element is group-like, and a `p`-th root of a
primitive element is primitive.

Contravariantly, let `G` be an affine group with `G × G` reduced. A function on `G` whose `p`-th
power is a character `G → 𝔾ₘ` is a character, and a function whose `p`-th power is a homomorphism
`G → 𝔾ₐ` is a homomorphism.

## Main declarations

* `IsGroupLikeElem.of_pow`: a `p`-th root of a group-like element is group-like.
* `Bialgebra.IsPrimitiveElem.of_pow`: a `p`-th root of a primitive element is primitive.
-/

public section

open TauCeti
open scoped TensorProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A] (p : ℕ) [Fact p.Prime] [CharP R p]
  [IsReduced (A ⊗[R] A)] {a : A}

/-- In characteristic `p`, a `p`-th root of a group-like element is group-like, if the tensor square
of the bialgebra is reduced. -/
theorem IsGroupLikeElem.of_pow (h : IsGroupLikeElem R (a ^ p)) : IsGroupLikeElem R a where
  counit_eq_one := by
    -- The unit `R → A ⊗[R] A` has a retraction, so `R` is reduced as well.
    have : IsReduced R := isReduced_of_injective (algebraMap R (A ⊗[R] A)) <|
      Function.LeftInverse.injective
        ((Bialgebra.counitAlgHom R A).comp (Algebra.TensorProduct.lmul' R)).commutes
    refine powRingHom_injective (CharP.cast_eq_zero R p) ?_
    rw [powRingHom_apply, map_one, ← Bialgebra.counit_pow, h.counit_eq_one]
  comul_eq_tmul_self := powRingHom_injective
      (natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) (A ⊗[R] A)) <| by
    rw [powRingHom_apply, powRingHom_apply, ← Bialgebra.comul_pow, h.comul_eq_tmul_self,
      Algebra.TensorProduct.tmul_pow]

/-- In characteristic `p`, a `p`-th root of a primitive element is primitive, if the tensor square
of the bialgebra is reduced. -/
theorem Bialgebra.IsPrimitiveElem.of_pow (h : Bialgebra.IsPrimitiveElem R (a ^ p)) :
    Bialgebra.IsPrimitiveElem R a := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  refine powRingHom_injective (natCast_eq_zero_of_algebra (CharP.cast_eq_zero R p) (A ⊗[R] A)) ?_
  rw [map_add, powRingHom_apply, powRingHom_apply, powRingHom_apply, ← Bialgebra.comul_pow,
    h.comul_eq_tmul_add_tmul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow]
