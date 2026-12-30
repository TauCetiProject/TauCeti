/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.CartanFamily
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiniteSemisimple

/-!
# Recognising a reductive group from its irreducible representations

Let `H` be the coordinate algebra of an affine group scheme of finite type over a field `K` of
characteristic zero. Suppose that `Spec H` has a Cartan family `S : M → FGComoduleCat K H`
(`TauCeti.IsCartanFamily`): the `S μ` represent each isomorphism class of simple finite-dimensional
representations exactly once, every finite-dimensional representation is a finite direct sum of
members, and `S (μ + ν)` is a constituent of `S μ ⊗ S ν`. If the multiples of every nonzero `μ : M`
are pairwise distinct, `Spec H` is reductive. It is connected by
`TauCeti.IsCartanFamily.geometricallyConnected`, and its representations are semisimple.

Simplicity of the members is used: the Jordan blocks of the additive group in characteristic zero,
indexed by `ℕ`, satisfy all the other conditions of a Cartan family, and the additive group is not
reductive.

## Main results

* `TauCeti.IsCartanFamily.reductive`: reductivity in characteristic zero.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.23.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

-- Over a field every module is flat, so finite comodules form an abelian category.
attribute [local instance] Module.Flat.of_isSemisimpleRing

variable {K : Type u} [Field K] {M : Type*}

namespace IsCartanFamily

/-- **Reductivity from the weights.** Let `H` be the coordinate algebra of an affine group scheme of
finite type over a field of characteristic zero. If its representations form a Cartan family indexed
by `M`, and the multiples of every nonzero element of `M` are pairwise distinct, the group is
reductive. -/
theorem reductive [CharZero K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} [AddMonoid M]
    {S : M → FGComoduleCat.{u, u, u} K H} (hS : IsCartanFamily S)
    (hM : ∀ μ : M, μ ≠ 0 → Function.Injective fun n : ℕ ↦ n • μ) :
    reductiveCommHopfAlgProperty K H :=
  (reductiveCommHopfAlgProperty_iff_linearlyReductive H (hS.geometricallyConnected hM)).2 <|
    (linearlyReductiveCommHopfAlgProperty_iff K H.obj).2 <|
      Coalgebra.isLinearlyReductive_iff_isFiniteSemisimpleCategory.2 hS.isFiniteSemisimpleCategory

end IsCartanFamily

end TauCeti
