/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.CategoryTheory.Monoidal.CartanFamily
public import TauCeti.RingTheory.Flat.Semisimple
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Simple
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Generator
import TauCeti.CategoryTheory.Tannaka.Connected

/-!
# Finite type and connectedness from the irreducible comodules

Let `H` be a commutative Hopf algebra over a field `K`. Suppose that the affine group scheme
`Spec H` has a Cartan family `S : M → FGComoduleCat K H` (`TauCeti.IsCartanFamily`): the `S μ`
represent each isomorphism class of simple finite-dimensional representations exactly once, every
finite-dimensional representation is a finite direct sum of members, and `S (μ + ν)` is a
constituent of `S μ ⊗ S ν`.

* If `M` is finitely generated, `Spec H` is of finite type. This also holds for noncommutative `H`,
  in the sense that `H` is a finitely generated algebra.
* If the multiples of every nonzero `μ : M` are pairwise distinct, `Spec H` is geometrically
  connected.

Both statements hold over every field.

The hypotheses on `M` are used. The representations of an infinite product of copies of `𝔾ₘ` form a
Cartan family indexed by an infinite direct sum of copies of `ℤ`, and this group is not of finite
type. The representations of `ℤ/2` over a field of characteristic other than two form a Cartan
family indexed by `ℤ/2`, and this group is not connected. The same group shows that the members must
be pairwise nonisomorphic: the powers `sgn ^ n` of the sign representation are indexed by `ℕ`.

## Main results

* `TauCeti.IsCartanFamily.finiteType`: finite type.
* `TauCeti.IsCartanFamily.geometricallyConnected`: geometric connectedness.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.20 and Corollary 2.22.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

-- Over a field every module is flat, so finite comodules form an abelian category.
attribute [local instance] Module.Flat.of_isSemisimpleRing

variable {K : Type u} [Field K] {M : Type*}

namespace IsCartanFamily

/-- **Finite type from finitely many weights.** If the finite-dimensional comodules over a Hopf
algebra `H`, not necessarily commutative, have a Cartan family indexed by a finitely generated `M`,
then `H` is a finitely generated algebra. For commutative `H` this says that the affine group scheme
`Spec H` is of finite type. -/
theorem finiteType {H : Type u} [Ring H] [HopfAlgebra K H] {S : M → FGComoduleCat.{u, u, u} K H}
    [Add M] [IsAddFG M] (hS : IsCartanFamily S) : Algebra.FiniteType K H :=
  FGComoduleCat.finiteType_iff_exists_isTensorGenerator.2 hS.exists_isTensorGenerator

/-- **Connectedness from weights of infinite order.** If the representations of an affine group
scheme form a Cartan family indexed by `M`, and the multiples of every nonzero element of `M` are
pairwise distinct, the group is geometrically connected. -/
theorem geometricallyConnected {H : Type u} [CommRing H] [HopfAlgebra K H]
    {S : M → FGComoduleCat.{u, u, u} K H} [AddMonoid M] (hS : IsCartanFamily S)
    (hM : ∀ μ : M, μ ≠ 0 → Function.Injective fun n : ℕ ↦ n • μ) :
    geometricallyConnectedCommHopfAlgProperty K (CommHopfAlgCat.of K H) :=
  have := Tannaka.connectedSpace_primeSpectrum_of_forall_not_tensorLE_subquotientHull K H
    (CategoryTheory.Equivalence.refl (C := FGComoduleCat.{u, u, u} K H))
    fun X hX _ ↦ hX (hS.isSumOfUnits_of_tensorLE hM X)
  geometricallyConnectedCommHopfAlgProperty.of_connectedSpace K _

end IsCartanFamily

end TauCeti
