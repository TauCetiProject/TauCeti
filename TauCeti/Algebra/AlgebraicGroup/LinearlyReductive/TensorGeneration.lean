/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.TensorGeneration

/-!
# Tensor generation from a faithful representation

Let `V` be a faithful finite-dimensional representation of a linearly reductive group `G` over a
field `k`. The matrix coefficients of `V ⊕ Vᵛ` generate the coordinate ring. So for every
commutative `k`-algebra `A`, the representations of `G` over `A` on finite projective modules are
the retracts of finite sums of tensor powers of `A ⊗[k] (V ⊕ Vᵛ)`.

In characteristic zero the group of finite type `G` is linearly reductive when its geometric
identity component is reductive. So `G` can be disconnected, for example the semidirect product of a
connected reductive group with a finite group. This covers the L-group of a reductive group, with a
finite quotient of the Galois group, over every coefficient algebra that contains `ℚ`.

## Main results

* `TauCeti.Comodule.IsFaithful.tensorPowRetractHull_baseChange_prod_dual`: tensor generation by
  `V ⊕ Vᵛ` over every commutative `k`-algebra.
* `TauCeti.exists_forall_tensorPowRetractHull_baseChange_obj_of_reductive_identityComponent`: one
  representation that generates over every commutative `k`-algebra, for a group whose geometric
  identity component is reductive.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1.
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20.
-/

public section

open CategoryTheory TauCeti.FGComoduleCat
open scoped TensorProduct

namespace TauCeti

universe u

section Faithful

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {V : Type u} [AddCommGroup V]
  [Module k V] [Module.Finite k V] [Comodule k H V]

attribute [local instance] Comodule.dual Comodule.Prod

/-- **Tensor generation from a faithful representation.** Let `V` be a faithful finite-dimensional
representation of a linearly reductive group over `k`. For every commutative `k`-algebra `A` in the
universe of `k`, the representations over `A` on finite projective modules are the retracts of
finite sums of tensor powers of `A ⊗[k] (V ⊕ Vᵛ)`. -/
theorem Comodule.IsFaithful.tensorPowRetractHull_baseChange_prod_dual
    (hV : IsFaithful (k := k) (H := H) (V := V))
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (A : Type u) [CommRing A] [Algebra k A] :
    tensorPowRetractHull ((FGComoduleCat.baseChange k H A).obj
        (FGComoduleCat.of (R := k) (C := H) (V × Module.Dual k V))) =
      isProjective A (A ⊗[k] H) := by
  -- By definition, the carrier of `FGComoduleCat.of (V × Module.Dual k V)` is
  -- `V × Module.Dual k V`.
  have hU : matrixCoefficientSubalgebra (R := k) (C := H)
      (M := FGComoduleCat.of (R := k) (C := H) (V × Module.Dual k V)) = ⊤ :=
    (isFaithful_iff_matrixCoefficientSubalgebra_prod_dual_eq_top (Module.finBasis k V)).mp hV
  exact hH.tensorPowRetractHull_baseChange_obj hU A

end Faithful

/-- **A tensor generator for a disconnected reductive group.** Let `G` be an affine group of finite
type over a field `k` of characteristic zero whose geometric identity component is reductive. There
is one finite-dimensional representation `U` of `G` such that for every commutative `k`-algebra `A`
in the universe of `k`, the representations of `G` over `A` on finite projective modules are the
retracts of finite sums of tensor powers of `A ⊗[k] U`. -/
theorem exists_forall_tensorPowRetractHull_baseChange_obj_of_reductive_identityComponent
    {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (h : reductiveCommHopfAlgProperty (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))) :
    ∃ U : FGComoduleCat.{u, u, u} k H, ∀ (A : Type u) [CommRing A] [Algebra k A],
      tensorPowRetractHull ((baseChange k H A).obj U) = isProjective A (A ⊗[k] H) :=
  ((linearlyReductiveCommHopfAlgProperty_iff k H.obj).mp
    ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent
      H).mpr h)).exists_forall_tensorPowRetractHull_baseChange_obj

end TauCeti
