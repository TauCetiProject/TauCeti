/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Cartan decompositions over valuation rings

Let `D(X) → G` be a homomorphism from a diagonalizable group to an affine monoid scheme over a
commutative ring `k`. The main case is that `G` is an affine group over a field, for example `GLₙ`
with its diagonal torus
(`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`). Let `V` be a valuation
ring of a field `K`, and an algebra over `k`. The Cartan decomposition says that
`G(K) = G(V) D(X)(K) G(V)`. This file defines the property that this holds for all such `K` and
`V`.

The Hilbert–Mumford criterion is for an action of a group `G` of finite type on an affine scheme of
finite type over an algebraically closed field. If `X` is finitely generated, then this property is
the only other condition on `G`: the criterion does not ask that `G` is reductive. There a point of
`G(K)` describes a specialization in an orbit, and the decomposition replaces this point by a point
of the torus. The valuation rings are arbitrary, so the property covers also the valuations of rank
more than one.

## Main definitions

* `BialgHom.HasCartanDecomposition`: the Cartan decomposition over all valuation rings that are
  algebras over the base.

## Main results

* `BialgHom.hasCartanDecomposition_id`: a diagonalizable group has a Cartan decomposition.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972), §4.4, for
  real-valued valuations.
-/

public section

open WithConv

universe u v w

namespace BialgHom

variable {k : Type u} {H : Type v} {X : Type w} [CommSemiring k] [CommSemiring H]
  [Bialgebra k H] [CommGroup X]

/-- Let `π` present a homomorphism `D(X) → G = Spec H` from a diagonalizable group. The pair has a
**Cartan decomposition** if `G(K) = G(V) D(X)(K) G(V)` for each valuation subring `V` of a field `K`
such that `V` is an algebra over the base. The fields `K` are in the universe of `H`, which contains
the residue fields of `G`. -/
def HasCartanDecomposition (π : H →ₐc[k] MonoidAlgebra k X) : Prop :=
  ∀ (K : Type v) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (g : WithConv (H →ₐ[k] K)),
    ∃ (a b : WithConv (H →ₐ[k] V)) (d : WithConv (MonoidAlgebra k X →ₐ[k] K)),
      g = AlgHom.mapValue (IsScalarTower.toAlgHom k V K) a * mapDomain π d *
        AlgHom.mapValue (IsScalarTower.toAlgHom k V K) b

variable {π : H →ₐc[k] MonoidAlgebra k X}

theorem hasCartanDecomposition_iff :
    π.HasCartanDecomposition ↔
      ∀ (K : Type v) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
        [IsScalarTower k V K] (g : WithConv (H →ₐ[k] K)),
        ∃ (a b : WithConv (H →ₐ[k] V)) (d : WithConv (MonoidAlgebra k X →ₐ[k] K)),
          g = AlgHom.mapValue (IsScalarTower.toAlgHom k V K) a * mapDomain π d *
            AlgHom.mapValue (IsScalarTower.toAlgHom k V K) b :=
  Iff.rfl

/-- If the points of `D(X)` with values in fields give all points of `G`, then `D(X) → G` has a
Cartan decomposition. -/
theorem hasCartanDecomposition_of_surjective (h : ∀ (K : Type v) [Field K] [Algebra k K],
    Function.Surjective (mapDomain π : WithConv (MonoidAlgebra k X →ₐ[k] K) → _)) :
    π.HasCartanDecomposition :=
  fun K _ _ _ _ _ g ↦ by
    obtain ⟨d, rfl⟩ := h K g
    exact ⟨1, 1, d, by rw [map_one, one_mul, mul_one]⟩

/-- A diagonalizable group has a Cartan decomposition for itself. -/
theorem hasCartanDecomposition_id {k : Type u} [CommSemiring k] :
    (BialgHom.id k (MonoidAlgebra k X)).HasCartanDecomposition :=
  hasCartanDecomposition_of_surjective fun K _ _ g ↦ ⟨g, by simp⟩

end BialgHom
