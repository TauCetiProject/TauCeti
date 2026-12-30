/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.GroupWithZero.TruncatedPolynomial
public import TauCeti.Algebra.MonoidAlgebra.Pointed.Basic

/-!
# The truncated polynomial algebra as a pointed monoid algebra

Let `k` be a commutative ring and `e : ℕ`. The truncated polynomial algebra `k[x]/(x^e)`, written
`AdjoinRoot (X ^ e)`, is the pointed monoid algebra `k(Π_e)` of the monoid with zero
`Π_e = {0, 1, x, …, x^(e-1)}` (`TauCeti.TruncatedPolynomialMonoid`): both are the free commutative
`k`-algebra on an element whose `e`-th power vanishes. The reduced cyclic bar construction of `Π_e`,
and through it the topological Hochschild homology of `k[x]/(x^e)`, is built from this monoid with
zero. Over a nontrivial ring `k(Π_e)` is free of rank `e`: the basis of the nonzero elements
of `Π_e` is `1, x, …, x^(e-1)`.

## Main definitions

* `TauCeti.TruncatedPolynomialMonoid.adjoinRootEquiv`: the isomorphism `k[x]/(x^e) ≃ k(Π_e)`.

## Main results

* `TauCeti.TruncatedPolynomialMonoid.finrank_pointedMonoidAlgebra`: `k(Π_e)` has rank `e`.

## References

* L. Hesselholt, I. Madsen, *Cyclic polytopes and the K-theory of truncated polynomial algebras*,
  Invent. Math. 130 (1997), 73–97.
-/

public section

noncomputable section

namespace TauCeti.TruncatedPolynomialMonoid

variable (k : Type*) [CommRing k] (e : ℕ)

/-- **The truncated polynomial algebra.** The algebra `k[x]/(x^e)` is the pointed monoid algebra of
`Π_e`, with the root `x` corresponding to the generator of `Π_e`. -/
def adjoinRootEquiv :
    AdjoinRoot ((Polynomial.X : Polynomial k) ^ e) ≃ₐ[k]
      PointedMonoidAlgebra k (TruncatedPolynomialMonoid e) :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (PointedMonoidAlgebra.of k _ X) <| by
      rw [Polynomial.eval₂_X_pow, ← map_pow, X_pow_self, map_zero])
    (PointedMonoidAlgebra.lift k _ _ <| lift ⟨AdjoinRoot.root _, by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]⟩)
    (PointedMonoidAlgebra.algHom_ext' <| hom_ext <| by
      simp [AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_root])
    (AdjoinRoot.algHom_ext <| by simp [AdjoinRoot.coe_liftAlgHom, AdjoinRoot.lift_root])

variable {k e}

/-- The isomorphism `adjoinRootEquiv` sends the root `x` to the generator of `Π_e`. -/
@[simp]
theorem adjoinRootEquiv_root :
    adjoinRootEquiv k e (AdjoinRoot.root _) = PointedMonoidAlgebra.of k _ X := by
  rw [adjoinRootEquiv, AlgEquiv.ofAlgHom_apply, AdjoinRoot.coe_liftAlgHom]
  exact AdjoinRoot.lift_root _

/-- The inverse of `adjoinRootEquiv` sends an element `xⁱ` of `Π_e` to the `i`-th power of the
root. -/
@[simp]
theorem adjoinRootEquiv_symm_of (a : TruncatedPolynomialMonoid e) :
    (adjoinRootEquiv k e).symm (PointedMonoidAlgebra.of k _ a) =
      AdjoinRoot.root _ ^ a.exponent := by
  rw [AlgEquiv.symm_apply_eq, map_pow, adjoinRootEquiv_root, ← map_pow, X_pow_exponent]

/-- The inverse of `adjoinRootEquiv` sends the generator of `Π_e` to the root `x`. -/
@[simp high]
theorem adjoinRootEquiv_symm_of_X :
    (adjoinRootEquiv k e).symm (PointedMonoidAlgebra.of k _ X) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootEquiv_root]

/-- **The rank of `k(Π_e)`.** Over a nontrivial ring the pointed monoid algebra of `Π_e` is free
of rank `e`, with basis the nonzero elements `1, x, …, x^(e-1)` of `Π_e`. -/
theorem finrank_pointedMonoidAlgebra [Nontrivial k] :
    Module.finrank k (PointedMonoidAlgebra k (TruncatedPolynomialMonoid e)) = e := by
  rw [Module.finrank_eq_card_basis (PointedMonoidAlgebra.basis k _), card_subtype_ne_zero]

end TauCeti.TruncatedPolynomialMonoid
