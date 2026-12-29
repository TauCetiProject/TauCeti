/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.GroupWithZero.TruncatedPowers
public import TauCeti.Algebra.MonoidAlgebra.Pointed.Basic

/-!
# Truncated polynomial algebras as pointed monoid algebras

Let `k` be a commutative ring and `e` a natural number. The truncated polynomial algebra
`k[X] / (X ^ e)` is the pointed monoid algebra of the monoid with zero `Π_e = {0, 1, x, …, x^(e-1)}`
(`TauCeti.TruncatedPowerMonoid`): both have the same universal property.

## Main definitions

* `TauCeti.TruncatedPowerMonoid.pointedMonoidAlgebraEquiv`: `k(Π_e) ≃ k[X] / (X ^ e)`.

## References

* M. Speirs, *On the K-theory of truncated polynomial algebras, revisited*,
  [arXiv:1901.10602](https://arxiv.org/abs/1901.10602).
-/

public section

noncomputable section

universe u

namespace TauCeti.TruncatedPowerMonoid

variable (e : ℕ) (k : Type*) [CommRing k]

private theorem root_pow_eq_zero : AdjoinRoot.root (Polynomial.X ^ e : Polynomial k) ^ e = 0 := by
  simpa using AdjoinRoot.eval₂_root (Polynomial.X ^ e : Polynomial k)

/-- **Truncated polynomial algebras.** The pointed monoid algebra of `Π_e` is the truncated
polynomial algebra `k[X] / (X ^ e)`. -/
def pointedMonoidAlgebraEquiv :
    PointedMonoidAlgebra k (TruncatedPowerMonoid.{u} e) ≃ₐ[k]
      AdjoinRoot (Polynomial.X ^ e : Polynomial k) :=
  AlgEquiv.ofAlgHom
    (PointedMonoidAlgebra.lift k _ _ (lift (AdjoinRoot.root _) (root_pow_eq_zero e k)))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) (PointedMonoidAlgebra.of k _ X) (by
      simp [← map_pow, X_pow_self]))
    (AdjoinRoot.algHom_ext (by simp))
    (PointedMonoidAlgebra.algHom_ext' <| hom_ext <| by simp)

/-- The isomorphism `pointedMonoidAlgebraEquiv` sends the generator of `Π_e` to the class of the
variable. -/
@[simp]
theorem pointedMonoidAlgebraEquiv_of_X :
    pointedMonoidAlgebraEquiv e k (PointedMonoidAlgebra.of k _ (X : TruncatedPowerMonoid.{u} e)) =
      AdjoinRoot.root _ := by
  simp [pointedMonoidAlgebraEquiv]

/-- The inverse of `pointedMonoidAlgebraEquiv` sends the class of the variable to the generator of
`Π_e`. -/
@[simp]
theorem pointedMonoidAlgebraEquiv_symm_root :
    (pointedMonoidAlgebraEquiv e k).symm (AdjoinRoot.root _) =
      PointedMonoidAlgebra.of k _ (X : TruncatedPowerMonoid.{u} e) := by
  rw [AlgEquiv.symm_apply_eq, pointedMonoidAlgebraEquiv_of_X]

end TauCeti.TruncatedPowerMonoid
