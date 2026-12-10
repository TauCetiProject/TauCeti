/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Inverse conversion between additive and multiplicative monoid algebras

The inverses of Mathlib's algebra and bialgebra equivalences induced by `Multiplicative`
send a monomial at `m` to the monomial at `m.toAdd`, with the same coefficient.

The bialgebra equivalence is natural in the monoid: it intertwines reindexing along an additive
equivalence `e` with reindexing along `AddEquiv.toMultiplicative e`
(`AddMonoidAlgebra.toMultiplicativeBialgEquiv_comp_domCongrBialgEquiv`).
-/

public section

namespace AddMonoidAlgebra

variable {R A M : Type*} [CommSemiring R] [Semiring A] [AddMonoid M]

/-- The inverse algebra equivalence induced by `Multiplicative` preserves monomials. -/
@[simp]
theorem toMultiplicativeAlgEquiv_symm_single [Algebra R A] (m : Multiplicative M) (a : A) :
    (toMultiplicativeAlgEquiv R A M).symm (MonoidAlgebra.single m a) = single m.toAdd a := by
  rw [AlgEquiv.symm_apply_eq, toMultiplicativeAlgEquiv_single, ofAdd_toAdd]

/-- The inverse bialgebra equivalence induced by `Multiplicative` preserves monomials. -/
@[simp]
theorem toMultiplicativeBialgEquiv_symm_single [Bialgebra R A] (m : Multiplicative M) (a : A) :
    (toMultiplicativeBialgEquiv R A M).symm (MonoidAlgebra.single m a) = single m.toAdd a := by
  -- The bialgebra equivalence is built with `BialgEquiv.ofAlgEquiv`, retaining the inverse
  -- function of `toMultiplicativeAlgEquiv`.
  exact toMultiplicativeAlgEquiv_symm_single (R := R) m a

/-- The bialgebra equivalence induced by `Multiplicative` intertwines reindexing along an additive
equivalence `e` with reindexing along the multiplicative equivalence
`AddEquiv.toMultiplicative e`. -/
theorem toMultiplicativeBialgEquiv_comp_domCongrBialgEquiv [Bialgebra R A] {N : Type*}
    [AddMonoid N] (e : M ≃+ N) :
    (toMultiplicativeBialgEquiv R A N).toBialgHom.comp (domCongrBialgEquiv R A e).toBialgHom =
      (MonoidAlgebra.domCongrBialgEquiv R A (AddEquiv.toMultiplicative e)).toBialgHom.comp
        (toMultiplicativeBialgEquiv R A M).toBialgHom := by
  refine BialgHom.ext fun x ↦ ?_
  induction x using induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | single m a =>
    -- Both sides are the monomial at `ofAdd (e m)`.
    simp [domCongrBialgEquiv, MonoidAlgebra.domCongrBialgEquiv]

end AddMonoidAlgebra
