/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Bialgebra equivalences of monoid algebras on monomials

The inverses of Mathlib's algebra and bialgebra equivalences induced by `Multiplicative`
send a monomial at `m` to the monomial at `m.toAdd`, with the same coefficient.

The reindexing bialgebra equivalence along an equivalence `e` of monoids sends the monomial at
`m` to the monomial at `e m` (`MonoidAlgebra.domCongrBialgEquiv_single` and
`AddMonoidAlgebra.domCongrBialgEquiv_single`). Its underlying algebra homomorphism is that of the
reindexing algebra equivalence (`MonoidAlgebra.domCongrBialgEquiv_toAlgHom` and
`AddMonoidAlgebra.domCongrBialgEquiv_toAlgHom`), and for coefficients in the base ring its
underlying bialgebra homomorphism is `mapDomainBialgHom`
(`MonoidAlgebra.domCongrBialgEquiv_toBialgHom` and
`AddMonoidAlgebra.domCongrBialgEquiv_toBialgHom`).

The bialgebra equivalence is natural in the monoid: it intertwines reindexing along an additive
equivalence `e` with reindexing along `AddEquiv.toMultiplicative e`
(`AddMonoidAlgebra.toMultiplicativeBialgEquiv_comp_domCongrBialgEquiv`).
-/

public section

namespace MonoidAlgebra

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Monoid M] [Monoid N]

/-- Reindexing along an equivalence `e` of monoids sends the monomial at `m` to the monomial
at `e m`, with the same coefficient. -/
@[to_additive (attr := simp) (dont_translate := R A)
/-- Reindexing along an equivalence `e` of additive monoids sends the monomial at `m` to the
monomial at `e m`, with the same coefficient. -/]
theorem domCongrBialgEquiv_single (e : M ≃* N) (m : M) (a : A) :
    domCongrBialgEquiv R A e (single m a) = single (e m) a := by
  -- The bialgebra equivalence is built with `BialgEquiv.ofAlgEquiv`, retaining the function of
  -- `domCongr`.
  exact domCongr_single (R := R) e m a

/-- The algebra homomorphism underlying reindexing as a bialgebra equivalence is that underlying
reindexing as an algebra equivalence. -/
@[to_additive (attr := simp) (dont_translate := R A)
/-- The algebra homomorphism underlying reindexing as a bialgebra equivalence is that underlying
reindexing as an algebra equivalence. -/]
theorem domCongrBialgEquiv_toAlgHom (e : M ≃* N) :
    (domCongrBialgEquiv R A e).toBialgHom.toAlgHom = (domCongr R A e).toAlgHom :=
  -- The bialgebra equivalence is built with `BialgEquiv.ofAlgEquiv` from `domCongr`.
  (rfl)

/-- For coefficients in the base ring, reindexing along an equivalence is the bialgebra homomorphism
`mapDomainBialgHom` of the underlying monoid homomorphism. -/
-- Not a `simp` lemma: `domCongrBialgEquiv_toAlgHom` rewrites a term containing its left side.
@[to_additive (dont_translate := R)
/-- For coefficients in the base ring, reindexing along an equivalence is the bialgebra homomorphism
`mapDomainBialgHom` of the underlying additive monoid homomorphism. -/]
theorem domCongrBialgEquiv_toBialgHom (e : M ≃* N) :
    (domCongrBialgEquiv R R e).toBialgHom = mapDomainBialgHom R e.toMonoidHom := by
  refine bialgHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
  rw [BialgEquiv.coe_toBialgHom, domCongrBialgEquiv_single, mapDomainBialgHom_single,
    MulEquiv.coe_toMonoidHom]

end MonoidAlgebra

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
    simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, domCongrBialgEquiv_single,
      toMultiplicativeBialgEquiv_single, MonoidAlgebra.domCongrBialgEquiv_single,
      AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd]

end AddMonoidAlgebra
