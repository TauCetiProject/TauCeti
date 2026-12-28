/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.Quotient
public import TauCeti.RingTheory.Ideal.Commutator

import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# The abelianization of a Hopf algebra

The commutator ideal of a bialgebra `H` over a commutative ring is a coideal, and for a Hopf
algebra it is a Hopf ideal. Hence `H ⧸ TauCeti.commutatorIdeal H` is a commutative bialgebra, resp.
a commutative Hopf algebra: the abelianization of `H`.

A bialgebra morphism from `H` to a commutative bialgebra factors through the abelianization by
`Bialgebra.Quotient.liftBialgHom` and `RingHom.commutatorIdeal_le_ker`, uniquely by
`Bialgebra.Quotient.liftBialgHom_unique`. For points with values in a commutative algebra `A`,
the factorization is an isomorphism of convolution monoids.

## Main declarations

* `TauCeti.commutatorIdealQuotientPointsMulEquiv`: the point monoids of the abelianization and of
  `H` are isomorphic.
* `TauCeti.commutatorIdealQuotientPointsMulEquiv_apply`: the forward map is precomposition
  with the quotient bialgebra morphism.
-/

public section

open WithConv Ideal
open scoped TensorProduct

namespace TauCeti

variable (R H : Type*) [CommRing R] [Ring H]

section Bialgebra

variable [Bialgebra R H]

/-- The commutator ideal of a bialgebra is a coideal. -/
instance : ((commutatorIdeal H).restrictScalars R).IsCoideal where
  counit_eq_zero _ hx :=
    RingHom.mem_ker.mp ((Bialgebra.counitAlgHom R H : H →+* R).commutatorIdeal_le_ker hx)
  map_mkQ_comul_eq_zero _ hx :=
    -- The tensor map of mkQ is the underlying linear map of the algebra map of mkₐ.
    RingHom.mem_ker.mp (((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (commutatorIdeal H))
      (Ideal.Quotient.mkₐ R (commutatorIdeal H))).comp
        (Bialgebra.comulAlgHom R H)).toRingHom.commutatorIdeal_le_ker hx)

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- The `A`-points of the abelianization of `H` are the `A`-points of `H`, for a commutative
algebra `A`: precomposition with the quotient map is an isomorphism of convolution monoids. -/
noncomputable def commutatorIdealQuotientPointsMulEquiv :
    WithConv (H ⧸ commutatorIdeal H →ₐ[R] A) ≃* WithConv (H →ₐ[R] A) :=
  { toEquiv := WithConv.congr (Ideal.Quotient.algHomEquivOfLeKer R (commutatorIdeal H)
      (fun f ↦ RingHom.commutatorIdeal_le_ker (f : H →+* A)))
    map_mul' f g := by
      simpa only [Equiv.toFun_as_coe, WithConv.congr_apply, Ideal.Quotient.algHomEquivOfLeKer_apply,
        BialgHom.mapDomain_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom] using
        map_mul (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (commutatorIdeal H))) f g }

-- Keep the equivalence visible to the simp lemma for evaluation below.
/-- The forward map on points is precomposition by the quotient bialgebra morphism. -/
theorem commutatorIdealQuotientPointsMulEquiv_apply
    (f : WithConv (H ⧸ commutatorIdeal H →ₐ[R] A)) :
    commutatorIdealQuotientPointsMulEquiv R H A f =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (commutatorIdeal H)) f := by
  rw [commutatorIdealQuotientPointsMulEquiv, MulEquiv.coe_mk]
  rw [WithConv.congr_apply, Ideal.Quotient.algHomEquivOfLeKer_apply,
    BialgHom.mapDomain_apply, Bialgebra.Quotient.mkBialgHom_toAlgHom]

/-- The point of `H` given by a point of the abelianization evaluates it on the quotient class. -/
@[simp]
theorem commutatorIdealQuotientPointsMulEquiv_apply_apply
    (f : WithConv (H ⧸ commutatorIdeal H →ₐ[R] A)) (h : H) :
    commutatorIdealQuotientPointsMulEquiv R H A f h = f.ofConv (Ideal.Quotient.mk _ h) := by
  rw [commutatorIdealQuotientPointsMulEquiv_apply, BialgHom.mapDomain_apply_apply,
    Bialgebra.Quotient.mkBialgHom_apply]

/-- The inverse isomorphism factors a point of `H` through the abelianization. -/
@[simp]
theorem commutatorIdealQuotientPointsMulEquiv_symm_apply_mk (f : WithConv (H →ₐ[R] A)) (h : H) :
    (commutatorIdealQuotientPointsMulEquiv R H A).symm f (Ideal.Quotient.mk _ h) = f.ofConv h := by
  rw [← commutatorIdealQuotientPointsMulEquiv_apply_apply, MulEquiv.apply_symm_apply]

/-- Precomposition by the quotient map commutes with change of value algebra. -/
theorem commutatorIdealQuotientPointsMulEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (f : WithConv (H ⧸ commutatorIdeal H →ₐ[R] A)) :
    commutatorIdealQuotientPointsMulEquiv R H B (AlgHom.mapValue φ f) =
      AlgHom.mapValue φ (commutatorIdealQuotientPointsMulEquiv R H A f) := by
  rw [commutatorIdealQuotientPointsMulEquiv_apply, commutatorIdealQuotientPointsMulEquiv_apply]
  exact BialgHom.mapDomain_mapValue_apply _ φ f

end Bialgebra

/-- The commutator ideal of a Hopf algebra is a Hopf ideal. -/
instance [HopfAlgebra R H] : (commutatorIdeal H).IsHopfIdeal R where
  antipode_mem x hx := by
    let f := (AlgHom.op (Ideal.Quotient.mkₐ R (commutatorIdeal H))).comp
      (HopfAlgebra.antipodeAlgHomOp R H)
    have h := RingHom.mem_ker.mp (f.toRingHom.commutatorIdeal_le_ker hx)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply MulOpposite.op_injective
    -- The composite applies the antipode and then the opposite quotient map.
    exact h

end TauCeti
