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

/-!
# The abelianization of a Hopf algebra

The commutator ideal of a bialgebra `H` over a commutative ring is a coideal, and for a Hopf
algebra it is a Hopf ideal. Hence `H ⧸ Ideal.commutator H` is a commutative bialgebra, resp.
a commutative Hopf algebra: the abelianization of `H`.

A bialgebra morphism from `H` to a commutative bialgebra factors through the abelianization by
`Bialgebra.Quotient.liftBialgHom` and `Ideal.commutator_le_ker`, uniquely by
`Bialgebra.Quotient.liftBialgHom_unique`. For points with values in a commutative algebra `A`,
the factorization is an isomorphism of convolution monoids.

## Main declarations

* `Ideal.commutatorQuotientPointsMulEquiv`: the `A`-points of the abelianization of `H` are the
  `A`-points of `H`, as convolution monoids.
-/

public section

open WithConv
open scoped TensorProduct

namespace Ideal

variable (R H : Type*) [CommRing R] [Ring H]

section Bialgebra

variable [Bialgebra R H]

/-- The commutator ideal of a bialgebra is a coideal. -/
instance : ((commutator H).restrictScalars R).IsCoideal where
  counit_eq_zero _ hx := commutator_le_ker (Bialgebra.counitAlgHom R H : H →+* R) hx
  map_mkQ_comul_eq_zero _ hx :=
    commutator_le_ker ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (commutator H))
      (Ideal.Quotient.mkₐ R (commutator H))).comp (Bialgebra.comulAlgHom R H)).toRingHom hx

variable (A : Type*) [CommRing A] [Algebra R A]

/-- The `A`-points of the abelianization of `H` are the `A`-points of `H`, for a commutative
algebra `A`: precomposition with the quotient map is an isomorphism of convolution monoids. -/
noncomputable def commutatorQuotientPointsMulEquiv :
    WithConv (H ⧸ commutator H →ₐ[R] A) ≃* WithConv (H →ₐ[R] A) :=
  MulEquiv.ofBijective (BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (commutator H)))
    ⟨BialgHom.mapDomain_injective_of_surjective _
        (Bialgebra.Quotient.mkBialgHom_surjective _),
      fun f ↦ ⟨toConv (Ideal.Quotient.liftₐ (commutator H) f.ofConv
        fun _ hx ↦ commutator_le_ker (f.ofConv : H →+* A) hx),
        ofConv_injective <| AlgHom.ext fun _ ↦ BialgHom.mapDomain_apply_apply _ _ _⟩⟩

/-- The point of `H` given by a point of the abelianization evaluates it on the quotient class. -/
@[simp]
theorem commutatorQuotientPointsMulEquiv_apply_apply
    (f : WithConv (H ⧸ commutator H →ₐ[R] A)) (h : H) :
    commutatorQuotientPointsMulEquiv R H A f h = f.ofConv (Ideal.Quotient.mk _ h) :=
  BialgHom.mapDomain_apply_apply _ _ _

/-- The inverse isomorphism factors a point of `H` through the abelianization. -/
@[simp]
theorem commutatorQuotientPointsMulEquiv_symm_apply_mk (f : WithConv (H →ₐ[R] A)) (h : H) :
    (commutatorQuotientPointsMulEquiv R H A).symm f (Ideal.Quotient.mk _ h) = f.ofConv h := by
  rw [← commutatorQuotientPointsMulEquiv_apply_apply, MulEquiv.apply_symm_apply]

end Bialgebra

/-- The commutator ideal of a Hopf algebra is a Hopf ideal. -/
instance [HopfAlgebra R H] : (commutator H).IsHopfIdeal R where
  antipode_mem x hx := by
    rw [commutator_def] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      simp only [map_sub, HopfAlgebra.antipode_mul_antidistrib]
      exact subset_span ⟨(_, _), rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, HopfAlgebra.antipode_mul_antidistrib, ← commutator_def] at *
      exact mul_mem_right _ _ hx

end Ideal
