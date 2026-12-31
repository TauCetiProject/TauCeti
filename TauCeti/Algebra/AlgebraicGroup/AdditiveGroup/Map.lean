/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Change of values for points of a homomorphism from the additive group

`BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm` describes how a change of the algebra of
values acts on the images of points of `𝔾ₐ`.
`BialgHom.mapValue_toConv_toAlgHom_eq_mapDomain_gaPointsMulEquiv_symm` describes the
point obtained from the coordinate map of a homomorphism `𝔾ₐ → G` by specializing the coordinate of
`𝔾ₐ`.
-/

public section

open TauCeti.AdditiveGroup WithConv

namespace BialgHom

/-- A homomorphism from the additive group is natural in the ring of values: a homomorphism `f` of
rings of values takes the point with parameter `a` to the point with parameter `f a`. -/
theorem mapValue_mapDomain_gaPointsMulEquiv_symm {R H A B : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (φ : H →ₐc[R] SymmetricAlgebra R R) (f : A →ₐ[R] B) (a : A) :
    AlgHom.mapValue f (mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd a))) =
      mapDomain φ ((gaPointsMulEquiv (R := R)).symm (.ofAdd (f a))) := by
  rw [← mapDomain_mapValue_apply, mapValue_gaPointsMulEquiv_symm_apply, toAdd_ofAdd]

/-- The point of `G` with coordinate map `φ ∘ x : H → R[s] → B` is `x(b)`, for `b` the value of `φ`
at the generator `s`. -/
theorem mapValue_toConv_toAlgHom_eq_mapDomain_gaPointsMulEquiv_symm {R H B : Type*}
    [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring B] [Algebra R B]
    (x : H →ₐc[R] SymmetricAlgebra R R)
    (φ : SymmetricAlgebra R R →ₐ[R] B) :
    AlgHom.mapValue φ (toConv x.toAlgHom) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (φ (SymmetricAlgebra.ι R R 1)))) := by
  rw [← ofConv_toConv φ, ofAdd_ofConv_ι_one, MulEquiv.symm_apply_apply, mapDomain_apply,
    AlgHom.mapValue_apply]

end BialgHom
