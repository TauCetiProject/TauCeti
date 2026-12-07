/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent

/-!
# Cotangent spaces of isomorphic bialgebras

An isomorphism of commutative bialgebras identifies their augmentation ideals, hence their
cotangent spaces at the identity. `Bialgebra.cotangentSpaceEquiv` packages
`Bialgebra.cotangentSpaceMap` of the isomorphism and of its inverse as a linear equivalence.
Invariants of the cotangent space, such as its Fitting ideals, are therefore invariants of the
affine group up to isomorphism.
-/

public section

namespace TauCeti.Bialgebra

variable {R A A' : Type*} [CommRing R] [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R A']

/-- The linear equivalence of cotangent spaces at the identity induced by an isomorphism of
commutative bialgebras. -/
noncomputable def cotangentSpaceEquiv (e : A ≃ₐc[R] A') :
    CotangentSpace R A ≃ₗ[R] CotangentSpace R A' :=
  .ofLinearMap (cotangentSpaceMap e.toBialgHom) (cotangentSpaceMap e.symm.toBialgHom)
    (by
      rw [← cotangentSpaceMap_comp, ← cotangentSpaceMap_id]
      congr 1
      ext a
      simp)
    (by
      rw [← cotangentSpaceMap_comp, ← cotangentSpaceMap_id]
      congr 1
      ext a
      simp)

/-- The underlying linear map of `cotangentSpaceEquiv e` is `cotangentSpaceMap e`. -/
@[simp]
lemma coe_cotangentSpaceEquiv (e : A ≃ₐc[R] A') :
    (cotangentSpaceEquiv e : CotangentSpace R A →ₗ[R] CotangentSpace R A') =
      cotangentSpaceMap e.toBialgHom :=
  (rfl)

/-- The inverse of `cotangentSpaceEquiv e` is `cotangentSpaceEquiv e.symm`. -/
@[simp]
lemma cotangentSpaceEquiv_symm (e : A ≃ₐc[R] A') :
    (cotangentSpaceEquiv e).symm = cotangentSpaceEquiv e.symm :=
  (rfl)

/-- `cotangentSpaceEquiv e` sends the displacement of `a` from the identity to that of `e a`. -/
@[simp]
lemma cotangentSpaceEquiv_cotangentMap (e : A ≃ₐc[R] A') (a : A) :
    cotangentSpaceEquiv e (cotangentMap R A a) = cotangentMap R A' (e a) :=
  cotangentSpaceMap_cotangentMap e.toBialgHom a

end TauCeti.Bialgebra
