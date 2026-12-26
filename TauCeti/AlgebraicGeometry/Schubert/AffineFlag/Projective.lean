/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Pairing
public import TauCeti.AlgebraicGeometry.Grassmannian.Projective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Products

/-!
# Projectivity of transition schemes and flags over an affine base

For a module `M` over a commutative ring `R`, fix a list `q` of ranks of finite projective
quotients. Suppose the exterior power of `M` of degree `q i` is finite for each `i`.
The product of the corresponding Grassmannians and the closed subscheme cut out by any
family of transitions are projective over `R`, and so is the closed subscheme of the latter on
which a family of pairings of the kernels vanishes. Identity transitions from each earlier step
to each later step give the flag scheme. The finiteness condition holds for every list when
`M` is finite. The empty list is allowed.

## Main results

* `TauCeti.AlgebraicGeometry.isProjectiveOver_flagGrassmannianProduct` gives a projective
  ambient scheme for incidence conditions on the quotients.
* `TauCeti.AlgebraicGeometry.isProjectiveOver_transitionScheme` gives projectivity of the
  locus where each transition maps its source kernel into its target kernel.
* `TauCeti.AlgebraicGeometry.isProjectiveOver_pairingScheme` gives projectivity of the locus
  in the transition scheme where prescribed pairs of kernels are orthogonal for given bilinear
  forms.
* `TauCeti.AlgebraicGeometry.isProjectiveOver_flagScheme` gives projectivity of the locus
  of nested kernels, including over nonreduced bases.

## Sources

* The incidence model of U. Görtz, *Algebraic Geometry 3*, §5.4, Proposition/Definition 5.16.
* The flag case adapts Richard Eager's `ArithmeticFlags.isProjectiveOver_flagScheme`
  from his unpublished Grassmannians project.
* The Plücker projectivity criterion `Module.Grassmannian.isProjectiveOver_scheme`
  and the finite product theorem `AlgebraicGeometry.Scheme.IsProjectiveOver.product`.
-/

public section

universe u

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
  {n : ℕ} (q : Fin n → ℕ) [∀ i, Module.Finite R (⋀[R]^(q i) M)]

/-- The product of the Grassmannians is projective over the coefficient ring when
each Plücker coordinate module is finite. -/
instance isProjectiveOver_flagGrassmannianProduct :
    (flagGrassmannianProduct R M q).left.IsProjectiveOver R := by
  rw [flagGrassmannianProduct_def]
  infer_instance

/-- The transition scheme is projective over the coefficient ring for any family of
endomorphisms when the Plücker coordinate module of each step is finite. -/
instance isProjectiveOver_transitionScheme {ι : Type*} (s t : ι → Fin n) (α : ι → Module.End R M) :
    (transitionScheme R M q s t α).left.IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isClosedImmersion R (transitionSchemeι R M q s t α).left

/-- The pairing scheme is projective over the coefficient ring for any families of endomorphisms
and of bilinear forms when the Plücker coordinate module of each step is finite. -/
instance isProjectiveOver_pairingScheme {ι κ : Type*} (s t : ι → Fin n) (α : ι → Module.End R M)
    (u v : κ → Fin n) (ω : κ → LinearMap.BilinForm R M) :
    (pairingScheme R M q s t α u v ω).left.IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isClosedImmersion R (pairingSchemeι R M q s t α u v ω).left

/-- The flag scheme is projective over the coefficient ring when the Plücker coordinate
module of each step is finite. -/
instance isProjectiveOver_flagScheme : (flagScheme R M q).left.IsProjectiveOver R := by
  rw [flagScheme_def]
  infer_instance

end TauCeti.AlgebraicGeometry
