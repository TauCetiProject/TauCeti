/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic

/-!
# Cohomology above the dimension of projective space

A quasi-coherent sheaf on projective `d`-space over any ring has zero cohomology in degrees
strictly greater than `d`. The standard charts give an affine cover with `d + 1` members, so this is
the case of a free module in
`Scheme.Hom.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra`,
which bounds the cohomology of any scheme affine over `Proj (Sym M)`, for instance of a closed
subscheme of projective space, by the size of a spanning family of `M`. It supplies the high-degree
vanishing part of the cohomology calculation for twisting sheaves.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.5.1 and Exercise III.4.8.
* The Stacks Project, Lemma 30.4.2 (tag 01XI).
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

/-- If `M` has a finite basis indexed by `κ`, then quasi-coherent cohomology on `Proj (Sym M)`
vanishes in degrees at least `card κ`, that is, above the relative projective dimension.
No hypothesis on the coefficient ring is imposed. -/
theorem subsingleton_cohomology_proj_of_card_le {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) (F : (Proj (homogeneousSubmodule R M)).Modules)
    [F.IsQuasicoherent] (q : ℕ) (hq : Fintype.card κ ≤ q) :
    Subsingleton (Cohomology F q) :=
  Scheme.Hom.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    (𝟙 _) b b.span_eq F q hq

end Module.Basis
