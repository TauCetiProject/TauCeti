/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic

import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType

/-!
# Projectivity of the relative Grassmannian and of the Hopf-ideal locus

Let `E` be a quasi-coherent module of finite type on a scheme `X` and `k` a natural number. The
relative Plücker morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)` is a closed immersion over `X`
(`AlgebraicGeometry.Scheme.Modules.isClosedImmersion_grassmannianPlucker`), and `G(1, ⋀ᵏ E)` is
the projective bundle `P(⋀ᵏ E)` (`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`). Since
`⋀ᵏ E` is again of finite type (`AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower`),
the composite is a closed immersion over `X` into the projective bundle of a finite-type
quasi-coherent module, so the relative Grassmannian is projective over `X` in the sense of
Stacks, Tag 01W8 (`TauCeti.AlgebraicGeometry.IsProjective`). No globally trivial projective ambient
space is assumed.

Closed subschemes of projective schemes are projective
(`TauCeti.AlgebraicGeometry.IsProjective.comp_of_isClosedImmersion`), so every closed subscheme of
`G(k, E)`, in particular the closed subscheme of Hopf ideals
(`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus`), is projective over `X`; instance
inference finds this. For a group scheme `π : G ⟶ X` finite over `X`, the function algebra
`π_* 𝒪_G` is of finite type
(`AlgebraicGeometry.Scheme.Hom.isFiniteType_pushforwardStructureAlgebra`), so the closed subscheme
of Hopf ideals `CategoryTheory.Over.grassmannianHopfIdealLocus G k` of `G(k, π_* 𝒪_G)`, which
carries the universal subgroup `CategoryTheory.Over.grassmannianUniversalSubgroup G k`, is
projective over `X`. When `π` is moreover locally of finite presentation, `π_* 𝒪_G` is of finite
presentation and the locus is moreover locally of finite presentation over `X`
(`CategoryTheory.Over.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isProjective_grassmannianToBase`: the relative Grassmannian of
  a quasi-coherent module of finite type is projective over the base.

## References

* [The Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8), for projective
  morphisms.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its Plücker embedding.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- **The relative Grassmannian is projective.** For a quasi-coherent module `E` of finite type on
a scheme `X`, the structure morphism `G(k, E) ⟶ X` is projective: the relative Plücker morphism
followed by `G(1, ⋀ᵏ E) ≅ P(⋀ᵏ E)` is a closed immersion over `X` into the projective bundle of the
finite-type module `⋀ᵏ E`. -/
instance isProjective_grassmannianToBase [E.IsFiniteType] :
    IsProjective (grassmannianToBase E k) :=
  ⟨⟨⟨(exteriorPower k).obj E, inferInstance⟩, inferInstance,
    grassmannianPlucker E k ≫ (grassmannianOneIso ((exteriorPower k).obj E)).hom, inferInstance,
    by rw [Category.assoc, grassmannianOneIso_hom_projection, grassmannianPlucker_toBase]⟩⟩

end AlgebraicGeometry.Scheme.Modules
