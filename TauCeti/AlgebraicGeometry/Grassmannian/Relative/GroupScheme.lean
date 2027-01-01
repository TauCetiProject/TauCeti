/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.HopfIdeal
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.AffineOpen
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Quasicoherent

/-!
# The Hopf-ideal locus of a group scheme affine over an arbitrary base

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, and let
`k` be a natural number. The function algebra `π_* 𝒪_G` is a quasi-coherent sheaf on `X`, and its
relative Grassmannian `G(k, π_* 𝒪_G)` parametrises the locally free rank-`k` quotients of
`π_* 𝒪_G`. This file cuts out the closed subscheme of `G(k, π_* 𝒪_G)` over which the universal
submodule is a Hopf ideal (`CategoryTheory.Over.grassmannianHopfIdealLocus`). This locus
parametrises the closed subgroup schemes of the base changes of `G` that are finite locally free of
rank `k`; over an affine base this classification is
`Module.Grassmannian.hopfIdealLocusEquivClosedSubgroupScheme`. Over a general base, a morphism to
the locus is determined by the subgroup scheme it classifies
(`CategoryTheory.Over.grassmannianHopfIdealLocus_hom_ext`), every such subgroup scheme of `G`
itself is classified by exactly one section of the locus
(`CategoryTheory.Over.existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq`), and
for every `X`-scheme `T` the morphisms `T ⟶ L` over `X` correspond to such subgroup schemes of the
base change `G ×_X T` (`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`).

Over an affine open `U` of `X`, the sections of `π_* 𝒪_G` are the coordinate Hopf algebra
`Γ(G ×_X Spec Γ(X, U), ⊤)` of the base change of `G` to `U`
(`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`), and for affine opens `V ≤ U` the
restriction of sections extends to an isomorphism of bialgebras
`Γ(X, V) ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤) ≃ Γ(G ×_X Spec Γ(X, V), ⊤)`
(`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv`).
These are the data of the general relative Hopf-ideal locus
`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus`, which this file applies to them. In
particular the part of the locus over an affine open `U` is the closed subscheme of Hopf ideals of
the Grassmannian of the coordinate Hopf algebra of `G ×_X Spec Γ(X, U)`
(`CategoryTheory.Over.comap_grassmannianι_grassmannianHopfIdealLocus`). When `π_* 𝒪_G` is of finite
type the locus is proper over `X`, as a closed subscheme of the relative Grassmannian
(`AlgebraicGeometry.Scheme.Modules.isProper_grassmannianToBase`); instance inference finds this.
When `π_* 𝒪_G` is of finite presentation, for instance when `π` is finite and locally of finite
presentation, the locus is locally of finite presentation over `X`
(`CategoryTheory.Over.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase`).

## Main definitions

* `CategoryTheory.Over.grassmannianHopfIdealLocus G k`: the closed subscheme of Hopf ideals in the
  relative Grassmannian `G(k, π_* 𝒪_G)`.

## Main results

* `CategoryTheory.Over.comap_grassmannianι_grassmannianHopfIdealLocus`: its part over an affine
  open `U` is the closed subscheme of Hopf ideals of the Grassmannian of
  `Γ(G ×_X Spec Γ(X, U), ⊤)`.
* `CategoryTheory.Over.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`: **the universal
  property on points**; a point over an affine open `U` lies in the locus exactly when its image in
  `A ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤)` underlies a two-sided Hopf ideal.
* `CategoryTheory.Over.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase`:
  the locus is locally of finite presentation over `X` when `π_* 𝒪_G` is of finite presentation.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  closed conditions on the Grassmannian.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (k : ℕ)

/-- The **closed subscheme of Hopf ideals in the relative Grassmannian of a group scheme**: for a
group scheme `G` affine over `X`, the closed subscheme of the relative Grassmannian
`G(k, π_* 𝒪_G)` of the function algebra over which the universal submodule is a Hopf ideal. It is
`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus` for the coordinate Hopf algebras
`Γ(G ×_X Spec Γ(X, U), ⊤)` of the base changes of `G` to the affine opens `U` of `X`. -/
noncomputable def grassmannianHopfIdealLocus :
    (G.hom.pushforwardStructureAlgebra.X.grassmannian k).IdealSheafData :=
  Scheme.Modules.grassmannianHopfIdealLocus G.hom.pushforwardStructureAlgebra.X k
    (fun U ↦ Γ(Limits.pullback G.hom U.property.fromSpec, ⊤))
    (fun U ↦ G.hom.pushforwardSectionsLinearEquiv U.property)
    (fun h ↦ CategoryTheory.Over.affineOpenRestrictBialgEquiv G _ _ h)
    (fun h s ↦
      CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv
        G _ _ h s)

/-- The locus of a group scheme is the general relative Hopf-ideal locus for the coordinate Hopf
algebras of its base changes to the affine opens. -/
theorem grassmannianHopfIdealLocus_def :
    G.grassmannianHopfIdealLocus k =
      Scheme.Modules.grassmannianHopfIdealLocus G.hom.pushforwardStructureAlgebra.X k
        (fun U ↦ Γ(Limits.pullback G.hom U.property.fromSpec, ⊤))
        (fun U ↦ G.hom.pushforwardSectionsLinearEquiv U.property)
        (fun h ↦ CategoryTheory.Over.affineOpenRestrictBialgEquiv G _ _ h)
        (fun h s ↦
          CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv
            G _ _ h s) := (rfl)

/-- **The Hopf-ideal locus of a group scheme over an affine open.** For an affine open `U` of `X`,
the inverse image of `grassmannianHopfIdealLocus` on the part `G(k, Γ(π_* 𝒪_G, U))` of the relative
Grassmannian over `U` is the closed subscheme of Hopf ideals of the Grassmannian of the coordinate
Hopf algebra `Γ(G ×_X Spec Γ(X, U), ⊤)`, transported along
`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`. -/
@[simp]
theorem comap_grassmannianι_grassmannianHopfIdealLocus (U : X.affineOpens) :
    (G.grassmannianHopfIdealLocus k).comap (Scheme.Modules.grassmannianι _ k U) =
      (schemeHopfIdealLocus Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).comap
        (schemeIsoOfLinearEquiv k (G.hom.pushforwardSectionsLinearEquiv U.property)).hom := by
  rw [grassmannianHopfIdealLocus_def]
  exact Scheme.Modules.comap_grassmannianι_grassmannianHopfIdealLocus _ k _ _ _ _ U

/-- **The universal property of `grassmannianHopfIdealLocus` on points.** For an affine open `U`
of `X`, a `Γ(X, U)`-algebra `A` and a point `N` of `G(k, A ⊗[Γ(X, U)] Γ(π_* 𝒪_G, U); A)`, the
morphism `Spec A ⟶ G(k, π_* 𝒪_G)` classifying `N` through the part over `U` factors through the
closed subscheme of Hopf ideals exactly when the image of `N` in
`A ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤)` underlies a two-sided Hopf ideal. -/
theorem grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens)
    {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A]
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(G.hom.pushforwardStructureAlgebra.X, U.val); A)) :
    G.grassmannianHopfIdealLocus k ≤
        (toSchemeHom N ≫ Scheme.Modules.grassmannianι _ k U).ker ↔
      ∃ I : Ideal (A ⊗[Γ(X, U.val)] Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)),
        I.restrictScalars A = N.toSubmodule.map
          ((G.hom.pushforwardSectionsLinearEquiv U.property).baseChange Γ(X, U.val) A _
            _).toLinearMap ∧
          I.IsTwoSided ∧ I.IsHopfIdeal A := by
  rw [grassmannianHopfIdealLocus_def]
  exact Scheme.Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff _ k _ _ _ _ U N

/-- The Hopf-ideal locus of a group scheme whose function algebra `π_* 𝒪_G` is of finite
presentation, for instance a group scheme finite and locally of finite presentation over `X`
(`AlgebraicGeometry.Scheme.Hom.isFinitePresentation_pushforwardStructureAlgebra`), is locally of
finite presentation over `X`. -/
instance locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase
    [G.hom.pushforwardStructureAlgebra.X.IsFinitePresentation] :
    LocallyOfFinitePresentation ((G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) := by
  rw [grassmannianHopfIdealLocus_def]
  exact Scheme.Modules.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase
    _ k _ _ _ _

end CategoryTheory.Over
