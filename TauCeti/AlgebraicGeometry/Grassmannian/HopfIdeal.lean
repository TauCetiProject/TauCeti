/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.RingTheory.Grassmannian.HopfIdeal

import TauCeti.AlgebraicGeometry.Grassmannian.Proper

/-!
# The closed subscheme of Hopf ideals in the Grassmannian scheme

Let `H` be a Hopf algebra over a commutative ring `R`. A point of the Grassmannian scheme
`G(k, H) = Module.Grassmannian.scheme R H k` over `Spec A` is an `A`-submodule `N` of `A ⊗[R] H`
whose quotient is finite projective of constant rank `k`
(`Module.Grassmannian.schemeHomEquiv`). When `N` is a two-sided Hopf ideal, the quotient is a Hopf
algebra over `A`; for commutative `H`, `Spec ((A ⊗[R] H) ⧸ N)` is then a subgroup scheme of
`Spec (A ⊗[R] H)`, finite locally free of rank `k` over `A`. This file cuts out the closed
subscheme of `G(k, H)` over which the universal submodule is a Hopf ideal; for commutative `H` it
parametrises these subgroup schemes.

The closed subscheme is the instance `Module.Grassmannian.schemeIdealLocus` of the general
construction of closed subschemes of `G(k, H)` cut out by ideals of points: being a two-sided Hopf
ideal is cut out by the ideal `Module.Grassmannian.hopfIdealLocus`, whose formation commutes with
base change (`Module.Grassmannian.hopfIdealLocus_map`). Over an affine open `U` of `G(k, H)`, the
ideal of the closed subscheme is `hopfIdealLocus` of the point over `Γ(G(k, H), U)` classifying the
inclusion of `U`.

For `H` finite over `R`, the Hopf-ideal equations are finitely generated, so the inclusion of
the locus is of finite presentation. When `H` is finitely presented as an `R`-module, the locus
is also of finite presentation over `Spec R`, and is proper over it.

The closed subscheme commutes with base change along `Spec R' ⟶ Spec R`,
because the ideal `hopfIdealLocus` of a point of the Grassmannian of `R' ⊗[R] H` agrees with that of
its image in the Grassmannian of `H` (`IsBaseChange.hopfIdealLocus_grassmannianEquiv`).

## Main definitions

* `Module.Grassmannian.schemeHopfIdealLocus R H k`: the ideal sheaf on `G(k, H)` of the closed
  subscheme of Hopf ideals.
* `Module.Grassmannian.schemeHopfIdealLocusHomEquiv R H k A`: the points of `G(k, A ⊗[R] H; A)`
  which are two-sided Hopf ideals are the morphisms from `Spec A` to this closed subscheme over
  `Spec R`.

## Main results

* `Module.Grassmannian.comap_toSchemeHom_schemeHopfIdealLocus`: the inverse image of the closed
  subscheme along the morphism `Spec A ⟶ G(k, H)` classifying a point `N` is the zero scheme of
  `N.hopfIdealLocus`.
* `Module.Grassmannian.schemeHopfIdealLocus_le_ker_toSchemeHom_iff`: **the universal property**;
  the morphism classifying `N` factors through the closed subscheme exactly when `N` is a
  two-sided Hopf ideal of `A ⊗[R] H`.
* `Module.Grassmannian.isProper_subschemeι_schemeHopfIdealLocus_toSpec`: for `H` finite over `R`,
  the closed subscheme is proper over `Spec R`.
* `Module.Grassmannian.comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus`: along the
  isomorphism `G(k, M) ≅ G(k, H)` induced by a linear equivalence `M ≃ₗ[R] H`, the closed
  subscheme of Hopf ideals pulls back to the closed subscheme of `G(k, M)` cut out by the
  Hopf-ideal condition on the transported points;
  `Module.Grassmannian.comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus_of_bialgEquiv`: along
  an isomorphism of Hopf algebras it pulls back to the closed subscheme of Hopf ideals.
* `Module.Grassmannian.comap_baseChangeHom_schemeHopfIdealLocus` and
  `Module.Grassmannian.isPullback_baseChangeHom_schemeHopfIdealLocus`: **base change**; for
  an `R`-algebra `R'`, the closed subscheme of Hopf ideals of
  `G(k, R' ⊗[R] H)` over `Spec R'` is the base change of that of `G(k, H)` along
  `Spec R' ⟶ Spec R`.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {H : Type u} [Ring H] [HopfAlgebra R H] {k : ℕ}

variable (R H k) in
/-- The ideal sheaf of the **closed subscheme of Hopf ideals** in the Grassmannian scheme
`G(k, H)` of a Hopf algebra `H` over `R`. A morphism `Spec A ⟶ G(k, H)` over `Spec R`, classifying
a point `N` of `G(k, A ⊗[R] H; A)`, factors through this closed subscheme exactly when `N` is a
two-sided Hopf ideal of `A ⊗[R] H`
(`Module.Grassmannian.schemeHopfIdealLocus_le_ker_toSchemeHom_iff`). Over an affine open `U`, its
ideal is `Module.Grassmannian.hopfIdealLocus` of the point over `Γ(G(k, H), U)` classifying the
inclusion of `U`. -/
noncomputable def schemeHopfIdealLocus : (scheme R H k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := H) (k := k) (fun N ↦ N.hopfIdealLocus) hopfIdealLocus_map

/-- **The inverse image of the closed subscheme of Hopf ideals along a point.** For an
`R`-algebra `A` and a point `N` of `G(k, A ⊗[R] H; A)`, the inverse image of the closed subscheme
of Hopf ideals along the morphism `Spec A ⟶ G(k, H)` classifying `N` is the zero scheme of
`N.hopfIdealLocus`. -/
theorem comap_toSchemeHom_schemeHopfIdealLocus {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] H; A)) :
    (schemeHopfIdealLocus R H k).comap (toSchemeHom N) =
      ofIdealTop (N.hopfIdealLocus.map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  comap_toSchemeHom_schemeIdealLocus (R := R) (M := H) (k := k) (fun N ↦ N.hopfIdealLocus)
    hopfIdealLocus_map N

/-- **The universal property of the closed subscheme of Hopf ideals.** For an `R`-algebra `A`, the
morphism `Spec A ⟶ G(k, H)` classifying a point `N` of `G(k, A ⊗[R] H; A)` factors through the
closed subscheme of Hopf ideals exactly when `N.hopfIdealLocus` vanishes, that is, exactly when `N`
is a two-sided Hopf ideal of `A ⊗[R] H` (`Module.Grassmannian.hopfIdealLocus_eq_bot_iff`). -/
theorem schemeHopfIdealLocus_le_ker_toSchemeHom_iff {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] H; A)) :
    schemeHopfIdealLocus R H k ≤ (toSchemeHom N).ker ↔ N.hopfIdealLocus = ⊥ :=
  schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := H) (k := k) (fun N ↦ N.hopfIdealLocus)
    hopfIdealLocus_map N

variable (R H k) in
/-- **The closed subscheme of Hopf ideals represents the Hopf ideals in the Grassmannian.** For an
`R`-algebra `A`, the points `N` of `G(k, A ⊗[R] H; A)` which are two-sided Hopf ideals, that is,
with `N.hopfIdealLocus = ⊥` (`Module.Grassmannian.hopfIdealLocus_eq_bot_iff`), are in bijection
with the morphisms from `Spec A` to the closed subscheme of Hopf ideals over `Spec R`. The
bijection composes with the inclusion into `G(k, H)` to the morphism classifying `N`
(`Module.Grassmannian.schemeHopfIdealLocusHomEquiv_apply_comp_subschemeι` and
`Module.Grassmannian.toSchemeHom_schemeHopfIdealLocusHomEquiv_symm_apply`). -/
noncomputable def schemeHopfIdealLocusHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] H; A) // N.hopfIdealLocus = ⊥} ≃
      {h : Spec (.of A) ⟶ (schemeHopfIdealLocus R H k).subscheme //
        h ≫ (schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  schemeIdealLocusHomEquiv (R := R) (M := H) (k := k) (fun N ↦ N.hopfIdealLocus)
    hopfIdealLocus_map A

/-- The morphism to the closed subscheme of Hopf ideals corresponding to a Hopf ideal `N`, followed
by the inclusion into the Grassmannian scheme, is the morphism classifying `N`. -/
@[reassoc (attr := simp)]
theorem schemeHopfIdealLocusHomEquiv_apply_comp_subschemeι {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] H; A) // N.hopfIdealLocus = ⊥}) :
    (schemeHopfIdealLocusHomEquiv R H k A N).val ≫ (schemeHopfIdealLocus R H k).subschemeι =
      toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := H) (k := k)
    (fun N ↦ N.hopfIdealLocus) hopfIdealLocus_map N

/-- The Hopf ideal corresponding to a morphism `h` to the closed subscheme of Hopf ideals is the
point classified by `h` followed by the inclusion into the Grassmannian scheme. -/
@[simp]
theorem toSchemeHom_schemeHopfIdealLocusHomEquiv_symm_apply {A : Type u} [CommRing A]
    [Algebra R A] (h : {h : Spec (.of A) ⟶ (schemeHopfIdealLocus R H k).subscheme //
      h ≫ (schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeHopfIdealLocusHomEquiv R H k A).symm h).val =
      h.val ≫ (schemeHopfIdealLocus R H k).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := H) (k := k)
    (fun N ↦ N.hopfIdealLocus) hopfIdealLocus_map h

/-- For `H` finite over `R`, the closed subscheme of Hopf ideals is proper over `Spec R`, as a
closed subscheme of the proper Grassmannian scheme. -/
instance isProper_subschemeι_schemeHopfIdealLocus_toSpec [Module.Finite R H] :
    IsProper ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) :=
  inferInstance

/-- For a finite Hopf algebra, the Hopf-ideal equations define a closed immersion of finite
presentation into the Grassmannian, over any commutative base ring. -/
instance locallyOfFinitePresentation_schemeHopfIdealLocus_subschemeι [Module.Finite R H] :
    LocallyOfFinitePresentation (schemeHopfIdealLocus R H k).subschemeι := by
  rw [schemeHopfIdealLocus]
  exact locallyOfFinitePresentation_schemeIdealLocus_subschemeι (R := R) (M := H) (k := k)
    (fun N ↦ N.hopfIdealLocus) hopfIdealLocus_map fun N ↦ hopfIdealLocus_fg N

/-- The scheme parametrising Hopf ideals with locally free rank-`k` quotient is of finite
presentation over `Spec R` when the Hopf algebra is finitely presented as an `R`-module.
Quasi-compactness and quasi-separatedness follow from its properness. -/
instance locallyOfFinitePresentation_subschemeι_schemeHopfIdealLocus_toSpec
    [Module.FinitePresentation R H] :
    LocallyOfFinitePresentation ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) :=
  inferInstance

/-- **Transport of the closed subscheme of Hopf ideals along a linear equivalence.** For an
`R`-module `M` and a linear equivalence `e : M ≃ₗ[R] H`, the inverse image of the closed subscheme
of Hopf ideals of `G(k, H)` along the isomorphism `G(k, M) ≅ G(k, H)` induced by `e` is the closed
subscheme of `G(k, M)` cut out by the Hopf-ideal condition on the transported points. -/
theorem comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus {M : Type u} [AddCommGroup M]
    [Module R M] (e : M ≃ₗ[R] H) :
    (schemeHopfIdealLocus R H k).comap (schemeIsoOfLinearEquiv k e).hom =
      schemeIdealLocus
        (fun {A} _ _ N ↦ ((e.baseChange R A M H).grassmannianCongr N).hopfIdealLocus)
        (fun f N ↦ by rw [← map_grassmannianCongr_baseChange, hopfIdealLocus_map]) :=
  comap_schemeIsoOfLinearEquiv_hom_schemeIdealLocus e _ hopfIdealLocus_map

/-- **The closed subscheme of Hopf ideals is invariant under isomorphisms of Hopf algebras.** For
a bialgebra equivalence `e : H ≃ₐc[R] H'` of Hopf algebras over `R`, the inverse image of the
closed subscheme of Hopf ideals of `G(k, H')` along the isomorphism `G(k, H) ≅ G(k, H')` induced
by `e` is the closed subscheme of Hopf ideals of `G(k, H)`. -/
@[simp]
theorem comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus_of_bialgEquiv {H' : Type u}
    [Ring H'] [HopfAlgebra R H'] (e : H ≃ₐc[R] H') :
    (schemeHopfIdealLocus R H' k).comap (schemeIsoOfLinearEquiv k e.toLinearEquiv).hom =
      schemeHopfIdealLocus R H k := by
  rw [comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus, schemeHopfIdealLocus]
  simp only [hopfIdealLocus_grassmannianCongr]

end Module.Grassmannian

namespace Module.Grassmannian

section BaseChange

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] {H : Type u} [Ring H]
  [HopfAlgebra R H] {k : ℕ}

variable (R R' H k) in
/-- **The closed subscheme of Hopf ideals is compatible with base change.** For a Hopf
algebra `H` over `R` and an `R`-algebra `R'`, the inverse image of the closed subscheme of Hopf
ideals of `G(k, H)` along `G(k, R' ⊗[R] H) ⟶ G(k, H)` is the closed subscheme of Hopf ideals of
`G(k, R' ⊗[R] H)`. -/
@[simp]
theorem comap_baseChangeHom_schemeHopfIdealLocus :
    (schemeHopfIdealLocus R H k).comap (baseChangeHom R R' H k) =
      schemeHopfIdealLocus R' (R' ⊗[R] H) k :=
  comap_baseChangeHom_schemeIdealLocus _ hopfIdealLocus_map _ hopfIdealLocus_map
    hopfIdealLocus_baseChangeEquiv

variable (R R' H k) in
/-- **Base change of the closed subscheme of Hopf ideals.** For a Hopf algebra `H`
over `R` and an `R`-algebra `R'`, the closed subscheme of Hopf ideals of `G(k, R' ⊗[R] H)`, as a
scheme over `Spec R'`, is the base change along `Spec R' ⟶ Spec R` of the closed subscheme of Hopf
ideals of `G(k, H)`, as a scheme over `Spec R`. -/
theorem isPullback_baseChangeHom_schemeHopfIdealLocus :
    IsPullback
      (subschemeMap (schemeHopfIdealLocus R' (R' ⊗[R] H) k) (schemeHopfIdealLocus R H k)
        (baseChangeHom R R' H k)
        (le_map_iff_comap_le.2 (comap_baseChangeHom_schemeHopfIdealLocus R R' H k).le))
      ((schemeHopfIdealLocus R' (R' ⊗[R] H) k).subschemeι ≫ toSpec R' (R' ⊗[R] H) k)
      ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  isPullback_baseChangeHom_schemeIdealLocus _ hopfIdealLocus_map _ hopfIdealLocus_map
    hopfIdealLocus_baseChangeEquiv

end BaseChange

end Module.Grassmannian
