/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.HopfIdeal
public import TauCeti.AlgebraicGeometry.Grassmannian.UniversalSubgroup
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange

import TauCeti.AlgebraicGeometry.AffineGroupScheme.GlobalSections
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.FlatDescent
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The universal subgroup over the Hopf-ideal locus of a relative Grassmannian

This file transports the universal subgroup over the Hopf-ideal locus of the Grassmannian scheme
of a Hopf algebra (`Module.Grassmannian.universalSubgroup`) to two relative settings: the relative
Grassmannian of the pullback of a Hopf algebra along a morphism `X ⟶ Spec R`, and the relative
Grassmannian of the function algebra of a group scheme over an arbitrary base `X`.

## Pulled-back Hopf algebras

Let `H` be a Hopf algebra over a commutative ring `R`, `k` a natural number and `f : X ⟶ Spec R`
a morphism of schemes. Over the affine base `Spec R`, the closed subscheme `L` of Hopf ideals of
the Grassmannian scheme `G(k, H)` (`Module.Grassmannian.schemeHopfIdealLocus`) carries the
universal subgroup `Module.Grassmannian.universalSubgroup R H k`, a closed subgroup scheme of
`Spec H ×_{Spec R} L`, finite locally free of rank `k` over `L`. Over `X`, the relative Grassmannian
`G(k, f^* H~)` of the pullback of `H~` has its closed subscheme of Hopf ideals `L_X`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus`), glued from the Hopf-ideal
loci of the Hopf algebras `Γ(X, U) ⊗[R] H` over the affine opens `U` of `X`.

This file proves that `L_X` is the base change of `L` along `f`, and transports the universal
subgroup to it. The relative Grassmannian `G(k, f^* H~)` is the base change of `G(k, H)` along
`f` (`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHom`). Over an affine open
`U` of `X` the comparison `G(k, f^* H~) ⟶ G(k, H)` is the projection from the Grassmannian of the
base change `Γ(X, U) ⊗[R] H`, along which the Hopf-ideal locus pulls back to the Hopf-ideal locus
(`Module.Grassmannian.comap_baseChangeHom_schemeHopfIdealLocus`). So the inverse image of `L` is
`L_X` on each part over an affine open, hence everywhere
(`AlgebraicGeometry.Scheme.Hom.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus`), and the
square formed by `L_X ⟶ L` and `f` is cartesian
(`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`).

The **universal subgroup over `L_X`**
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup`) is the base change along
`L_X ⟶ L` of the universal subgroup over `L` (`TauCeti.ClosedSubgroupScheme.baseChange`). Its
ambient group scheme, the base change of `Spec H ×_{Spec R} L` along `L_X ⟶ L`, is identified with
the base change `(Spec H ×_{Spec R} X) ×_X L_X` of the group scheme `Spec H ×_{Spec R} X` to `L_X`,
since both are base changes of `Spec H` along the same morphism `L_X ⟶ Spec R`. Being finite, flat
and locally of finite presentation, and the rank, are stable under base change, so the universal
subgroup over `L_X` is finite locally free of rank `k`.

## Group schemes over a general base

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, and let
`L` be the closed subscheme of Hopf ideals of the relative Grassmannian `G(k, π_* 𝒪_G)`
(`CategoryTheory.Over.grassmannianHopfIdealLocus`), with its universal family `Z ⟶ L`
(`CategoryTheory.Over.grassmannianHopfIdealLocusFamily`), finite locally free of rank `k`. The
family is a closed subscheme of the base change `G ×_X L`
(`CategoryTheory.Over.grassmannianHopfIdealLocusGrp`), and this file proves that it is a closed
subgroup scheme: the **universal subgroup**
`CategoryTheory.Over.grassmannianUniversalSubgroup G k`, finite locally free of rank `k` over `L`.

Being a subgroup scheme is local on `L` for the Zariski topology
(`TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_of_openCover`). Over an affine open `U` of `X`,
write `R = Γ(X, U)`, `H` for the coordinate Hopf algebra of `G ×_X Spec R` and `L_U` for the part
of `L` over `U`, which is identified with the Hopf-ideal locus `L(H)` of `G(k, H)`
(`CategoryTheory.Over.toSchemeHopfIdealLocus`). The part of `G ×_X L` over `L_U` is the base
change of `Spec H ×_{Spec R} L(H)` along this identification, through a comparison morphism
compatible with the multiplications, and the part of `Z` over `L_U` is the inverse image of the
universal family over `L(H)`
(`CategoryTheory.Over.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen`). So it is the inverse
image of the universal subgroup over `L(H)`, hence a subgroup scheme
(`TauCeti.GroupScheme.exists_grpObj_isMonHom_comap`).

The compatibility of `L` and of the universal subgroup with base change on `X` is not treated
here.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusHom f H k`: the morphism
  `L_X ⟶ L` of Hopf-ideal loci.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusGrp f H k`: the group
  scheme `(Spec H ×_{Spec R} X) ×_X L_X` over `L_X`, and
  `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocusGrpIso f H k` its
  identification with the base change of `Spec H ×_{Spec R} L` along `L_X ⟶ L`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup f H k`: the universal subgroup over
  `L_X`, with `AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroupIso f H k` identifying it
  with the base change of the universal subgroup over `L`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusGrp G k`: the base change `G ×_X L` of a group
  scheme `G` over `X` to the Hopf-ideal locus `L` of `G(k, π_* 𝒪_G)`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusFamilyToGrp G k`: the inclusion of the universal
  family over `L` into `G ×_X L`, a closed immersion.
* `CategoryTheory.Over.grassmannianUniversalSubgroup G k`: the universal family as a closed
  subgroup scheme of `G ×_X L`, identified with the universal family by
  `CategoryTheory.Over.grassmannianUniversalSubgroupIso G k`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus`: the
  inverse image of `L` in `G(k, f^* H~)` is `L_X`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`: `L_X` is
  the base change of `L` along `f`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup_eq_mapIso_baseChange`: the universal
  subgroup over `L_X` is the base change of the universal subgroup over `L`, transported to
  `(Spec H ×_{Spec R} X) ×_X L_X`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeUniversalSubgroup`: its underlying scheme is
  the fibre product of the universal subgroup over `L` with `L_X` over `L`.
* `AlgebraicGeometry.Scheme.Hom.isFinite_pullbackTildeUniversalSubgroup`,
  `AlgebraicGeometry.Scheme.Hom.flat_pullbackTildeUniversalSubgroup`,
  `AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_pullbackTildeUniversalSubgroup` and
  `AlgebraicGeometry.Scheme.Hom.finrank_pullbackTildeUniversalSubgroup`: it is finite locally free
  of constant rank `k` over `L_X`.
* `CategoryTheory.Over.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_one`,
  `CategoryTheory.Over.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_mul` and
  `CategoryTheory.Over.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_inv`: the identity,
  multiplication and inversion of `G ×_X L` preserve the universal family over `L`.
* `CategoryTheory.Over.isMonHom_grassmannianHopfIdealLocusFamilyToGrp`: with the induced group
  structure, the inclusion of the universal family is a homomorphism.
* `CategoryTheory.Over.isFinite_grassmannianUniversalSubgroup`,
  `CategoryTheory.Over.flat_grassmannianUniversalSubgroup`,
  `CategoryTheory.Over.locallyOfFinitePresentation_grassmannianUniversalSubgroup` and
  `CategoryTheory.Over.finrank_grassmannianUniversalSubgroup`: the universal subgroup over `L` is
  finite locally free of constant rank `k`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and closed conditions on it.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

section HopfIdealLocus

variable (H : Type u) [Ring H] [HopfAlgebra R H] (k : ℕ)

/-- **The Hopf-ideal locus of a pulled-back Hopf algebra is the inverse image of the affine one.**
For a Hopf algebra `H` over `R` and `f : X ⟶ Spec R`, the inverse image of the closed subscheme of
Hopf ideals of `G(k, H)` along the comparison `G(k, f^* H~) ⟶ G(k, H)` is the closed subscheme of
Hopf ideals of the relative Grassmannian `G(k, f^* H~)`. -/
@[simp]
theorem comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus :
    (schemeHopfIdealLocus R H k).comap (f.pullbackTildeGrassmannianHom (.of R H) k) =
      f.pullbackTildeGrassmannianHopfIdealLocus H k := by
  -- compare the inverse images on the parts over the affine opens of `X`
  have key (U : X.affineOpens) :
      (schemeHopfIdealLocus R H k).comap
          (Modules.grassmannianι _ k U ≫ f.pullbackTildeGrassmannianHom (.of R H) k) =
        (f.pullbackTildeGrassmannianHopfIdealLocus H k).comap (Modules.grassmannianι _ k U) := by
    let := f.sectionsAlgebra U.val
    rw [grassmannianι_pullbackTildeGrassmannianHom_eq_comp_baseChangeHom, comap_comp,
      comap_baseChangeHom_schemeHopfIdealLocus,
      pullbackTildeGrassmannianHopfIdealLocus_def,
      Modules.comap_grassmannianι_grassmannianHopfIdealLocus]
  exact ext_of_comap_openCover (Modules.grassmannianOpenCover _ k) fun U ↦
    (comap_comp _ _ _).symm.trans (key U)

/-- The morphism from the closed subscheme of Hopf ideals of `G(k, f^* H~)` to the closed subscheme
of Hopf ideals of `G(k, H)`, induced by the comparison `G(k, f^* H~) ⟶ G(k, H)`. It exhibits the
former as the base change of the latter along `f`
(`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom`). -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocusHom :
    (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme ⟶
      (schemeHopfIdealLocus R H k).subscheme :=
  subschemeMap _ _ (f.pullbackTildeGrassmannianHom (.of R H) k)
    (le_map_iff_comap_le.2 (f.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus H k).le)

/-- The morphism of Hopf-ideal loci is the restriction of the comparison of Grassmannians. -/
@[reassoc (attr := simp)]
theorem pullbackTildeGrassmannianHopfIdealLocusHom_subschemeι :
    f.pullbackTildeGrassmannianHopfIdealLocusHom H k ≫ (schemeHopfIdealLocus R H k).subschemeι =
      (f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
        f.pullbackTildeGrassmannianHom (.of R H) k :=
  subschemeMap_subschemeι _ _ _ _

/-- **Base change of the Hopf-ideal locus to an arbitrary scheme.** For a Hopf algebra `H` over
`R` and `f : X ⟶ Spec R`, the closed subscheme of Hopf ideals of the relative Grassmannian
`G(k, f^* H~)`, as a scheme over `X`, is the base change along `f` of the closed subscheme of Hopf
ideals of `G(k, H)`, as a scheme over `Spec R`. -/
theorem isPullback_pullbackTildeGrassmannianHopfIdealLocusHom :
    IsPullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)
      ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
        Modules.grassmannianToBase _ k)
      ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) f :=
  isPullback_subschemeMap_of_eq
    (f.comap_pullbackTildeGrassmannianHom_schemeHopfIdealLocus H k).symm
    (f.isPullback_pullbackTildeGrassmannianHom (.of R H) k).flip

end HopfIdealLocus

section UniversalSubgroup

open TauCeti Opposite

variable (H : Type u) [CommRing H] [HopfAlgebra R H] (k : ℕ)

/-- The base change of the group scheme `Spec H ×_{Spec R} X` over `X` to the closed subscheme
`L_X` of Hopf ideals of the relative Grassmannian `G(k, f^* H~)`. It is the ambient group scheme of
the universal subgroup `AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup`. -/
@[expose] noncomputable def pullbackTildeGrassmannianHopfIdealLocusGrp :
    Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme) :=
  (Over.pullback ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
      Modules.grassmannianToBase _ k)).mapGrp.obj
    ((Over.pullback f).mapGrp.obj ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))))

/-- The base change along `L_X ⟶ L` of the ambient group scheme `Spec H ×_{Spec R} L` of the
affine universal subgroup is the ambient group scheme `(Spec H ×_{Spec R} X) ×_X L_X` of the
relative one: both are base changes of `Spec H` along the same morphism `L_X ⟶ Spec R`. -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocusGrpIso :
    (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.obj
        (schemeHopfIdealLocusGrp R H k) ≅
      f.pullbackTildeGrassmannianHopfIdealLocusGrp H k :=
  (Over.mapGrpPullbackCompOfEq _
      (f.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom H k).w).app
      ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))) ≪≫
    ((Over.mapGrpPullbackCompOfEq _ rfl).app
      ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)))).symm

/-- The identification of ambient group schemes is compatible with the projections to `Spec H`. -/
@[reassoc (attr := simp)]
theorem pullbackTildeGrassmannianHopfIdealLocusGrpIso_hom_hom_hom_left_fst_fst :
    (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom.hom.hom.left ≫
        pullback.fst (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R H))) f)
          ((f.pullbackTildeGrassmannianHopfIdealLocus H k).subschemeι ≫
            Modules.grassmannianToBase _ k) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R H))) f =
      pullback.fst (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R H)))
          ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k))
          (f.pullbackTildeGrassmannianHopfIdealLocusHom H k) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R H)))
          ((schemeHopfIdealLocus R H k).subschemeι ≫ toSpec R H k) := by
  let G := (hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))
  have w := (f.isPullback_pullbackTildeGrassmannianHopfIdealLocusHom H k).w
  -- Unfolding the definition, `h` is `Iso.trans_hom`, `Iso.symm_hom`, `Iso.app_hom`,
  -- `Iso.app_inv`, `Grp.comp'`, `Mon.comp_hom'` and `Over.comp_left`, each of which holds by
  -- `rfl`. They cannot be applied by `rw` or `simp`: the source of the first factor is the
  -- `Functor.comp` object `((Over.pullback _).mapGrp ⋙ (Over.pullback _).mapGrp).obj G`, which
  -- agrees with `(Over.pullback _).mapGrp.obj (schemeHopfIdealLocusGrp R H k)` only after
  -- unfolding `schemeHopfIdealLocusGrp`.
  have h : (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom.hom.hom.left =
      ((Over.mapGrpPullbackCompOfEq _ w).hom.app G).hom.hom.left ≫
        ((Over.mapGrpPullbackCompOfEq _ (rfl : _ ≫ f = _)).inv.app G).hom.hom.left :=
    (rfl)
  rw [h, Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app,
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  -- For the same reason the intermediate objects of this composite match those of the
  -- projection lemmas only up to unfolding, so we compose the lemmas rather than rewrite.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ G.X)).trans
      (Over.pullbackCompIsoOfEq_hom_app_left_fst w G.X))

/-- **The universal subgroup over the Hopf-ideal locus of a pulled-back Hopf algebra.** For a
commutative Hopf algebra `H` over `R` and `f : X ⟶ Spec R`, write `L_X` for the closed subscheme
of Hopf ideals of the relative Grassmannian `G(k, f^* H~)` and `L` for that of `G(k, H)`. This is
the closed subgroup scheme of the base change `(Spec H ×_{Spec R} X) ×_X L_X` of the group scheme
`Spec H ×_{Spec R} X` to `L_X` obtained by base change along `L_X ⟶ L` from the universal subgroup
`Module.Grassmannian.universalSubgroup R H k`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroup_eq_mapIso_baseChange`). It is finite
locally free of rank `k` over `L_X`. -/
noncomputable def pullbackTildeUniversalSubgroup :
    ClosedSubgroupScheme (f.pullbackTildeGrassmannianHopfIdealLocusGrp H k) :=
  ClosedSubgroupScheme.mk
    ((Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.map
        (universalSubgroup R H k).val.arrow ≫
      (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom)

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` is the base change of the universal
subgroup over the Hopf-ideal locus of `H` along `L_X ⟶ L`, transported to the ambient group scheme
`(Spec H ×_{Spec R} X) ×_X L_X`. -/
theorem pullbackTildeUniversalSubgroup_eq_mapIso_baseChange :
    f.pullbackTildeUniversalSubgroup H k =
      ClosedSubgroupScheme.mapIso (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k)
        ((universalSubgroup R H k).baseChange
          (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)) := by
  rw [ClosedSubgroupScheme.baseChange_def, ClosedSubgroupScheme.mapIso_mk,
    pullbackTildeUniversalSubgroup]

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` is the base change along
`L_X ⟶ L` of the universal subgroup over the Hopf-ideal locus of `H`, as a group scheme over
`L_X`. -/
noncomputable def pullbackTildeUniversalSubgroupIso :
    ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)) ≅
      (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.obj
        ((universalSubgroup R H k).val : Grp (Over (schemeHopfIdealLocus R H k).subscheme)) :=
  ClosedSubgroupScheme.mkIso _

/-- Under `AlgebraicGeometry.Scheme.Hom.pullbackTildeUniversalSubgroupIso`, the inclusion of the
universal subgroup over `L_X` is the base change of the inclusion of the universal subgroup over
`L`, followed by the identification of the ambient group schemes. -/
@[reassoc (attr := simp)]
theorem pullbackTildeUniversalSubgroupIso_inv_arrow :
    (f.pullbackTildeUniversalSubgroupIso H k).inv ≫
        (f.pullbackTildeUniversalSubgroup H k).val.arrow =
      (Over.pullback (f.pullbackTildeGrassmannianHopfIdealLocusHom H k)).mapGrp.map
          (universalSubgroup R H k).val.arrow ≫
        (f.pullbackTildeGrassmannianHopfIdealLocusGrpIso H k).hom :=
  ClosedSubgroupScheme.mkIso_inv_comp_arrow _

/-- **The universal subgroup over `L_X` is the base change of the one over `L`.**
The underlying scheme of the universal subgroup over the Hopf-ideal locus `L_X` of `f^* H~` is
the fibre product over the Hopf-ideal locus `L` of `H` of the universal subgroup over `L` and
`L_X ⟶ L`. -/
theorem isPullback_pullbackTildeUniversalSubgroup :
    IsPullback
      ((f.pullbackTildeUniversalSubgroupIso H k).hom.hom.hom.left ≫ pullback.fst _ _)
      ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom
      ((universalSubgroup R H k).val : Grp (Over (schemeHopfIdealLocus R H k).subscheme)).X.hom
      (f.pullbackTildeGrassmannianHopfIdealLocusHom H k) := by
  let e := (Grp.forget _ ⋙ Over.forget _).mapIso (f.pullbackTildeUniversalSubgroupIso H k)
  refine (IsPullback.of_hasPullback _ _).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    exact (e.inv_hom_id_assoc _).symm
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      ← (f.pullbackTildeUniversalSubgroupIso H k).hom.hom.hom.w]
    exact (e.inv_hom_id_assoc _).symm

/-- The universal subgroup over `L_X` is finite locally free of rank `k`: it is the base change of
the universal subgroup over `L`, which is. -/
private theorem finiteLocallyFree_pullbackTildeUniversalSubgroup :
    IsFinite ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      AlgebraicGeometry.Flat ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      LocallyOfFinitePresentation ((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom ∧
      ∀ s, (((f.pullbackTildeUniversalSubgroup H k).val :
        Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom).finrank s =
          k := by
  refine (finiteLocallyFree_iff_of_iso ((Grp.forget _).mapIso
    (f.pullbackTildeUniversalSubgroupIso H k))).2 ⟨?_, ?_, ?_, fun s ↦ ?_⟩
  · exact inferInstanceAs (IsFinite (pullback.snd _ _))
  · exact inferInstanceAs (AlgebraicGeometry.Flat (pullback.snd _ _))
  · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  · exact (Scheme.Hom.finrank_pullback_snd _ _ s).trans (finrank_universalSubgroup _)

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` is finite over it. -/
instance isFinite_pullbackTildeUniversalSubgroup :
    IsFinite ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).1

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` is flat over it. -/
instance flat_pullbackTildeUniversalSubgroup :
    AlgebraicGeometry.Flat ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.1

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` is locally of finite
presentation over it. -/
instance locallyOfFinitePresentation_pullbackTildeUniversalSubgroup :
    LocallyOfFinitePresentation ((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.2.1

/-- The universal subgroup over the Hopf-ideal locus of `f^* H~` has constant rank `k`. -/
theorem finrank_pullbackTildeUniversalSubgroup
    (s : (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme) :
    (((f.pullbackTildeUniversalSubgroup H k).val :
      Grp (Over (f.pullbackTildeGrassmannianHopfIdealLocus H k).subscheme)).X.hom).finrank s = k :=
  (f.finiteLocallyFree_pullbackTildeUniversalSubgroup H k).2.2.2 s

end UniversalSubgroup

end AlgebraicGeometry.Scheme.Hom

/-! ### The universal subgroup over a general base -/

open scoped MonObj
open MonoidalCategory

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (k : ℕ)

/-- The base change `G ×_X L` of the group scheme `G` to the closed subscheme `L` of Hopf ideals
of the relative Grassmannian `G(k, π_* 𝒪_G)`, as a group scheme over `L`. Its underlying scheme is
the fibre product of `G ⟶ X` and `L ⟶ X`. -/
@[expose] noncomputable def grassmannianHopfIdealLocusGrp :
    Grp (Over (G.grassmannianHopfIdealLocus k).subscheme) :=
  (Over.pullback ((G.grassmannianHopfIdealLocus k).subschemeι ≫
    Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)).mapGrp.obj
      (Grp.mk G)

section Inclusion

/-- The inclusion of the universal family over `L` into `G ×_X L`, as a morphism of schemes. -/
private noncomputable def familyToPullback :
    G.grassmannianHopfIdealLocusFamily k ⟶
      Limits.pullback G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) :=
  pullback.lift (G.grassmannianHopfIdealLocusFamilyι k ≫
      (G.hom.grassmannianUniversalIdeal k).subschemeι ≫ pullback.snd _ _)
    (G.grassmannianHopfIdealLocusFamilyHom k) <| by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      exact (G.isPullback_grassmannianHopfIdealLocusFamily k).w_assoc _

@[reassoc]
private theorem familyToPullback_fst :
    familyToPullback G k ≫ pullback.fst _ _ =
      G.grassmannianHopfIdealLocusFamilyι k ≫ (G.hom.grassmannianUniversalIdeal k).subschemeι ≫
        pullback.snd _ _ :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem familyToPullback_snd :
    familyToPullback G k ≫ pullback.snd _ _ = G.grassmannianHopfIdealLocusFamilyHom k :=
  pullback.lift_snd _ _ _

/-- The closed immersion `G ×_X L ⟶ G(k, π_* 𝒪_G) ×_X G`, the base change of `L ⟶ G(k, π_* 𝒪_G)`.
-/
private noncomputable def pullbackToGrassmannian :
    Limits.pullback G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) ⟶
      Limits.pullback (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)
        G.hom :=
  pullback.lift (pullback.snd _ _ ≫ (G.grassmannianHopfIdealLocus k).subschemeι) (pullback.fst _ _)
    ((Category.assoc _ _ _).trans pullback.condition.symm)

private instance : IsClosedImmersion (pullbackToGrassmannian G k) := by
  have h : IsPullback (pullbackToGrassmannian G k) (pullback.snd _ _) (pullback.fst _ _)
      (G.grassmannianHopfIdealLocus k).subschemeι := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    rw [show pullbackToGrassmannian G k ≫ pullback.snd _ _ = pullback.fst _ _ from
      pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback h.flip inferInstance

private theorem familyToPullback_pullbackToGrassmannian :
    familyToPullback G k ≫ pullbackToGrassmannian G k =
      G.grassmannianHopfIdealLocusFamilyι k ≫ (G.hom.grassmannianUniversalIdeal k).subschemeι := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullbackToGrassmannian, pullback.lift_fst, familyToPullback_snd_assoc,
      Category.assoc]
    exact (G.isPullback_grassmannianHopfIdealLocusFamily k).w.symm
  · rw [Category.assoc, pullbackToGrassmannian, pullback.lift_snd, familyToPullback_fst,
      Category.assoc]

private instance : IsClosedImmersion (familyToPullback G k) := by
  have : IsClosedImmersion (familyToPullback G k ≫ pullbackToGrassmannian G k) := by
    rw [familyToPullback_pullbackToGrassmannian]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullbackToGrassmannian G k)

/-- The inclusion of the universal family over the Hopf-ideal locus `L` into the base change
`G ×_X L` of `G`, as a morphism over `L`. It is a closed immersion, and a homomorphism for the
group structure on the universal family
(`CategoryTheory.Over.isMonHom_grassmannianHopfIdealLocusFamilyToGrp`). -/
noncomputable def grassmannianHopfIdealLocusFamilyToGrp :
    Over.mk (G.grassmannianHopfIdealLocusFamilyHom k) ⟶ (G.grassmannianHopfIdealLocusGrp k).X :=
  Over.homMk (familyToPullback G k) (familyToPullback_snd G k)

/-- The component in `G` of the inclusion of the universal family into `G ×_X L` is the
projection of the universal quotient closed subscheme to `G`. -/
@[simp, reassoc]
theorem grassmannianHopfIdealLocusFamilyToGrp_left_fst :
    (G.grassmannianHopfIdealLocusFamilyToGrp k).left ≫
        pullback.fst G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) =
      G.grassmannianHopfIdealLocusFamilyι k ≫ (G.hom.grassmannianUniversalIdeal k).subschemeι ≫
        pullback.snd _ _ :=
  familyToPullback_fst G k

/-- The component in `L` of the inclusion of the universal family into `G ×_X L` is the
projection of the universal family to `L`. -/
@[simp, reassoc]
theorem grassmannianHopfIdealLocusFamilyToGrp_left_snd :
    (G.grassmannianHopfIdealLocusFamilyToGrp k).left ≫
        pullback.snd G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k) =
      G.grassmannianHopfIdealLocusFamilyHom k :=
  familyToPullback_snd G k

/-- The inclusion of the universal family into `G ×_X L` is a closed immersion. -/
instance isClosedImmersion_grassmannianHopfIdealLocusFamilyToGrp_left :
    IsClosedImmersion (G.grassmannianHopfIdealLocusFamilyToGrp k).left :=
  inferInstanceAs (IsClosedImmersion (familyToPullback G k))

end Inclusion

/-! Over an affine open `U` of `X`, with `R = Γ(X, U)` and `H = Γ(G ×_X Spec R, ⊤)`, the part of
`G ×_X L` over the part `L_U` of `L` over `U` is the base change of the group scheme
`Spec H ×_{Spec R} L(H)` over the Hopf-ideal locus `L(H)` of `G(k, H)` along the isomorphism
`CategoryTheory.Over.toSchemeHopfIdealLocus G k U : L_U ≅ L(H)`, through a comparison morphism
compatible with the multiplications. The universal family over `L_U` is the inverse image of the
universal family over `L(H)`. -/

section AffineOpen

/-- The projection from `G ×_X L` to `G`. -/
private noncomputable abbrev ambFst : (G.grassmannianHopfIdealLocusGrp k).X.left ⟶ G.left :=
  pullback.fst G.hom ((G.grassmannianHopfIdealLocus k).subschemeι ≫
    Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)

@[reassoc]
private theorem ambFst_w : ambFst G k ≫ G.hom = (G.grassmannianHopfIdealLocusGrp k).X.hom ≫
    (G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k :=
  pullback.condition

private theorem ambFst_mul : μ[(G.grassmannianHopfIdealLocusGrp k).X].left ≫ ambFst G k =
    pullback.map _ _ _ _ (ambFst G k) (ambFst G k) _ (ambFst_w G k).symm (ambFst_w G k).symm ≫
      μ[G].left :=
  TauCeti.GroupScheme.pullback_mul_left_fst (G := G) _

variable (U : X.affineOpens)

/-- The part of `G ×_X L` over the part `L_U` of `L` over `U`. -/
private noncomputable abbrev grpU :
    Over (Limits.pullback (G.grassmannianHopfIdealLocus k).subschemeι
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) :=
  ((Over.pullback (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
    (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U))).mapGrp.obj
      (G.grassmannianHopfIdealLocusGrp k)).X

/-- The inclusion of the part of `G ×_X L` over `L_U` into `G ×_X L`. -/
private noncomputable def locFst :
    (grpU G k U).left ⟶ (G.grassmannianHopfIdealLocusGrp k).X.left :=
  pullback.fst _ _

@[reassoc]
private theorem locFst_w : locFst G k U ≫ (G.grassmannianHopfIdealLocusGrp k).X.hom =
    (grpU G k U).hom ≫ pullback.fst _ _ :=
  pullback.condition

private theorem locFst_mul : μ[grpU G k U].left ≫ locFst G k U =
    pullback.map _ _ _ _ (locFst G k U) (locFst G k U) _ (locFst_w G k U).symm
      (locFst_w G k U).symm ≫ μ[(G.grassmannianHopfIdealLocusGrp k).X].left :=
  TauCeti.GroupScheme.pullback_mul_left_fst (G := (G.grassmannianHopfIdealLocusGrp k).X) _

/-- The base change `G ×_X Spec Γ(X, U)` of `G` to the affine open `U`. -/
private noncomputable abbrev grpSpec : Over (Spec Γ(X, U.val)) :=
  ((Over.pullback U.property.fromSpec).mapGrp.obj (Grp.mk G)).X

/-- The projection from `G ×_X Spec Γ(X, U)` to `G`. -/
private noncomputable abbrev specFst : (grpSpec G U).left ⟶ G.left := pullback.fst _ _

omit [IsAffineHom G.hom] in
@[reassoc]
private theorem specFst_w : specFst G U ≫ G.hom = (grpSpec G U).hom ≫ U.property.fromSpec :=
  pullback.condition

omit [IsAffineHom G.hom] in
private theorem specFst_mul : μ[grpSpec G U].left ≫ specFst G U =
    pullback.map _ _ _ _ (specFst G U) (specFst G U) _ (specFst_w G U).symm
      (specFst_w G U).symm ≫ μ[G].left :=
  TauCeti.GroupScheme.pullback_mul_left_fst (G := G) _

omit [IsAffineHom G.hom] in
private theorem grpSpec_hom_ext {T : Scheme.{u}} {a b : T ⟶ (grpSpec G U).left}
    (h₁ : a ≫ specFst G U = b ≫ specFst G U)
    (h₂ : a ≫ (grpSpec G U).hom = b ≫ (grpSpec G U).hom) :
    a = b :=
  pullback.hom_ext h₁ h₂

/-- The morphism `L_U ⟶ Spec Γ(X, U)`. -/
private noncomputable abbrev locToSpec :
    Limits.pullback (G.grassmannianHopfIdealLocus k).subschemeι
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) ⟶ Spec Γ(X, U.val) :=
  pullback.snd _ _ ≫ toSpec Γ(X, U.val) Γ(G.hom.pushforwardStructureAlgebra.X, U.val) k

private theorem locToSpec_fromSpec : locToSpec G k U ≫ U.property.fromSpec =
    pullback.fst _ _ ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k := by
  rw [Category.assoc, ← Scheme.Modules.grassmannianι_toBase, pullback.condition_assoc]

/-- `CategoryTheory.Over.toSchemeHopfIdealLocus` lies over `Spec Γ(X, U)`. -/
private theorem toSchemeHopfIdealLocus_toSpec : G.toSchemeHopfIdealLocus k U ≫
    (schemeHopfIdealLocus Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).subschemeι ≫ toSpec _ _ k = locToSpec G k U := by
  rw [toSchemeHopfIdealLocus_subschemeι_assoc]
  -- `rw [schemeIsoOfLinearEquiv_hom_toSpec]` cannot match: the goal uses `U.property` as a proof
  -- of `IsAffineOpen U`, which holds only after unfolding `X.affineOpens`.
  exact congrArg (pullback.snd _ _ ≫ ·)
    (schemeIsoOfLinearEquiv_hom_toSpec (k := k) (G.hom.pushforwardSectionsLinearEquiv U.property))

/-- The projection from the part of `G ×_X L` over `L_U` to `G ×_X Spec Γ(X, U)`. -/
private noncomputable def toGrpSpec : (grpU G k U).left ⟶ (grpSpec G U).left :=
  pullback.lift (locFst G k U ≫ ambFst G k) ((grpU G k U).hom ≫ locToSpec G k U) <| by
    rw [Category.assoc, ambFst_w, locFst_w_assoc, Category.assoc, locToSpec_fromSpec]

@[reassoc]
private theorem toGrpSpec_fst : toGrpSpec G k U ≫ specFst G U = locFst G k U ≫ ambFst G k :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem toGrpSpec_hom : toGrpSpec G k U ≫ (grpSpec G U).hom =
    (grpU G k U).hom ≫ locToSpec G k U :=
  pullback.lift_snd _ _ _

/-- Let `P` be a monoid scheme over `Y` with a multiplicative projection `pr` to a monoid scheme
`M` over `Z`, lying over `s : Y ⟶ Z`, such that `pr` and the structure morphism of `P` are jointly
monomorphic. A morphism `φ` to `P` from a monoid scheme `A`, lying over `t`, is then compatible
with the multiplications as soon as its projection `ψ` to `M` is. -/
private theorem mul_comp_eq_of_mul_comp_pr {Y Y' Z : Scheme.{u}} {A : Over Y'} [MonObj A]
    {P : Over Y} [MonObj P] {M : Over Z} [MonObj M] {s : Y ⟶ Z} {pr : P.left ⟶ M.left}
    (pr_w : pr ≫ M.hom = P.hom ≫ s)
    (pr_mul : μ[P].left ≫ pr = pullback.map _ _ _ _ pr pr s pr_w.symm pr_w.symm ≫ μ[M].left)
    (ext : ∀ {T : Scheme.{u}} {a b : T ⟶ P.left}, a ≫ pr = b ≫ pr → a ≫ P.hom = b ≫ P.hom → a = b)
    {t : Y' ⟶ Y} {φ : A.left ⟶ P.left} (hφ : φ ≫ P.hom = A.hom ≫ t) {ψ : A.left ⟶ M.left}
    (hψ : φ ≫ pr = ψ) {u : Y' ⟶ Z} (hu : ψ ≫ M.hom = A.hom ≫ u)
    (hμ : μ[A].left ≫ ψ = pullback.map _ _ _ _ ψ ψ u hu.symm hu.symm ≫ μ[M].left) :
    μ[A].left ≫ φ = pullback.map _ _ _ _ φ φ t hφ.symm hφ.symm ≫ μ[P].left := by
  apply ext
  · rw [Category.assoc, Category.assoc, hψ, hμ, pr_mul, pullback.map_comp_assoc]
    congr 1
    apply pullback.hom_ext <;> simp [hψ]
  · have h₁ := Over.w μ[A]
    have h₂ := Over.w μ[P]
    simp only [Over.tensorObj_hom] at h₁ h₂
    simp only [Category.assoc, hφ, reassoc_of% h₁, h₂, pullback.lift_fst_assoc]

private theorem toGrpSpec_mul : μ[grpU G k U].left ≫ toGrpSpec G k U =
    pullback.map _ _ _ _ (toGrpSpec G k U) (toGrpSpec G k U) (locToSpec G k U)
      (toGrpSpec_hom G k U).symm (toGrpSpec_hom G k U).symm ≫ μ[grpSpec G U].left :=
  mul_comp_eq_of_mul_comp_pr (specFst_w G U) (specFst_mul G U) (grpSpec_hom_ext G U)
    (toGrpSpec_hom G k U) (toGrpSpec_fst G k U)
    (u := pullback.fst _ _ ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
      Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)
    (by rw [Category.assoc, ambFst_w, locFst_w_assoc]) <| by
    rw [← Category.assoc, locFst_mul, Category.assoc, ambFst_mul, pullback.map_comp_assoc]

/-- The identification of `G ×_X Spec Γ(X, U)` with `Spec H`. -/
private noncomputable def specIso : (grpSpec G U).left ⟶
    ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X.left :=
  (CommRingCat.globalSectionsSpecIso Γ(X, U.val)
    (Limits.pullback G.hom U.property.fromSpec)).hom.hom.hom.left

private theorem specIso_eq :
    specIso G U = (Limits.pullback G.hom U.property.fromSpec).isoSpec.hom :=
  CommRingCat.globalSectionsSpecIso_hom_left _ _

private instance : IsIso (specIso G U) := by
  rw [specIso_eq]
  exact Iso.isIso_hom _

private theorem specIso_w : specIso G U ≫
    ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X.hom =
      (grpSpec G U).hom ≫ 𝟙 _ :=
  (Over.w (CommRingCat.globalSectionsSpecIso Γ(X, U.val)
    (Limits.pullback G.hom U.property.fromSpec)).hom.hom.hom).trans (Category.comp_id _).symm

private theorem specIso_mul : μ[grpSpec G U].left ≫ specIso G U =
    pullback.map _ _ _ _ (specIso G U) (specIso G U) (𝟙 _) (specIso_w G U).symm
      (specIso_w G U).symm ≫
      μ[((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
        Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X].left := by
  have h := congrArg Over.Hom.left (IsMonHom.mul_hom (CommRingCat.globalSectionsSpecIso
    Γ(X, U.val) (Limits.pullback G.hom U.property.fromSpec)).hom.hom.hom)
  rw [Over.comp_left, Over.comp_left, Over.tensorHom_left] at h
  exact h

/-- The projection from `Spec H ×_{Spec R} L(H)` to `Spec H`. -/
private noncomputable abbrev affFst : (schemeHopfIdealLocusGrp Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).X.left ⟶
    ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X.left :=
  pullback.fst _ _

private theorem affFst_w : affFst G k U ≫
    ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X.hom =
    (schemeHopfIdealLocusGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).X.hom ≫ (schemeHopfIdealLocus _ _ k).subschemeι ≫ toSpec _ _ k :=
  pullback.condition

private theorem affFst_mul : μ[(schemeHopfIdealLocusGrp Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).X].left ≫ affFst G k U =
    pullback.map _ _ _ _ (affFst G k U) (affFst G k U) _ (affFst_w G k U).symm
      (affFst_w G k U).symm ≫
      μ[((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
        Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X].left :=
  TauCeti.GroupScheme.pullback_mul_left_fst
    (G := ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X) _

private theorem affGrp_hom_ext {T : Scheme.{u}} {a b : T ⟶ (schemeHopfIdealLocusGrp Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).X.left}
    (h₁ : a ≫ affFst G k U = b ≫ affFst G k U)
    (h₂ : a ≫ (schemeHopfIdealLocusGrp _ _ k).X.hom = b ≫ (schemeHopfIdealLocusGrp _ _ k).X.hom) :
    a = b :=
  pullback.hom_ext h₁ h₂

/-- The comparison morphism from the part of `G ×_X L` over `L_U` to `Spec H ×_{Spec R} L(H)`,
lying over `CategoryTheory.Over.toSchemeHopfIdealLocus G k U`. -/
private noncomputable def toAffGrp : (grpU G k U).left ⟶ (schemeHopfIdealLocusGrp Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).X.left :=
  pullback.lift (toGrpSpec G k U ≫ specIso G U)
      ((grpU G k U).hom ≫ G.toSchemeHopfIdealLocus k U) <| by
    rw [Category.assoc, specIso_w, Category.comp_id, toGrpSpec_hom, Category.assoc,
      toSchemeHopfIdealLocus_toSpec]

@[reassoc]
private theorem toAffGrp_fst : toAffGrp G k U ≫ affFst G k U = toGrpSpec G k U ≫ specIso G U :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem toAffGrp_hom : toAffGrp G k U ≫ (schemeHopfIdealLocusGrp _ _ k).X.hom =
    (grpU G k U).hom ≫ G.toSchemeHopfIdealLocus k U :=
  pullback.lift_snd _ _ _

private theorem toAffGrp_mul : μ[grpU G k U].left ≫ toAffGrp G k U =
    pullback.map _ _ _ _ (toAffGrp G k U) (toAffGrp G k U) (G.toSchemeHopfIdealLocus k U)
      (toAffGrp_hom G k U).symm (toAffGrp_hom G k U).symm ≫
      μ[(schemeHopfIdealLocusGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
        k).X].left :=
  mul_comp_eq_of_mul_comp_pr (affFst_w G k U) (affFst_mul G k U) (affGrp_hom_ext G k U)
    (toAffGrp_hom G k U) (toAffGrp_fst G k U) (u := locToSpec G k U ≫ 𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (toGrpSpec G k U ≫ ·) (specIso_w G U)).trans
      (toGrpSpec_hom_assoc G k U _))) <| by
    rw [← Category.assoc, toGrpSpec_mul, Category.assoc, specIso_mul, pullback.map_comp_assoc]

/-- The part of `G ×_X L` over `L_U` is the base change of `Spec H ×_{Spec R} L(H)` along
`CategoryTheory.Over.toSchemeHopfIdealLocus G k U`. -/
private theorem isPullback_toAffGrp : IsPullback (toAffGrp G k U) (grpU G k U).hom
    (schemeHopfIdealLocusGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).X.hom
    (G.toSchemeHopfIdealLocus k U) := by
  have h₁ : IsPullback (toGrpSpec G k U) (grpU G k U).hom (grpSpec G U).hom
      (locToSpec G k U) := by
    refine IsPullback.of_right ?_ (toGrpSpec_hom G k U) (IsPullback.of_hasPullback G.hom _)
    rw [toGrpSpec_fst, locToSpec_fromSpec]
    exact (IsPullback.of_hasPullback (G.grassmannianHopfIdealLocusGrp k).X.hom _).paste_horiz
      (IsPullback.of_hasPullback G.hom _)
  have h₂ := h₁.paste_horiz (IsPullback.of_horiz_isIso ⟨specIso_w G U⟩)
  refine IsPullback.of_right ?_ (toAffGrp_hom G k U) (IsPullback.of_hasPullback
    ((hopfSpec (CommRingCat.of Γ(X, U.val))).obj (Opposite.op (CommHopfAlgCat.of Γ(X, U.val)
      Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)))).X.hom _)
  rw [toAffGrp_fst, toSchemeHopfIdealLocus_toSpec, ← Category.comp_id (locToSpec G k U)]
  exact h₂

/-- The inclusion of the part of the universal family over `L_U` into the part of `G ×_X L` over
`L_U`. -/
private noncomputable def familyToGrpU : Limits.pullback (G.grassmannianHopfIdealLocusFamilyHom k)
      (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) ⟶
    (grpU G k U).left :=
  pullback.map _ _ _ _ (G.grassmannianHopfIdealLocusFamilyToGrp k).left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w (G.grassmannianHopfIdealLocusFamilyToGrp k)).symm)
    (by simp)

@[reassoc]
private theorem familyToGrpU_locFst : familyToGrpU G k U ≫ locFst G k U =
    pullback.fst _ _ ≫ (G.grassmannianHopfIdealLocusFamilyToGrp k).left :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem familyToGrpU_hom : familyToGrpU G k U ≫ (grpU G k U).hom = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private theorem isPullback_familyToGrpU_locFst : IsPullback (familyToGrpU G k U)
    (pullback.fst _ _) (locFst G k U) (G.grassmannianHopfIdealLocusFamilyToGrp k).left := by
  have t : IsPullback (locFst G k U) (grpU G k U).hom (G.grassmannianHopfIdealLocusGrp k).X.hom
      (pullback.fst (G.grassmannianHopfIdealLocus k).subschemeι
        (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U)) :=
    IsPullback.of_hasPullback _ _
  refine (IsPullback.of_bot ?_ (familyToGrpU_locFst G k U).symm t).flip
  rw [familyToGrpU_hom, Over.w (G.grassmannianHopfIdealLocusFamilyToGrp k)]
  exact IsPullback.of_hasPullback _ _

/-- `AlgebraicGeometry.Scheme.Hom.grassmannianPullbackToPullbackFromSpec`, with its target written
as the base change of the group scheme `G`. -/
private noncomputable def chartToGrpSpec : Limits.pullback
      (pullback.fst (Scheme.Modules.grassmannianToBase G.hom.pushforwardStructureAlgebra.X k)
        G.hom)
      (Scheme.Modules.grassmannianι G.hom.pushforwardStructureAlgebra.X k U) ⟶
    (grpSpec G U).left :=
  G.hom.grassmannianPullbackToPullbackFromSpec k U

@[reassoc]
private theorem chartToGrpSpec_fst : chartToGrpSpec G k U ≫ specFst G U =
    pullback.fst _ _ ≫ pullback.snd _ _ :=
  Scheme.Hom.grassmannianPullbackToPullbackFromSpec_fst G.hom k U

@[reassoc]
private theorem chartToGrpSpec_hom : chartToGrpSpec G k U ≫ (grpSpec G U).hom =
    pullback.snd _ _ ≫ toSpec _ _ k :=
  Scheme.Hom.grassmannianPullbackToPullbackFromSpec_snd G.hom k U

@[reassoc]
private theorem familyToGrpU_toGrpSpec : familyToGrpU G k U ≫ toGrpSpec G k U =
    G.toComapGrassmannianUniversalIdeal k U ≫ Scheme.IdealSheafData.subschemeι _ ≫
      chartToGrpSpec G k U := by
  apply grpSpec_hom_ext
  · rw [Category.assoc, toGrpSpec_fst, familyToGrpU_locFst_assoc,
      grassmannianHopfIdealLocusFamilyToGrp_left_fst, Category.assoc,
      Category.assoc, chartToGrpSpec_fst, ← subschemeMap_subschemeι_assoc,
      toComapGrassmannianUniversalIdeal_subschemeMap_assoc]
    exact le_map_comap _ _
  · rw [Category.assoc, toGrpSpec_hom, familyToGrpU_hom_assoc, Category.assoc, Category.assoc,
      chartToGrpSpec_hom, toComapGrassmannianUniversalIdeal_subschemeι_snd_assoc]

/-- The square formed by the inclusions of the universal families into the ambient group schemes,
over `L_U` and over `L(H)`, and the comparison morphisms is cartesian. -/
private theorem isPullback_familyToGrpU_toAffGrp : IsPullback (familyToGrpU G k U)
    (G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U) (toAffGrp G k U)
    (schemeHopfIdealLocusFamilyToGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).left := by
  have p : G.toSchemeHopfIdealLocusFamilyOfAffineOpen k U ≫
      (schemeHopfIdealLocusFamilyToGrp Γ(X, U.val)
        Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k).left =
      familyToGrpU G k U ≫ toAffGrp G k U := by
    apply affGrp_hom_ext
    · -- `rw` cannot see through the type of `affFst G k U`, so rewrite by unification
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) schemeHopfIdealLocusFamilyToGrp_left_fst)).trans ?_
      rw [Category.assoc, toAffGrp_fst, familyToGrpU_toGrpSpec_assoc]
      refine (G.toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyι_assoc k U
        _).trans (congrArg (G.toComapGrassmannianUniversalIdeal k U ≫ ·) ?_)
      rw [chartToGrpSpec, specIso_eq]
      exact (subschemeMap_subschemeι_assoc _ _ _ _ _).trans
        (congrArg (_ ≫ ·) (Scheme.Hom.grassmannianPullbackChartHom_snd G.hom k U))
    · rw [Category.assoc, Over.w (schemeHopfIdealLocusFamilyToGrp _ _ k),
        Category.assoc, toAffGrp_hom, familyToGrpU_hom_assoc]
      exact toSchemeHopfIdealLocusFamilyOfAffineOpen_schemeHopfIdealLocusFamilyHom G k U
  refine (IsPullback.of_bot ?_ p (isPullback_toAffGrp G k U)).flip
  rw [familyToGrpU_hom, Over.w (schemeHopfIdealLocusFamilyToGrp _ _ k)]
  exact G.isPullback_toSchemeHopfIdealLocusFamilyOfAffineOpen k U

/-- The inverse image of the universal family over `L(H)` under the comparison morphism is the
inverse image of the universal family over `L` in the part of `G ×_X L` over `L_U`. -/
private theorem comap_toAffGrp_ker :
    (schemeHopfIdealLocusFamilyToGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).left.ker.comap (toAffGrp G k U) =
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap (locFst G k U) := by
  rw [← ker_eq_comap_of_isPullback _ (isPullback_familyToGrpU_toAffGrp G k U),
    ← ker_eq_comap_of_isPullback _ (isPullback_familyToGrpU_locFst G k U)]

/-- Over an affine open `U` of `X`, the part over `L_U` of the universal family is a subgroup
scheme of the part over `L_U` of `G ×_X L`: it is the inverse image of the universal subgroup over
`L(H)` under the comparison morphism. -/
private theorem exists_grpObj_isMonHom_comap_locFst :
    ∃ _ : GrpObj (Over.mk (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (locFst G k U)).subschemeι ≫ (grpU G k U).hom)),
      IsMonHom (Over.homMk ((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (locFst G k U)).subschemeι :
        Over.mk (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (locFst G k U)).subschemeι ≫ (grpU G k U).hom) ⟶ grpU G k U) := by
  have h := TauCeti.GroupScheme.exists_grpObj_isMonHom_comap (G' := grpU G k U)
    (G := (schemeHopfIdealLocusGrp Γ(X, U.val) Γ(Limits.pullback G.hom U.property.fromSpec, ⊤)
      k).X) (toAffGrp_hom G k U) (toAffGrp_mul G k U) _
    ((TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_subschemeι
      (schemeHopfIdealLocusFamilyToGrp Γ(X, U.val)
        Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) k)).mp ⟨inferInstance, inferInstance⟩)
  exact comap_toAffGrp_ker G k U ▸ h

end AffineOpen

/-- The universal family over `L` is a subgroup scheme of `G ×_X L`. Being a subgroup scheme is
local on `L`, and over the open cover of `L` by its parts `L_U` over the affine opens `U` of `X` it
is `CategoryTheory.Over.exists_grpObj_isMonHom_comap_locFst`. -/
private theorem exists_grpObj_isMonHom_grassmannianHopfIdealLocusFamilyToGrp :
    ∃ _ : GrpObj (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)),
      IsMonHom (G.grassmannianHopfIdealLocusFamilyToGrp k) := by
  refine (TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_subschemeι _).mpr ?_
  exact (TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_of_openCover _
    ((Scheme.Modules.grassmannianOpenCover G.hom.pushforwardStructureAlgebra.X k).pullback₁
      (G.grassmannianHopfIdealLocus k).subschemeι)).mpr
    fun U ↦ exists_grpObj_isMonHom_comap_locFst G k U

/-- The identity section of `G ×_X L` factors through the universal family. -/
theorem ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_one :
    (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker ≤
      η[(G.grassmannianHopfIdealLocusGrp k).X].left.ker :=
  ((TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_le _).mp
    (G.exists_grpObj_isMonHom_grassmannianHopfIdealLocusFamilyToGrp k)).1

/-- The product of the two projections of the square of the universal family factors through the
universal family. -/
theorem ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_mul :
    (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker ≤
      ((G.grassmannianHopfIdealLocusFamilyToGrp k ⊗ₘ G.grassmannianHopfIdealLocusFamilyToGrp k) ≫
        μ[(G.grassmannianHopfIdealLocusGrp k).X]).left.ker :=
  ((TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_le _).mp
    (G.exists_grpObj_isMonHom_grassmannianHopfIdealLocusFamilyToGrp k)).2.1

/-- The inverse of the inclusion of the universal family factors through the universal family. -/
theorem ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_inv :
    (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker ≤
      (G.grassmannianHopfIdealLocusFamilyToGrp k ≫
        ι[(G.grassmannianHopfIdealLocusGrp k).X]).left.ker :=
  ((TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_le _).mp
    (G.exists_grpObj_isMonHom_grassmannianHopfIdealLocusFamilyToGrp k)).2.2

/-- The universal family over the Hopf-ideal locus is a group scheme over the Hopf-ideal locus:
the group law of `G ×_X L` restricts to it. -/
noncomputable instance : GrpObj (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)) :=
  TauCeti.GroupScheme.grpObjOfClosedImmersion (G.grassmannianHopfIdealLocusFamilyToGrp k)
    (G.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_one k)
    (G.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_mul k)
    (G.ker_grassmannianHopfIdealLocusFamilyToGrp_left_le_inv k)

/-- The inclusion of the universal family into `G ×_X L` is a homomorphism of group schemes over
the Hopf-ideal locus. -/
instance isMonHom_grassmannianHopfIdealLocusFamilyToGrp :
    IsMonHom (G.grassmannianHopfIdealLocusFamilyToGrp k) :=
  TauCeti.GroupScheme.isMonHom_grpObjOfClosedImmersion _ _ _ _

private instance : IsClosedImmersion (Grp.homMk
    (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
    (G.grassmannianHopfIdealLocusFamilyToGrp k)).hom.hom.left := by
  rw [Grp.homMk_hom_hom]
  infer_instance

/-- **The universal subgroup over the Hopf-ideal locus of a group scheme.** The universal family
over the closed subscheme `L` of Hopf ideals of the relative Grassmannian `G(k, π_* 𝒪_G)`, as a
closed subgroup scheme of the base change `G ×_X L` of `G`
(`CategoryTheory.Over.grassmannianUniversalSubgroupIso`). It is finite locally free of rank `k`
over `L` (`CategoryTheory.Over.finrank_grassmannianUniversalSubgroup`). -/
noncomputable def grassmannianUniversalSubgroup :
    TauCeti.ClosedSubgroupScheme (G.grassmannianHopfIdealLocusGrp k) :=
  TauCeti.ClosedSubgroupScheme.mk
    (Grp.homMk (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
      (G.grassmannianHopfIdealLocusFamilyToGrp k))

/-- The universal subgroup is the universal family over the Hopf-ideal locus with its group
structure. -/
noncomputable def grassmannianUniversalSubgroupIso :
    ((G.grassmannianUniversalSubgroup k).val :
        Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)) ≅
      Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)) :=
  TauCeti.ClosedSubgroupScheme.mkIso _

/-- Under `CategoryTheory.Over.grassmannianUniversalSubgroupIso`, the inclusion of the universal
subgroup is the inclusion of the universal family. -/
@[reassoc (attr := simp)]
theorem grassmannianUniversalSubgroupIso_inv_arrow :
    (G.grassmannianUniversalSubgroupIso k).inv ≫ (G.grassmannianUniversalSubgroup k).val.arrow =
      Grp.homMk (G.grassmannianHopfIdealLocusFamilyToGrp k) :=
  TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow _

/-- The universal subgroup is finite locally free of rank `k`, read off from the universal family
through the canonical isomorphism `TauCeti.ClosedSubgroupScheme.mkIso`. -/
private theorem finiteLocallyFree_grassmannianUniversalSubgroup :
    IsFinite ((G.grassmannianUniversalSubgroup k).val :
        Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom ∧
      AlgebraicGeometry.Flat ((G.grassmannianUniversalSubgroup k).val :
        Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom ∧
      LocallyOfFinitePresentation ((G.grassmannianUniversalSubgroup k).val :
        Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom ∧
      ∀ s, (((G.grassmannianUniversalSubgroup k).val :
        Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom).finrank s = k :=
  (TauCeti.finiteLocallyFree_iff_of_iso
    ((Grp.forget _).mapIso (G.grassmannianUniversalSubgroupIso k))).2
    ⟨inferInstanceAs (IsFinite (G.grassmannianHopfIdealLocusFamilyHom k)),
      inferInstanceAs (AlgebraicGeometry.Flat (G.grassmannianHopfIdealLocusFamilyHom k)),
      inferInstanceAs (LocallyOfFinitePresentation (G.grassmannianHopfIdealLocusFamilyHom k)),
      G.finrank_grassmannianHopfIdealLocusFamilyHom k⟩

/-- The universal subgroup is finite over the Hopf-ideal locus. -/
instance isFinite_grassmannianUniversalSubgroup :
    IsFinite ((G.grassmannianUniversalSubgroup k).val :
      Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom :=
  (G.finiteLocallyFree_grassmannianUniversalSubgroup k).1

/-- The universal subgroup is flat over the Hopf-ideal locus. -/
instance flat_grassmannianUniversalSubgroup :
    AlgebraicGeometry.Flat ((G.grassmannianUniversalSubgroup k).val :
      Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom :=
  (G.finiteLocallyFree_grassmannianUniversalSubgroup k).2.1

/-- The universal subgroup is locally of finite presentation over the Hopf-ideal locus. -/
instance locallyOfFinitePresentation_grassmannianUniversalSubgroup :
    LocallyOfFinitePresentation ((G.grassmannianUniversalSubgroup k).val :
      Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom :=
  (G.finiteLocallyFree_grassmannianUniversalSubgroup k).2.2.1

/-- The universal subgroup has constant rank `k` over the Hopf-ideal locus. -/
theorem finrank_grassmannianUniversalSubgroup (s : (G.grassmannianHopfIdealLocus k).subscheme) :
    (((G.grassmannianUniversalSubgroup k).val :
      Grp (Over (G.grassmannianHopfIdealLocus k).subscheme)).X.hom).finrank s = k :=
  (G.finiteLocallyFree_grassmannianUniversalSubgroup k).2.2.2 s

end CategoryTheory.Over
