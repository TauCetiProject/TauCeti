/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Plucker.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Quotient
import TauCeti.AlgebraicGeometry.Grassmannian.Comap
import TauCeti.AlgebraicGeometry.Grassmannian.Plucker.BaseChange
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The relative Plücker morphism

Let `E` be a quasi-coherent module on a scheme `X` and `k` a natural number. This file constructs
the Plücker morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)` over `X` between relative Grassmannians
(`AlgebraicGeometry.Scheme.Modules.grassmannianPlucker`). On points it sends a rank-`k` quotient
`E ⟶ Q` to the rank-one quotient `⋀ᵏ E ⟶ ⋀ᵏ Q`. We prove that it is a closed immersion and that it
commutes with arbitrary base change `Y ⟶ X`. No finiteness of `E` and no hypothesis on `X` is used.

Over an affine open `U` of `X` the part of `G(k, E)` over `U` is the Grassmannian of the module
`Γ(E, U)`, and `⋀ᵏ Γ(E, U) ≅ Γ(⋀ᵏ E, U)`
(`AlgebraicGeometry.Scheme.Modules.exteriorPowerSectionsEquiv`), so the Plücker morphism of
`Γ(E, U)` (`Module.Grassmannian.pluckerHom`) defines the morphism over `U`. These morphisms are
compatible with restriction because the Plücker morphism of a module commutes with base change of
modules (`IsBaseChange.grassmannianSchemeHom_comp_pluckerHom`).

The target `G(1, ⋀ᵏ E)` parametrizes rank-one quotients of `⋀ᵏ E`, as the projective bundle of
`⋀ᵏ E` does. The resulting embedding `G(k, E) ⟶ P(⋀ᵏ E)` is
`AlgebraicGeometry.Scheme.Modules.pluckerEmbedding`, in
`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker.ProjectiveBundle`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianPlucker E k`: the relative Plücker morphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianPlucker`: over an affine open `U` it
  is the Plücker morphism of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.isClosedImmersion_grassmannianPlucker`: it is a closed
  immersion.
* `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_grassmannianPlucker` and
  `AlgebraicGeometry.Scheme.Hom.isPullback_grassmannianPlucker_pullbackGrassmannianHom`: it
  commutes with base change.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPlucker`: it sends
  the point classifying `q : g^* E ⟶ Q` to the point classifying `g^* ⋀ᵏ E ⟶ ⋀ᵏ Q`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianPlucker_eq_grassmannianClassifyingHom`: it is the
  morphism classifying the determinant of the universal quotient.
* `AlgebraicGeometry.Scheme.Modules.grassmannianPlucker_one`: for `k = 1` it is the isomorphism
  `G(1, E) ⟶ G(1, ⋀¹ E)` induced by `⋀¹ E ≅ E`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its Plücker embedding.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- The Plücker morphism over an affine open `U`: the Plücker morphism of the `Γ(X, U)`-module
`Γ(E, U)`, followed by the identification of `⋀ᵏ Γ(E, U)` with `Γ(⋀ᵏ E, U)`. -/
private def pluckerChartHom (U : X.affineOpens) :
    grassmannianChart E k U ⟶ grassmannianChart ((exteriorPower k).obj E) 1 U :=
  pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
    (schemeIsoOfLinearEquiv 1 (E.exteriorPowerSectionsEquiv U.property k)).hom

/-- The Plücker morphisms over the affine opens are compatible with restriction. -/
private theorem grassmannianChartMap_pluckerChartHom {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ pluckerChartHom E k U =
      pluckerChartHom E k V ≫ grassmannianChartMap ((exteriorPower k).obj E) 1 h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  let _ := restrictionModule ((exteriorPower k).obj E) h
  have _ := isScalarTower_restriction E h
  have _ := isScalarTower_restriction ((exteriorPower k).obj E) h
  rw [grassmannianChartMap_eq, grassmannianChartMap_eq, pluckerChartHom, pluckerChartHom,
    Category.assoc]
  refine IsBaseChange.grassmannianSchemeHom_comp_pluckerHom _ _ _ _ fun m ↦ ?_
  refine (sectionsRestrictionLinearMap_apply _ _ _ _).trans ?_
  refine (congrArg _ (E.exteriorPowerSectionsEquiv_apply U.property k _)).trans ?_
  refine Eq.trans ?_ (E.exteriorPowerSectionsEquiv_apply V.property k _).symm
  refine (E.exteriorPowerSections_restrict_mk (homOfLE h) k m).trans ?_
  refine congrArg _ (congrArg _ (funext fun i ↦ ?_))
  exact (sectionsRestrictionLinearMap_apply _ _ _ _).symm

private theorem grassmannianChartMap_pluckerChartHom_grassmannianι {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ pluckerChartHom E k U ≫
        grassmannianι ((exteriorPower k).obj E) 1 U =
      pluckerChartHom E k V ≫ grassmannianι ((exteriorPower k).obj E) 1 V := by
  rw [← Category.assoc, grassmannianChartMap_pluckerChartHom, Category.assoc,
    grassmannianChartMap_grassmannianι]

/-- **The relative Plücker morphism** `G(k, E) ⟶ G(1, ⋀ᵏ E)` of a quasi-coherent module `E` on a
scheme `X`. Over each affine open `U` of `X` it is the Plücker morphism of the `Γ(X, U)`-module
`Γ(E, U)` (`AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianPlucker`). It sends a
quotient `E ⟶ Q` of rank `k` to its top exterior power `⋀ᵏ E ⟶ ⋀ᵏ Q`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPlucker`). -/
def grassmannianPlucker : grassmannian E k ⟶ grassmannian ((exteriorPower k).obj E) 1 :=
  (grassmannianOpenCover E k).glueMorphismsOfLocallyDirected
    (fun U ↦ pluckerChartHom E k U ≫ grassmannianι ((exteriorPower k).obj E) 1 U)
    (fun h ↦ grassmannianChartMap_pluckerChartHom_grassmannianι E k (leOfHom h))

/-- Over an affine open `U`, the relative Plücker morphism is the Plücker morphism of the module
of sections `Γ(E, U)`, through the identification of `⋀ᵏ Γ(E, U)` with `Γ(⋀ᵏ E, U)`. -/
@[reassoc]
theorem grassmannianι_grassmannianPlucker (U : X.affineOpens) :
    grassmannianι E k U ≫ grassmannianPlucker E k =
      pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
        (schemeIsoOfLinearEquiv 1 (E.exteriorPowerSectionsEquiv U.property k)).hom ≫
          grassmannianι ((exteriorPower k).obj E) 1 U :=
  ((grassmannianOpenCover E k).map_glueMorphismsOfLocallyDirected _
    (fun h ↦ grassmannianChartMap_pluckerChartHom_grassmannianι E k (leOfHom h)) U).trans
    (Category.assoc _ _ _)

/-- The relative Plücker morphism lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianPlucker_toBase :
    grassmannianPlucker E k ≫ grassmannianToBase ((exteriorPower k).obj E) 1 =
      grassmannianToBase E k :=
  grassmannian_hom_ext fun U ↦ by
    rw [grassmannianι_grassmannianPlucker_assoc, grassmannianι_toBase, grassmannianι_toBase,
      schemeIsoOfLinearEquiv_hom_toSpec_assoc, pluckerHom_toSpec_assoc]

/-- The part of `G(k, E)` over the part of `G(1, ⋀ᵏ E)` over an affine open `U` of `X` is
`G(k, Γ(E, U))`, mapping by the Plücker morphism of `Γ(E, U)`. -/
theorem isPullback_grassmannianPlucker (U : X.affineOpens) :
    IsPullback (pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
        (schemeIsoOfLinearEquiv 1 (E.exteriorPowerSectionsEquiv U.property k)).hom)
      (grassmannianι E k U) (grassmannianι ((exteriorPower k).obj E) 1 U)
      (grassmannianPlucker E k) := by
  have H := isPullback_grassmannianι E k U
  rw [← pluckerHom_toSpec_assoc, ← schemeIsoOfLinearEquiv_hom_toSpec_assoc
    (E.exteriorPowerSectionsEquiv U.property k), ← Category.assoc,
    ← grassmannianPlucker_toBase E k] at H
  exact IsPullback.of_right H
    ((Category.assoc _ _ _).trans (grassmannianι_grassmannianPlucker E k U).symm)
    (isPullback_grassmannianι ((exteriorPower k).obj E) 1 U)

/-- **The relative Plücker morphism is a closed immersion**, for every quasi-coherent `E` on every
scheme `X`. -/
instance isClosedImmersion_grassmannianPlucker : IsClosedImmersion (grassmannianPlucker E k) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _
    (iSup_opensRange_grassmannianι_eq_top ((exteriorPower k).obj E) 1) fun U ↦ ?_
  have h := (isPullback_grassmannianPlucker E k U).flip
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictOpensRange _ _)).mpr ?_
  rw [← h.isoPullback_inv_snd]
  infer_instance

end AlgebraicGeometry.Scheme.Modules

/-! ### Base change -/

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- **The relative Plücker morphism commutes with base change.** For `f : Y ⟶ X`, the comparisons
`G(k, f^* E) ⟶ G(k, E)` and `G(1, f^* ⋀ᵏ E) ⟶ G(1, ⋀ᵏ E)` intertwine the Plücker morphisms of
`f^* E` and `E`, through the isomorphism `f^* ⋀ᵏ E ≅ ⋀ᵏ f^* E`. -/
@[reassoc]
theorem pullbackGrassmannianHom_grassmannianPlucker :
    f.pullbackGrassmannianHom E k ≫ grassmannianPlucker E k =
      grassmannianPlucker ((Modules.pullback f).obj E) k ≫
        (E.pullbackExteriorPowerIso f k).hom.grassmannianComap 1 ≫
          f.pullbackGrassmannianHom ((Modules.exteriorPower k).obj E) 1 := by
  refine f.grassmannian_hom_ext_of_affinePairs fun V U h ↦ ?_
  let c := E.pullbackExteriorPowerIso f k
  let cV := sectionsLinearEquiv c V.val
  let eV := ((Modules.pullback f).obj E).exteriorPowerSectionsEquiv V.property k
  have hc : c.hom.appₗ V.val ∘ₗ (eV.trans cV.symm).toLinearMap = eV.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, Modules.Hom.appₗ_apply, ← sectionsLinearEquiv_apply]
    exact cV.apply_symm_apply (eV x)
  rw [f.grassmannianι_pullbackGrassmannianHom_assoc E k h, grassmannianι_grassmannianPlucker,
    grassmannianι_grassmannianPlucker_assoc, Modules.Hom.grassmannianι_grassmannianComap_assoc,
    f.grassmannianι_pullbackGrassmannianHom _ 1 h,
    schemeIsoOfLinearEquiv_hom_comp_grassmannianComap_assoc _ _ _ _ hc]
  let _ := (f.appLE U.val V.val h).hom.toAlgebra
  let _ := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  let _ := Module.compHom Γ((Modules.pullback f).obj ((Modules.exteriorPower k).obj E), V.val)
    (f.appLE U.val V.val h).hom
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val)
    Γ((Modules.pullback f).obj ((Modules.exteriorPower k).obj E), V.val)
  refine IsBaseChange.grassmannianSchemeHom_comp_pluckerHom_assoc _ _ _ _ (fun m ↦ ?_) _
  refine cV.injective ?_
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, sectionsLinearEquiv_apply,
    LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom]
  refine (congrArg (fun x ↦ c.hom.app V.val (f.pullbackSectionsLE _ U.val V.val h x))
    (exteriorPowerSectionsEquiv_apply E U.property k _)).trans ?_
  refine Eq.trans ?_ (exteriorPowerSectionsEquiv_apply _ V.property k _).symm
  rw [pullbackExteriorPowerIso_hom]
  exact pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk E f U.val V.val h m

/-- The relative Plücker morphism of `f^* E` is the base change of that of `E`. -/
theorem isPullback_grassmannianPlucker_pullbackGrassmannianHom :
    IsPullback (f.pullbackGrassmannianHom E k)
      (grassmannianPlucker ((Modules.pullback f).obj E) k ≫
        (E.pullbackExteriorPowerIso f k).hom.grassmannianComap 1)
      (grassmannianPlucker E k)
      (f.pullbackGrassmannianHom ((Modules.exteriorPower k).obj E) 1) := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := grassmannianToBase _ 1) ?_
    ((f.pullbackGrassmannianHom_grassmannianPlucker E k).trans (Category.assoc _ _ _).symm)
    (f.isPullback_pullbackGrassmannianHom ((Modules.exteriorPower k).obj E) 1).flip
  rw [Category.assoc, Modules.Hom.grassmannianComap_toBase, grassmannianPlucker_toBase,
    grassmannianPlucker_toBase]
  exact (f.isPullback_pullbackGrassmannianHom E k).flip

end AlgebraicGeometry.Scheme.Hom

/-! ### The Plücker morphism on quotients -/

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {E : X.Modules} {k : ℕ} {Q : FiniteLocallyFreeSheaf X}
  (p : E ⟶ Q.obj)

variable [E.IsQuasicoherent] [Epi p]

/-- Over an affine open, the point of `G(1, ⋀ᵏ E)` defined by `⋀ᵏ p` is the Plücker point of the
point of `G(k, E)` defined by `p`. -/
theorem grassmannianQuotientPoint_exteriorPowerFiniteLocallyFree (hk : ∀ x, Q.rank x = k)
    (U : X.affineOpens) :
    (p.exteriorPowerFiniteLocallyFree k).grassmannianQuotientPoint
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) U =
      (E.exteriorPowerSectionsEquiv U.property k).grassmannianCongr
        (plucker (p.grassmannianQuotientPoint hk U)) := by
  ext : 1
  rw [toSubmodule_grassmannianQuotientPoint, ker_appₗ_exteriorPowerFiniteLocallyFree,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_plucker_of_ker_eq _ (p.appₗ U)
      (p.appₗ_surjective_of_epi_of_isAffineOpen U U.property)
      (toSubmodule_grassmannianQuotientPoint _ _ _).symm]

variable (hk : ∀ x, Q.rank x = k)

/-- **The Plücker morphism on sections of the Grassmannian.** The Plücker morphism sends the
section of `G(k, E)` defined by a quotient `p : E ⟶ Q` of rank `k` to the section of `G(1, ⋀ᵏ E)`
defined by the quotient `⋀ᵏ p : ⋀ᵏ E ⟶ ⋀ᵏ Q` of rank one. -/
@[reassoc (attr := simp)]
theorem grassmannianSection_grassmannianPlucker :
    p.grassmannianSection hk ≫ grassmannianPlucker E k =
      (p.exteriorPowerFiniteLocallyFree k).grassmannianSection
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) := by
  refine Scheme.hom_ext_of_fromSpec fun U ↦ ?_
  rw [fromSpec_grassmannianSection_assoc, fromSpec_grassmannianSection,
    grassmannianι_grassmannianPlucker, toSchemeHom_comp_pluckerHom_assoc,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom_assoc]
  rw [grassmannianQuotientPoint_exteriorPowerFiniteLocallyFree, pluckerBaseChange_baseChange,
    grassmannianCongr_baseChange]

section Classifying

variable {T : Scheme.{u}} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)

/-- **The Plücker morphism on the functor of points.** Let `g : T ⟶ X` and let `q : g^* E ⟶ Q` be a
quotient of rank `k`. The Plücker morphism sends the point of `G(k, E)` classifying `q` to the point
of `G(1, ⋀ᵏ E)` classifying the rank-one quotient `g^* ⋀ᵏ E ≅ ⋀ᵏ g^* E ⟶ ⋀ᵏ Q`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifyingHom_grassmannianPlucker :
    q.grassmannianClassifyingHom hk ≫ grassmannianPlucker E k =
      ((E.pullbackExteriorPowerIso g k).hom ≫
        q.exteriorPowerFiniteLocallyFree k).grassmannianClassifyingHom
          (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) := by
  rw [grassmannianClassifyingHom_def, grassmannianClassifyingHom_def, Category.assoc,
    g.pullbackGrassmannianHom_grassmannianPlucker,
    grassmannianSection_grassmannianPlucker_assoc, grassmannianSection_comp_assoc]

end Classifying

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {k : ℕ}
  (g : T ⟶ X) (f : T ⟶ grassmannian E k) (hf : f ≫ grassmannianToBase E k = g)

/-- Composing a Grassmannian point with the Plücker morphism classifies the determinant
of its quotient. -/
theorem comp_grassmannianPlucker_eq_grassmannianClassifyingHom :
    f ≫ grassmannianPlucker E k =
      ((E.pullbackExteriorPowerIso g k).hom ≫
        (g.grassmannianClassifiedQuotientπ f hf).exteriorPowerFiniteLocallyFree
          k).grassmannianClassifyingHom
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
          (g.rank_grassmannianClassifiedQuotient f hf)) := by
  rw [← Modules.Hom.grassmannianClassifyingHom_grassmannianPlucker _
      (g.rank_grassmannianClassifiedQuotient f hf),
    Modules.Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]

/-- The line classified by the Plücker image of a point is the top exterior power of the
quotient classified by that point. -/
def grassmannianClassifiedQuotientPluckerIso :
    (g.grassmannianClassifiedQuotient (f ≫ grassmannianPlucker E k)
      (by rw [Category.assoc, grassmannianPlucker_toBase, hf])).obj ≅
      ((FiniteLocallyFreeSheaf.exteriorPower T k).obj
        (g.grassmannianClassifiedQuotient f hf)).obj :=
  Modules.Hom.grassmannianClassifiedQuotientIsoOfEq _ _ _ _
    (g.comp_grassmannianPlucker_eq_grassmannianClassifyingHom f hf)

/-- The Plücker comparison identifies the projection onto the classified line with the
top exterior power of the original projection, via the pullback comparison. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPluckerIso_hom :
    g.grassmannianClassifiedQuotientπ (f ≫ grassmannianPlucker E k)
        (by rw [Category.assoc, grassmannianPlucker_toBase, hf]) ≫
      (g.grassmannianClassifiedQuotientPluckerIso f hf).hom =
      (E.pullbackExteriorPowerIso g k).hom ≫
        (g.grassmannianClassifiedQuotientπ f hf).exteriorPowerFiniteLocallyFree k :=
  Modules.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom _ _ _ _
    (g.comp_grassmannianPlucker_eq_grassmannianClassifyingHom f hf)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- **The Plücker morphism classifies the determinant of the universal quotient.** For the
structure morphism `π : G(k, E) ⟶ X` and the universal quotient `π^* E ⟶ Q`, the Plücker morphism
`G(k, E) ⟶ G(1, ⋀ᵏ E)` is the morphism classifying `π^* ⋀ᵏ E ≅ ⋀ᵏ π^* E ⟶ ⋀ᵏ Q`. -/
theorem grassmannianPlucker_eq_grassmannianClassifyingHom :
    grassmannianPlucker E k =
      ((E.pullbackExteriorPowerIso (grassmannianToBase E k) k).hom ≫
        (grassmannianUniversalQuotientπ E k).exteriorPowerFiniteLocallyFree
          k).grassmannianClassifyingHom
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
          (rank_grassmannianUniversalQuotient E k)) := by
  simpa only [Category.id_comp] using
    (grassmannianToBase E k).comp_grassmannianPlucker_eq_grassmannianClassifyingHom
      (𝟙 _) (Category.id_comp _)

/-- **The Plücker morphism in degree one** is the isomorphism `G(1, E) ⟶ G(1, ⋀¹ E)` induced by
`⋀¹ E ≅ E`. -/
theorem grassmannianPlucker_one :
    grassmannianPlucker E 1 = E.exteriorPowerOneIso.hom.grassmannianComap 1 := by
  let e := eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1
    (grassmannianUniversalQuotient E 1)) ≪≫
      (grassmannianUniversalQuotient E 1).obj.exteriorPowerOneIso
  have he : ((E.pullbackExteriorPowerIso (grassmannianToBase E 1) 1).hom ≫
      (grassmannianUniversalQuotientπ E 1).exteriorPowerFiniteLocallyFree 1) ≫ e.hom =
      (pullback (grassmannianToBase E 1)).map E.exteriorPowerOneIso.hom ≫
        grassmannianUniversalQuotientπ E 1 := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (Hom.exteriorPowerFiniteLocallyFree_one_comp_exteriorPowerOneIso_hom _)).trans ?_)
    exact pullbackExteriorPowerIso_hom_comp_exteriorPowerOneIso_hom_assoc _ E _
  have h := Hom.grassmannianClassifyingHom_grassmannianComap E.exteriorPowerOneIso.hom
    (grassmannianUniversalQuotientπ E 1) (rank_grassmannianUniversalQuotient E 1)
  rw [grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.id_comp] at h
  rw [grassmannianPlucker_eq_grassmannianClassifyingHom, h]
  simp only [← he, Hom.grassmannianClassifyingHom_def]
  exact congrArg (· ≫ _) (Hom.grassmannianSection_comp_iso _ _ e _).symm

end AlgebraicGeometry.Scheme.Modules
