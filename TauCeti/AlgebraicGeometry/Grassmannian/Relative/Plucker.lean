/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Plucker
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Plucker.BaseChange

/-!
# The relative Plücker morphism

Let `E` be a quasi-coherent module on a scheme `X` and `k` a natural number. This file constructs
the Plücker morphism `G(k, E) ⟶ G(1, ⋀ᵏ E)` over `X` between relative Grassmannians
(`AlgebraicGeometry.Scheme.Modules.grassmannianPlucker`). On points it sends a rank-`k` quotient
`E ⟶ Q` to the rank-one quotient `⋀ᵏ E ⟶ ⋀ᵏ Q`. We prove that it is a closed immersion and that it
commutes with arbitrary base change `Y ⟶ X`. No finiteness of `E` and no hypothesis on `X` is used.

Over an affine open `U` of `X` the part of `G(k, E)` over `U` is the Grassmannian of the module
`Γ(E, U)`, and `⋀ᵏ Γ(E, U) ≅ Γ(⋀ᵏ E, U)`
(`AlgebraicGeometry.Scheme.Modules.exteriorPowerFunctorSectionsEquiv`), so the Plücker morphism of
`Γ(E, U)` (`Module.Grassmannian.pluckerHom`) defines the morphism over `U`. These morphisms are
compatible with restriction because the Plücker morphism of a module commutes with base change of
modules (`IsBaseChange.grassmannianSchemeHom_comp_pluckerHom`).

The target `G(1, ⋀ᵏ E)` parametrizes rank-one quotients of `⋀ᵏ E`, as the projective bundle of
`⋀ᵏ E` does; this file does not compare the two.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianPlucker E k`: the relative Plücker morphism.
* `AlgebraicGeometry.Scheme.Modules.Hom.exteriorPowerFiniteLocallyFree`: the exterior power
  `⋀ᵏ E ⟶ ⋀ᵏ Q` of a morphism to a finite locally free sheaf.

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
    grassmannianChart E k U ⟶ grassmannianChart ((exteriorPowerFunctor k).obj E) 1 U :=
  pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
    (schemeIsoOfLinearEquiv 1 (E.exteriorPowerFunctorSectionsEquiv k U.property)).hom

/-- The Plücker morphisms over the affine opens are compatible with restriction. -/
private theorem grassmannianChartMap_pluckerChartHom {U V : X.affineOpens} (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ pluckerChartHom E k U =
      pluckerChartHom E k V ≫ grassmannianChartMap ((exteriorPowerFunctor k).obj E) 1 h := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  let _ := restrictionModule ((exteriorPowerFunctor k).obj E) h
  have _ := isScalarTower_restriction E h
  have _ := isScalarTower_restriction ((exteriorPowerFunctor k).obj E) h
  rw [grassmannianChartMap_eq, grassmannianChartMap_eq, pluckerChartHom, pluckerChartHom,
    Category.assoc]
  refine IsBaseChange.grassmannianSchemeHom_comp_pluckerHom _ _ _ _ fun m ↦ ?_
  refine (sectionsRestrictionLinearMap_apply _ _ _ _).trans
    ((E.map_exteriorPowerFunctorSectionsEquiv_ιMulti k U.property V.property h m).trans ?_)
  refine congrArg _ (congrArg _ (funext fun i ↦ ?_))
  exact (sectionsRestrictionLinearMap_apply _ _ _ _).symm

private theorem grassmannianChartMap_pluckerChartHom_grassmannianι {U V : X.affineOpens}
    (h : V.val ≤ U.val) :
    grassmannianChartMap E k h ≫ pluckerChartHom E k U ≫
        grassmannianι ((exteriorPowerFunctor k).obj E) 1 U =
      pluckerChartHom E k V ≫ grassmannianι ((exteriorPowerFunctor k).obj E) 1 V := by
  rw [← Category.assoc, grassmannianChartMap_pluckerChartHom, Category.assoc,
    grassmannianChartMap_grassmannianι]

/-- **The relative Plücker morphism** `G(k, E) ⟶ G(1, ⋀ᵏ E)` of a quasi-coherent module `E` on a
scheme `X`. Over each affine open `U` of `X` it is the Plücker morphism of the `Γ(X, U)`-module
`Γ(E, U)` (`AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianPlucker`). It sends a
quotient `E ⟶ Q` of rank `k` to its top exterior power `⋀ᵏ E ⟶ ⋀ᵏ Q`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianClassifyingHom_grassmannianPlucker`). -/
def grassmannianPlucker : grassmannian E k ⟶ grassmannian ((exteriorPowerFunctor k).obj E) 1 :=
  (grassmannianOpenCover E k).glueMorphismsOfLocallyDirected
    (fun U ↦ pluckerChartHom E k U ≫ grassmannianι ((exteriorPowerFunctor k).obj E) 1 U)
    (fun h ↦ grassmannianChartMap_pluckerChartHom_grassmannianι E k (leOfHom h))

/-- Over an affine open `U`, the relative Plücker morphism is the Plücker morphism of the module
of sections `Γ(E, U)`, through the identification of `⋀ᵏ Γ(E, U)` with `Γ(⋀ᵏ E, U)`. -/
@[reassoc]
theorem grassmannianι_grassmannianPlucker (U : X.affineOpens) :
    grassmannianι E k U ≫ grassmannianPlucker E k =
      pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
        (schemeIsoOfLinearEquiv 1 (E.exteriorPowerFunctorSectionsEquiv k U.property)).hom ≫
          grassmannianι ((exteriorPowerFunctor k).obj E) 1 U :=
  ((grassmannianOpenCover E k).map_glueMorphismsOfLocallyDirected _
    (fun h ↦ grassmannianChartMap_pluckerChartHom_grassmannianι E k (leOfHom h)) U).trans
    (Category.assoc _ _ _)

/-- The relative Plücker morphism lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianPlucker_toBase :
    grassmannianPlucker E k ≫ grassmannianToBase ((exteriorPowerFunctor k).obj E) 1 =
      grassmannianToBase E k :=
  grassmannian_hom_ext fun U ↦ by
    rw [grassmannianι_grassmannianPlucker_assoc, grassmannianι_toBase, grassmannianι_toBase,
      schemeIsoOfLinearEquiv_hom_toSpec_assoc, pluckerHom_toSpec_assoc]

/-- The part of `G(k, E)` over the part of `G(1, ⋀ᵏ E)` over an affine open `U` of `X` is
`G(k, Γ(E, U))`, mapping by the Plücker morphism of `Γ(E, U)`. -/
theorem isPullback_grassmannianPlucker (U : X.affineOpens) :
    IsPullback (pluckerHom Γ(X, U.val) Γ(E, U.val) k ≫
        (schemeIsoOfLinearEquiv 1 (E.exteriorPowerFunctorSectionsEquiv k U.property)).hom)
      (grassmannianι E k U) (grassmannianι ((exteriorPowerFunctor k).obj E) 1 U)
      (grassmannianPlucker E k) := by
  have H := isPullback_grassmannianι E k U
  rw [← pluckerHom_toSpec_assoc, ← schemeIsoOfLinearEquiv_hom_toSpec_assoc
    (E.exteriorPowerFunctorSectionsEquiv k U.property), ← Category.assoc,
    ← grassmannianPlucker_toBase E k] at H
  exact IsPullback.of_right H
    ((Category.assoc _ _ _).trans (grassmannianι_grassmannianPlucker E k U).symm)
    (isPullback_grassmannianι ((exteriorPowerFunctor k).obj E) 1 U)

/-- **The relative Plücker morphism is a closed immersion**, for every quasi-coherent `E` on every
scheme `X`. -/
instance isClosedImmersion_grassmannianPlucker : IsClosedImmersion (grassmannianPlucker E k) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _
    (iSup_opensRange_grassmannianι_eq_top ((exteriorPowerFunctor k).obj E) 1) fun U ↦ ?_
  have h := (isPullback_grassmannianPlucker E k U).flip
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictOpensRange _ _)).mpr ?_
  rw [← h.isoPullback_inv_snd]
  infer_instance

end AlgebraicGeometry.Scheme.Modules

/-! ### Base change -/

namespace Module.Grassmannian

/-- For a surjection `f : L → M'` and compatible linear equivalences `e : M ≃ M'` and
`e' : M ≃ L`, the isomorphism of Grassmannians induced by `e` followed by inverse image along `f`
is the isomorphism induced by `e'`. -/
private theorem schemeIsoOfLinearEquiv_hom_comp_grassmannianComap {R : Type u} [CommRing R]
    {M M' L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup L] [Module R L] {d : ℕ} (e : M ≃ₗ[R] M') (e' : M ≃ₗ[R] L) (f : L →ₗ[R] M')
    (hf : Function.Surjective f) (h : f ∘ₗ e'.toLinearMap = e.toLinearMap) :
    (schemeIsoOfLinearEquiv d e).hom ≫ f.grassmannianComap hf d =
      (schemeIsoOfLinearEquiv d e').hom := by
  refine scheme_hom_ext fun A _ _ N ↦ ?_
  rw [toSchemeHom_comp_schemeIsoOfLinearEquiv_hom_assoc, toSchemeHom_comp_grassmannianComap,
    toSchemeHom_comp_schemeIsoOfLinearEquiv_hom]
  refine congrArg toSchemeHom ?_
  ext x
  obtain ⟨x, rfl⟩ := (e'.baseChange R A M L).surjective x
  have hx : f.baseChange A (e'.baseChange R A M L x) = e.baseChange R A M M' x := by
    have := congrArg (LinearMap.baseChange A) h
    rw [LinearMap.baseChange_comp] at this
    exact LinearMap.congr_fun this x
  rw [toSubmodule_comap, Submodule.mem_comap, hx, LinearEquiv.toSubmodule_grassmannianCongr_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.mem_map_equiv,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- Extending scalars from `R` to `R` is transport along `M ≃ R ⊗[R] M`. -/
private theorem baseChange_self_eq_grassmannianCongr {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] {d : ℕ} (N : G(d, M; R)) :
    N.baseChange R = (TensorProduct.lid R M).symm.grassmannianCongr N := by
  rw [← LinearEquiv.grassmannianCongr_symm, Equiv.eq_symm_apply, grassmannianCongr_lid_baseChange]

/-- Extending scalars from `R` to `R` commutes with the Plücker point followed by transport along a
linear equivalence `⋀ᵏ M ≃ L`. -/
private theorem grassmannianCongr_pluckerBaseChange_baseChange_self {R : Type u} [CommRing R]
    {M L : Type u} [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] {d : ℕ}
    (e : ⋀[R]^d M ≃ₗ[R] L) (N : G(d, M; R)) :
    (e.baseChange R R _ _).grassmannianCongr (pluckerBaseChange (N.baseChange R)) =
      (e.grassmannianCongr (plucker N)).baseChange R := by
  have he : (((TensorProduct.lid R M).symm.exteriorPower d).trans
      (exteriorPower.baseChangeEquiv R M R d).symm).trans (e.baseChange R R _ _) =
        e.trans (TensorProduct.lid R L).symm := by
    refine LinearEquiv.toLinearMap_injective
      (exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_))
    have h := exteriorPower.baseChangeEquiv_symm_ιMulti_tmul (R := R) (S := R)
      (fun _ : Fin d ↦ (1 : R)) m
    simp only [Finset.prod_const_one] at h
    simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.exteriorPower_apply_ιMulti, Function.comp_def,
      TensorProduct.lid_symm_apply]
    rw [h, LinearEquiv.baseChange_tmul]
  rw [baseChange_self_eq_grassmannianCongr, baseChange_self_eq_grassmannianCongr,
    pluckerBaseChange_eq_grassmannianCongr, plucker_grassmannianCongr]
  simpa only [LinearEquiv.grassmannianCongr_trans, Equiv.trans_apply] using
    congrArg (fun φ ↦ φ.grassmannianCongr (plucker N)) he

end Module.Grassmannian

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
        (E.pullbackExteriorPowerIso k f).hom.grassmannianComap 1 ≫
          f.pullbackGrassmannianHom ((exteriorPowerFunctor k).obj E) 1 := by
  refine f.grassmannian_hom_ext_of_affinePairs fun V U h ↦ ?_
  let c := E.pullbackExteriorPowerIso k f
  let cV : Γ((Modules.pullback f).obj ((exteriorPowerFunctor k).obj E), V.val) ≃ₗ[Γ(Y, V.val)]
      Γ((exteriorPowerFunctor k).obj ((Modules.pullback f).obj E), V.val) :=
    LinearEquiv.ofBijective (c.hom.appₗ V.val) <| Function.bijective_iff_has_inverse.2
      ⟨c.inv.app V.val, fun s ↦ (congrArg _ (Modules.Hom.appₗ_apply _ _ _)).trans
        (c.modules_hom_inv_id_app_apply _ s), fun s ↦ (Modules.Hom.appₗ_apply _ _ _).trans
        (c.modules_inv_hom_id_app_apply _ s)⟩
  let eV := ((Modules.pullback f).obj E).exteriorPowerFunctorSectionsEquiv k V.property
  have hc : c.hom.appₗ V.val ∘ₗ (eV.trans cV.symm).toLinearMap = eV.toLinearMap :=
    LinearMap.ext fun x ↦ cV.apply_symm_apply (eV x)
  rw [f.grassmannianι_pullbackGrassmannianHom_assoc E k h, grassmannianι_grassmannianPlucker,
    grassmannianι_grassmannianPlucker_assoc, Modules.Hom.grassmannianι_grassmannianComap_assoc,
    f.grassmannianι_pullbackGrassmannianHom _ 1 h,
    ← Category.assoc (schemeIsoOfLinearEquiv 1 _).hom,
    schemeIsoOfLinearEquiv_hom_comp_grassmannianComap _ _ _ _ hc]
  let _ := (f.appLE U.val V.val h).hom.toAlgebra
  let _ := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  let _ := Module.compHom Γ((Modules.pullback f).obj ((exteriorPowerFunctor k).obj E), V.val)
    (f.appLE U.val V.val h).hom
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  have _ := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val)
    Γ((Modules.pullback f).obj ((exteriorPowerFunctor k).obj E), V.val)
  refine IsBaseChange.grassmannianSchemeHom_comp_pluckerHom_assoc _ _ _ _ (fun m ↦ ?_) _
  refine cV.injective ((Modules.Hom.appₗ_apply _ _ _).trans
    (Eq.trans ?_ (cV.apply_symm_apply _).symm))
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom]
  exact E.pullbackExteriorPowerIso_hom_app_pullbackSectionsLE k f U.property V.property h m

/-- The relative Plücker morphism of `f^* E` is the base change of that of `E`. -/
theorem isPullback_grassmannianPlucker_pullbackGrassmannianHom :
    IsPullback (f.pullbackGrassmannianHom E k)
      (grassmannianPlucker ((Modules.pullback f).obj E) k ≫
        (E.pullbackExteriorPowerIso k f).hom.grassmannianComap 1)
      (grassmannianPlucker E k)
      (f.pullbackGrassmannianHom ((exteriorPowerFunctor k).obj E) 1) := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := grassmannianToBase _ 1) ?_
    ((f.pullbackGrassmannianHom_grassmannianPlucker E k).trans (Category.assoc _ _ _).symm)
    (f.isPullback_pullbackGrassmannianHom ((exteriorPowerFunctor k).obj E) 1).flip
  rw [Category.assoc, Modules.Hom.grassmannianComap_toBase, grassmannianPlucker_toBase,
    grassmannianPlucker_toBase]
  exact (f.isPullback_pullbackGrassmannianHom E k).flip

end AlgebraicGeometry.Scheme.Hom

/-! ### The Plücker morphism on quotients -/

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {E : X.Modules} {k : ℕ} {Q : FiniteLocallyFreeSheaf X}
  (p : E ⟶ Q.obj)

variable (k Q) in
/-- The `k`-th exterior power of the module underlying a finite locally free sheaf `Q` is the module
underlying the `k`-th exterior power of `Q`. -/
def exteriorPowerFunctorObjIso :
    (exteriorPowerFunctor k).obj Q.obj ≅ ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).obj :=
  eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj k Q).symm

variable (k) in
/-- The exterior power `⋀ᵏ E ⟶ ⋀ᵏ Q` of a morphism `E ⟶ Q` to a finite locally free sheaf, with
target the `k`-th exterior power of `Q` as a finite locally free sheaf. -/
def exteriorPowerFiniteLocallyFree :
    (exteriorPowerFunctor k).obj E ⟶ ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).obj :=
  (exteriorPowerFunctor k).map p ≫ (exteriorPowerFunctorObjIso k Q).hom

theorem exteriorPowerFiniteLocallyFree_eq :
    p.exteriorPowerFiniteLocallyFree k =
      (exteriorPowerFunctor k).map p ≫ (exteriorPowerFunctorObjIso k Q).hom :=
  (rfl)

/-- The top exterior power of a finite locally free sheaf of constant rank `k` has rank one. -/
theorem _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
    (hk : ∀ x, Q.rank x = k) (x : X) :
    ((FiniteLocallyFreeSheaf.exteriorPower X k).obj Q).rank x = 1 := by
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply, hk, Nat.choose_self]

variable [E.IsQuasicoherent]

instance epi_exteriorPowerFiniteLocallyFree [Epi p] : Epi (p.exteriorPowerFiniteLocallyFree k) := by
  rw [exteriorPowerFiniteLocallyFree_eq]
  infer_instance

/-- Over an affine open `U`, the kernel of `⋀ᵏ p` is the kernel of the exterior power of `p` on
sections. -/
theorem ker_appₗ_exteriorPowerFiniteLocallyFree (U : X.affineOpens) :
    LinearMap.ker ((p.exteriorPowerFiniteLocallyFree k).appₗ U.val) =
      (LinearMap.ker (exteriorPower.map k (p.appₗ U.val))).map
        (E.exteriorPowerFunctorSectionsEquiv k U.property).toLinearMap := by
  have h := E.appₗ_exteriorPowerFunctor_map_comp k U.property p
  have hι : Function.Injective ((exteriorPowerFunctorObjIso k Q).hom.appₗ U.val) :=
    Function.LeftInverse.injective (g := (exteriorPowerFunctorObjIso k Q).inv.app U.val) fun s ↦
      (congrArg _ (Hom.appₗ_apply _ _ _)).trans (Iso.modules_hom_inv_id_app_apply _ _ s)
  ext x
  obtain ⟨y, rfl⟩ := (E.exteriorPowerFunctorSectionsEquiv k U.property).surjective x
  have hy := LinearMap.congr_fun h y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hy
  rw [exteriorPowerFiniteLocallyFree_eq, Hom.appₗ_comp, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.comp_apply,
    map_eq_zero_iff _ hι, hy, LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]

variable [Epi p]

/-- Over an affine open, the point of `G(1, ⋀ᵏ E)` defined by `⋀ᵏ p` is the Plücker point of the
point of `G(k, E)` defined by `p`. -/
theorem grassmannianQuotientPoint_exteriorPowerFiniteLocallyFree (hk : ∀ x, Q.rank x = k)
    (U : X.affineOpens) :
    (p.exteriorPowerFiniteLocallyFree k).grassmannianQuotientPoint
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) U =
      (E.exteriorPowerFunctorSectionsEquiv k U.property).grassmannianCongr
        (plucker (p.grassmannianQuotientPoint hk U)) := by
  have hQ := (Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1 Q.property U U.property
  have := hQ.1
  have := hQ.2
  have hN : p.grassmannianQuotientPoint hk U =
      ofSurjective (p.appₗ U) (p.appₗ_surjective_of_epi_of_isAffineOpen U U.property)
        (fun q ↦ (Q.rankAtStalk_sections U.property q).trans (hk _)) := by
    ext : 1
    rw [toSubmodule_grassmannianQuotientPoint, toSubmodule_ofSurjective]
  ext : 1
  rw [toSubmodule_grassmannianQuotientPoint, ker_appₗ_exteriorPowerFiniteLocallyFree,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, hN, toSubmodule_plucker_ofSurjective]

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
  rw [grassmannianQuotientPoint_exteriorPowerFiniteLocallyFree,
    grassmannianCongr_pluckerBaseChange_baseChange_self]

section Classifying

variable {T : Scheme.{u}} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = k)

/-- **The Plücker morphism on the functor of points.** Let `g : T ⟶ X` and let `q : g^* E ⟶ Q` be a
quotient of rank `k`. The Plücker morphism sends the point of `G(k, E)` classifying `q` to the point
of `G(1, ⋀ᵏ E)` classifying the rank-one quotient `g^* ⋀ᵏ E ≅ ⋀ᵏ g^* E ⟶ ⋀ᵏ Q`. -/
@[reassoc (attr := simp)]
theorem grassmannianClassifyingHom_grassmannianPlucker :
    q.grassmannianClassifyingHom hk ≫ grassmannianPlucker E k =
      ((E.pullbackExteriorPowerIso k g).hom ≫
        q.exteriorPowerFiniteLocallyFree k).grassmannianClassifyingHom
          (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one hk) := by
  have h {F : X.Modules} [F.IsQuasicoherent] {d : ℕ} {P : FiniteLocallyFreeSheaf T}
      (r : (pullback g).obj F ⟶ P.obj) [Epi r] (hr : ∀ x, P.rank x = d) :
      r.grassmannianClassifyingHom hr =
        r.grassmannianSection hr ≫ g.pullbackGrassmannianHom F d := by
    rw [← grassmannianPullbackSection_grassmannianClassifyingHom,
      Scheme.Hom.grassmannianPullbackSection_pullbackGrassmannianHom]
  rw [h, h, Category.assoc, g.pullbackGrassmannianHom_grassmannianPlucker,
    grassmannianSection_grassmannianPlucker_assoc, grassmannianSection_comp_assoc]

end Classifying

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- **The Plücker morphism classifies the determinant of the universal quotient.** For the
structure morphism `π : G(k, E) ⟶ X` and the universal quotient `π^* E ⟶ Q`, the Plücker morphism
`G(k, E) ⟶ G(1, ⋀ᵏ E)` is the morphism classifying `π^* ⋀ᵏ E ≅ ⋀ᵏ π^* E ⟶ ⋀ᵏ Q`. -/
theorem grassmannianPlucker_eq_grassmannianClassifyingHom :
    grassmannianPlucker E k =
      ((E.pullbackExteriorPowerIso k (grassmannianToBase E k)).hom ≫
        (grassmannianUniversalQuotientπ E k).exteriorPowerFiniteLocallyFree
          k).grassmannianClassifyingHom
        (FiniteLocallyFreeSheaf.rank_exteriorPower_eq_one
          (rank_grassmannianUniversalQuotient E k)) := by
  rw [← Hom.grassmannianClassifyingHom_grassmannianPlucker _
      (rank_grassmannianUniversalQuotient E k),
    grassmannianClassifyingHom_grassmannianUniversalQuotientπ, Category.id_comp]

end AlgebraicGeometry.Scheme.Modules
