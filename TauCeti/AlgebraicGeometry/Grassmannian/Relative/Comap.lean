/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Comap
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Relative Grassmannians along a surjection

Let `p : E' ⟶ E` be an epimorphism of quasi-coherent `𝒪_X`-modules on a scheme `X` and `k` a
natural number. This file constructs the morphism of relative Grassmannians
`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap p k : G(k, E) ⟶ G(k, E')` over `X` and
proves that it is a closed immersion. On points it composes a rank-`k` quotient of `E` with `p`,
that is, it takes inverse images of kernels along `p`.

Over an affine open `U` of `X`, the map on sections `Γ(E', U) → Γ(E, U)` is surjective
(`AlgebraicGeometry.Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen`), so it induces the
closed immersion `LinearMap.grassmannianComap : G(k, Γ(E, U)) ⟶ G(k, Γ(E', U))` of Grassmannian
schemes, whose image is the closed locus of quotients killing the kernel. For affine opens
`V ≤ U` the restriction maps exhibit the sections over `V` as base changes of the sections over
`U`, and the inverse image of kernels commutes with this base change, so these closed immersions
are compatible with the comparison morphisms `grassmannianChartMap` and glue to a morphism out of
the colimit `G(k, E)` (`AlgebraicGeometry.Scheme.Modules.isColimitGrassmannianCocone`). Its part
over each affine open `U` is the affine closed immersion
(`AlgebraicGeometry.Scheme.Modules.Hom.isPullback_grassmannianComap`), and being a closed
immersion is local on the target, so the glued morphism is a closed immersion.

No finiteness of `E` or `E'` and no Noetherian hypothesis on `X` is used: the closed subscheme is
cut out, chart by chart, by the rank-zero minors of the map from the kernel to the universal
quotient.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap p k`: the morphism
  `G(k, E) ⟶ G(k, E')` induced by an epimorphism `p : E' ⟶ E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianι_grassmannianComap`: over an affine open `U`
  it is the closed immersion `G(k, Γ(E, U)) ⟶ G(k, Γ(E', U))` induced by the sections of `p`.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_toBase`: it lies over `X`.
* `AlgebraicGeometry.Scheme.Modules.Hom.isPullback_grassmannianComap`: the part of `G(k, E)` over
  the part of `G(k, E')` over an affine open `U` is `G(k, Γ(E, U))`.
* `AlgebraicGeometry.Scheme.Modules.Hom.isClosedImmersion_grassmannianComap`: it is a closed
  immersion.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_id` and
  `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_comp`: the identity induces the
  identity, and the construction is contravariantly functorial in epimorphisms.

## References

* J. Alper, *Stacks and moduli*, proof of Theorem 1.4.5.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* The Stacks Project, Tag 089R, for the quotient convention for Grassmannians.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {E E' : X.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]
  (p : E' ⟶ E) [Epi p] (k : ℕ)

/-- The closed immersions of the Grassmannians of sections over the affine opens are compatible
with the comparison morphisms: for affine opens `V ≤ U`, inverse image of kernels along the
sections of `p` commutes with base change from `U` to `V`. -/
private lemma grassmannianComap_grassmannianChartMap {U V : X.affineOpens} (h : V.val ≤ U.val) :
    (p.appₗ V.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen V.val V.property) k ≫
        grassmannianChartMap E' k h =
      grassmannianChartMap E k h ≫ (p.appₗ U.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  let _ := restrictionModule E' h
  have _ := isScalarTower_restriction E h
  have _ := isScalarTower_restriction E' h
  have hE' := E'.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl
  rw [grassmannianChartMap_eq, grassmannianChartMap_eq]
  -- replace the proofs mentioning `U.property : U.val ∈ X.affineOpens` by variables, so that
  -- rewriting does not have to unfold the membership
  generalize_proofs
  refine Module.Grassmannian.scheme_hom_ext fun A _ _ N ↦ ?_
  -- make `A` a `Γ(X, U)`-algebra through `Γ(X, V)`, so that the comparison morphisms can be
  -- computed on points
  let _ : Algebra Γ(X, U.val) A :=
    ((algebraMap Γ(X, V.val) A).comp (algebraMap Γ(X, U.val) Γ(X, V.val))).toAlgebra
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) A := .of_algebraMap_eq' rfl
  rw [Module.Grassmannian.toSchemeHom_comp_grassmannianComap_assoc,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom,
    IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom_assoc,
    Module.Grassmannian.toSchemeHom_comp_grassmannianComap]
  congr 1
  ext : 1
  -- the direct image along an isomorphism is the inverse image along its inverse
  simp only [IsBaseChange.toSubmodule_grassmannianEquiv, Module.Grassmannian.toSubmodule_comap,
    Submodule.map_equiv_eq_comap_symm, ← Submodule.comap_comp]
  congr 1
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (hE'.cancelBaseChange A).surjective y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [eq_comm, LinearEquiv.symm_apply_eq]
  -- both sides send `a ⊗ s|_V` to `a ⊗ p(s)` for a section `s` of `E'` over `U`
  induction x using hE'.tensorProduct_induction A with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    have hs : p.appₗ V.val (E'.sectionsRestrictionLinearMap h (fun _ ↦ rfl) s) =
        E.sectionsRestrictionLinearMap h (fun _ ↦ rfl) (p.appₗ U.val s) := by
      simp only [appₗ_apply, sectionsRestrictionLinearMap_apply]
      simpa using p.mapPresheaf.naturality_apply (homOfLE h).op s
    rw [LinearMap.baseChange_tmul, hs, IsBaseChange.cancelBaseChange_tmul,
      IsBaseChange.cancelBaseChange_tmul, LinearMap.baseChange_tmul]

/-- The closed immersions of the Grassmannians of sections, followed by the inclusions of the
parts of `G(k, E')` over the affine opens, are compatible with the comparison morphisms. -/
private lemma grassmannianChartMap_grassmannianComap_grassmannianι {U V : X.affineOpens}
    (h : U.val ≤ V.val) :
    grassmannianChartMap E k h ≫ (p.appₗ V.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen V.val V.property) k ≫ grassmannianι E' k V =
      (p.appₗ U.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k ≫ grassmannianι E' k U := by
  rw [← reassoc_of% grassmannianComap_grassmannianChartMap p k h,
    grassmannianChartMap_grassmannianι]

/-- The cocone over the Grassmannians `G(k, Γ(E, U))` of the sections of `E` over the affine opens
`U`, with vertex `G(k, E')` and legs the closed immersions induced by the sections of `p`
followed by the inclusions of the parts of `G(k, E')` over the `U`. -/
private noncomputable def grassmannianComapCocone : Cocone (grassmannianFunctor E k) where
  pt := grassmannian E' k
  ι :=
    { app U := eqToHom (grassmannianFunctor_obj E k U) ≫
        (p.appₗ U.val).grassmannianComap
          (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k ≫ grassmannianι E' k U
      naturality U V h := by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, grassmannianFunctor_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact congrArg (eqToHom (grassmannianFunctor_obj E k U) ≫ ·)
          (grassmannianChartMap_grassmannianComap_grassmannianι p k (leOfHom h)) }

/-- **The relative Grassmannian along a surjection.** An epimorphism `p : E' ⟶ E` of
quasi-coherent `𝒪_X`-modules induces a morphism of relative Grassmannians `G(k, E) ⟶ G(k, E')`
over `X` (`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap_toBase`), which composes a
rank-`k` quotient of `E` with `p`. Over each affine open `U` it is the closed immersion induced by
the surjection `Γ(E', U) → Γ(E, U)`
(`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianι_grassmannianComap`), and it is a closed
immersion (`AlgebraicGeometry.Scheme.Modules.Hom.isClosedImmersion_grassmannianComap`). -/
noncomputable def grassmannianComap : grassmannian E k ⟶ grassmannian E' k :=
  eqToHom (grassmannianCocone_pt E k).symm ≫
    (isColimitGrassmannianCocone E k).desc (grassmannianComapCocone p k)

/-- Over an affine open `U`, the morphism of relative Grassmannians induced by `p` is the closed
immersion `G(k, Γ(E, U)) ⟶ G(k, Γ(E', U))` induced by the surjection on sections over `U`. -/
@[reassoc (attr := simp)]
theorem grassmannianι_grassmannianComap (U : X.affineOpens) :
    grassmannianι E k U ≫ p.grassmannianComap k =
      (p.appₗ U.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k ≫ grassmannianι E' k U := by
  have h := (isColimitGrassmannianCocone E k).fac (grassmannianComapCocone p k) U
  -- the leg of the colimit cocone is `grassmannianι` up to `eqToHom`s; the index `U` is an affine
  -- open seen as an object of the directed cover, which `rw` does not unify syntactically
  erw [grassmannianCocone_ι_app] at h
  exact (cancel_epi (eqToHom (grassmannianFunctor_obj E k U))).mp h

/-- Two morphisms out of the relative Grassmannian agree as soon as they agree on the parts over
all affine opens. -/
private lemma grassmannian_hom_ext {Y : Scheme.{u}} {f g : grassmannian E k ⟶ Y}
    (h : ∀ U : X.affineOpens, grassmannianι E k U ≫ f = grassmannianι E k U ≫ g) :
    f = g := by
  have := (isColimitGrassmannianCocone E k).hom_ext
    (f := eqToHom (grassmannianCocone_pt E k) ≫ f)
    (f' := eqToHom (grassmannianCocone_pt E k) ≫ g)
    fun U ↦ by simp [grassmannianCocone_ι_app, h U]
  rwa [cancel_epi] at this

/-- The morphism of relative Grassmannians induced by `p` lies over `X`. -/
@[reassoc (attr := simp)]
theorem grassmannianComap_toBase :
    p.grassmannianComap k ≫ grassmannianToBase E' k = grassmannianToBase E k :=
  grassmannian_hom_ext k fun U ↦ by
    rw [grassmannianι_grassmannianComap_assoc, grassmannianι_toBase, grassmannianι_toBase,
      LinearMap.grassmannianComap_toSpec_assoc]

/-- **The relative Grassmannian along a surjection, over an affine open.** For an affine open `U`
of `X`, the part of `G(k, E)` over the part `G(k, Γ(E', U))` of `G(k, E')` over `U` is
`G(k, Γ(E, U))`, mapping to `G(k, Γ(E', U))` by the closed immersion induced by the sections
of `p`. -/
theorem isPullback_grassmannianComap (U : X.affineOpens) :
    IsPullback ((p.appₗ U.val).grassmannianComap
        (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k)
      (grassmannianι E k U) (grassmannianι E' k U) (p.grassmannianComap k) := by
  have H := isPullback_grassmannianι E k U
  rw [← LinearMap.grassmannianComap_toSpec_assoc _
    (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property),
    ← grassmannianComap_toBase p k] at H
  exact IsPullback.of_right H (grassmannianι_grassmannianComap p k U).symm
    (isPullback_grassmannianι E' k U)

/-- The parts of the relative Grassmannian over the affine opens cover it. -/
private lemma iSup_opensRange_grassmannianι :
    ⨆ U : X.affineOpens, (grassmannianι E k U).opensRange = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (grassmannianToBase E k x)))
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.val.ι)
    (g := grassmannianToBase E k) ⟨_, hU⟩ x rfl
  refine TopologicalSpace.Opens.mem_iSup.mpr
    ⟨U, (isPullback_grassmannianι E k U).isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd, hz]

/-- **The relative Grassmannian along a surjection is a closed immersion.** For an
epimorphism `p : E' ⟶ E` of quasi-coherent `𝒪_X`-modules, `G(k, E) ⟶ G(k, E')` is a closed
immersion: over the part of `G(k, E')` over each affine open it is the closed immersion of
Grassmannians of sections. -/
instance isClosedImmersion_grassmannianComap : IsClosedImmersion (p.grassmannianComap k) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ (iSup_opensRange_grassmannianι (E := E') k)
    fun U ↦ ?_
  have h := (isPullback_grassmannianComap p k U).flip
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictOpensRange _ _)).mpr ?_
  rw [← h.isoPullback_inv_snd]
  infer_instance

/-- The identity of `E` induces the identity of its relative Grassmannian. -/
@[simp]
theorem grassmannianComap_id : grassmannianComap (𝟙 E) k = 𝟙 _ :=
  grassmannian_hom_ext k fun U ↦ by
    simp only [grassmannianι_grassmannianComap, appₗ_id, LinearMap.grassmannianComap_id,
      Category.id_comp, Category.comp_id]

/-- **Functoriality.** The morphisms of relative Grassmannians induced by epimorphisms
`p' : E'' ⟶ E'` and `p : E' ⟶ E` compose to the morphism induced by `p' ≫ p`. -/
@[reassoc (attr := simp)]
theorem grassmannianComap_comp {E'' : X.Modules} [E''.IsQuasicoherent] (p' : E'' ⟶ E')
    [Epi p'] : p.grassmannianComap k ≫ p'.grassmannianComap k = (p' ≫ p).grassmannianComap k :=
  grassmannian_hom_ext k fun U ↦ by
    simp only [grassmannianι_grassmannianComap_assoc, grassmannianι_grassmannianComap,
      LinearMap.grassmannianComap_comp_assoc, appₗ_comp]

end AlgebraicGeometry.Scheme.Modules.Hom
