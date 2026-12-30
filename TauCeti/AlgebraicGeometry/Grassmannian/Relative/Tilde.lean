/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified

/-!
# The relative Grassmannian of the sheaf of a module

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number. The relative
Grassmannian `G(k, M~)` of the quasi-coherent sheaf `M~` on `Spec R` is Tau Ceti's Grassmannian
scheme `G(k, M)` of the module, over `Spec R`
(`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`).

Over the affine open `⊤` of `Spec R` the relative Grassmannian is `G(k, Γ(M~, ⊤))` over
`Spec Γ(Spec R, ⊤)` (`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`), and
the inclusion of this part is an isomorphism because `Spec R` is affine
(`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianι_top`). The
change of base ring along `R ≅ Γ(Spec R, ⊤)` is a base change of modules
(`AlgebraicGeometry.isBaseChange_tildeToTop`), so the base change morphism
`IsBaseChange.grassmannianSchemeHom` gives `G(k, Γ(M~, ⊤)) ≅ G(k, M)`.

So a morphism `f : X ⟶ G(k, M~)` over `g : X ⟶ Spec R` is given over an affine open `U` of `X` by a
submodule of `Γ(X, U) ⊗ M`, and this submodule is the kernel of the quotient of `g^* M~` classified
by `f`, on sections over `U`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`: `G(k, M~) ≅ G(k, M)`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianι_grassmannianTildeIso_hom`: on the part over `⊤`
  it is the base change morphism.
* `AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_hom_toSpec`,
  `AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_inv_toBase`: it lies over `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom_grassmannianTildeIso_hom`: it is compatible
  with pullback along `g : X ⟶ Spec R`.
* `AlgebraicGeometry.Scheme.Hom.ker_appₗ_grassmannianClassifiedQuotientπ_tilde`: the kernel of the
  classified quotient of `g^* M~` on the sections over an affine open.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (k : ℕ)

/-- Changing the base ring along `R ≅ Γ(Spec R, ⊤)` is an isomorphism of Grassmannians. -/
instance isIso_grassmannianSchemeHom_tildeToTop :
    IsIso ((isBaseChange_tildeToTop M).grassmannianSchemeHom k) :=
  (isBaseChange_tildeToTop M).isIso_grassmannianSchemeHom k bijective_algebraMap_Spec_top

/-- **The relative Grassmannian of `M~` is the Grassmannian of `M`.** For a module `M` over a
commutative ring `R`, the relative Grassmannian `G(k, M~)` of the quasi-coherent sheaf `M~` on
`Spec R` is isomorphic to the Grassmannian scheme `G(k, M)`, over `Spec R`
(`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso_hom_toSpec`). -/
noncomputable def grassmannianTildeIso :
    grassmannian (tilde M) k ≅ Module.Grassmannian.scheme R M k :=
  (asIso (grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩)).symm ≪≫
    asIso ((isBaseChange_tildeToTop M).grassmannianSchemeHom k)

/-- On the part over `⊤`, the isomorphism `G(k, M~) ≅ G(k, M)` is the base change morphism along
`R ≅ Γ(Spec R, ⊤)`. -/
@[reassoc (attr := simp)]
theorem grassmannianι_grassmannianTildeIso_hom :
    grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩ ≫ (grassmannianTildeIso M k).hom =
      (isBaseChange_tildeToTop M).grassmannianSchemeHom k := by
  rw [grassmannianTildeIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    IsIso.hom_inv_id_assoc]

/-- The isomorphism `G(k, M~) ≅ G(k, M)` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem grassmannianTildeIso_hom_toSpec :
    (grassmannianTildeIso M k).hom ≫ Module.Grassmannian.toSpec R M k =
      grassmannianToBase (tilde M) k := by
  rw [← cancel_epi (grassmannianι (tilde M) k ⟨⊤, isAffineOpen_top _⟩),
    grassmannianι_grassmannianTildeIso_hom_assoc, IsBaseChange.grassmannianSchemeHom_toSpec,
    grassmannianι_toBase, Spec_map_algebraMap_Spec_top]
  -- The two sides differ only in how the base and the open are written: the chart over
  -- `⟨⊤, _⟩ : (Spec R).affineOpens` uses its projections `.val` and `.property`, and
  -- `Module.Grassmannian.toSpec` lands in `Spec (CommRingCat.of R)`, which is `Spec R` by the
  -- structure eta of `CommRingCat`.
  rfl

/-- The inverse of `G(k, M~) ≅ G(k, M)` lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem grassmannianTildeIso_inv_toBase :
    (grassmannianTildeIso M k).inv ≫ grassmannianToBase (tilde M) k =
      Module.Grassmannian.toSpec R M k := by
  rw [Iso.inv_comp_eq, grassmannianTildeIso_hom_toSpec]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (k : ℕ) {X : Scheme.{u}}

/-- For `g : X ⟶ Spec R`, the comparison `G(k, g^* M~) ⟶ G(k, M~)` of relative Grassmannians is, up
to the identification of `G(k, M~)` with `G(k, M)`, the comparison of
`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHom`. -/
@[reassoc (attr := simp)]
theorem Hom.pullbackGrassmannianHom_grassmannianTildeIso_hom (g : X ⟶ Spec R) :
    g.pullbackGrassmannianHom (tilde M) k ≫ (Modules.grassmannianTildeIso M k).hom =
      g.pullbackTildeGrassmannianHom M k := by
  refine Modules.grassmannian_hom_ext fun U ↦ ?_
  let E := (Modules.pullback g).obj (tilde M)
  let := g.sectionsAlgebra U.val
  let := g.pullbackTildeSectionsModule M U.val
  have := g.isScalarTower_pullbackTildeSections M U.val
  let : Algebra Γ(Spec R, ⊤) Γ(X, U.val) := (g.appLE ⊤ U.val le_top).hom.toAlgebra
  let : Module Γ(Spec R, ⊤) Γ(E, U.val) := Module.compHom _ (g.appLE ⊤ U.val le_top).hom
  have : IsScalarTower Γ(Spec R, ⊤) Γ(X, U.val) Γ(E, U.val) := .of_compHom _ _ _
  have : IsScalarTower R Γ(Spec R, ⊤) Γ(X, U.val) :=
    .of_algebraMap_eq' (g.algebraMap_sections U.val)
  have : IsScalarTower R Γ(Spec R, ⊤) Γ(E, U.val) := .to₁₂₄ _ _ Γ(X, U.val) _
  rw [Hom.grassmannianι_pullbackGrassmannianHom_assoc g (tilde M) k
      (U := ⟨⊤, isAffineOpen_top _⟩) le_top,
    Modules.grassmannianι_grassmannianTildeIso_hom, Hom.grassmannianι_pullbackTildeGrassmannianHom,
    IsBaseChange.grassmannianSchemeHom_comp]
  refine IsBaseChange.grassmannianSchemeHom_congr _ k
    (g.isBaseChange_pullbackTildeSections M U.property) ?_
  ext m
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.coe_toLinearMapOfCompHom,
    g.pullbackTildeSections_apply]

open TensorProduct Module.Grassmannian in
/-- **Sections of the classified kernel.** Let `f : X ⟶ G(k, M~)` be a morphism over
`g : X ⟶ Spec R`, and let its restriction to an affine open `U` be the point of `G(k, M)` given by a
submodule `N` of `Γ(X, U) ⊗ M`. Then the kernel of `g^* M~ → Q` on sections over `U`, for the
quotient `Q` classified by `f`, is the image of `N`. -/
theorem Hom.ker_appₗ_grassmannianClassifiedQuotientπ_tilde (g : X ⟶ Spec R)
    (f : X ⟶ Modules.grassmannian (tilde M) k)
    (hf : f ≫ Modules.grassmannianToBase (tilde M) k = g) (U : X.affineOpens) :
    letI := g.sectionsAlgebra U.val
    ∀ N : G(k, Γ(X, U.val) ⊗[R] M; Γ(X, U.val)),
      toSchemeHom N = U.property.fromSpec ≫ f ≫ (Modules.grassmannianTildeIso M k).hom →
    LinearMap.ker ((g.grassmannianClassifiedQuotientπ f hf).appₗ U) =
      N.toSubmodule.map (g.pullbackTildeSectionsEquiv M U.property).toLinearMap := by
  intro N hN
  let := g.sectionsAlgebra U.val
  let e := g.pullbackTildeSectionsEquiv M U.property
  have h : Modules.grassmannianSectionPoint (g.grassmannianPullbackSection f hf)
      (g.grassmannianPullbackSection_toBase f hf) U = e.grassmannianCongr N := by
    refine (Modules.grassmannianSectionPoint_eq_iff _ _ U _).2 ?_
    refine (g.isPullback_pullbackGrassmannianHom (tilde M) k).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, grassmannianPullbackSection_toBase, Category.comp_id,
        Modules.grassmannianι_toBase, toSchemeHom_toSpec_assoc]
      simp
    have he : e.symm.grassmannianCongr (e.grassmannianCongr N) = N := by
      rw [← LinearEquiv.grassmannianCongr_symm, Equiv.symm_apply_apply]
    have hr : (U.property.fromSpec ≫ g.grassmannianPullbackSection f hf) ≫
        g.pullbackGrassmannianHom (tilde M) k ≫ (Modules.grassmannianTildeIso M k).hom =
          toSchemeHom N := by
      rw [hN, ← Category.assoc _ _ (Modules.grassmannianTildeIso M k).hom]
      simp only [Category.assoc]
      exact congrArg (U.property.fromSpec ≫ ·) (by
        rw [← Category.assoc, grassmannianPullbackSection_pullbackGrassmannianHom])
    rw [← cancel_mono (Modules.grassmannianTildeIso M k).hom, Category.assoc, Category.assoc]
    refine Eq.trans ?_ hr.symm
    rw [pullbackGrassmannianHom_grassmannianTildeIso_hom,
      grassmannianι_pullbackTildeGrassmannianHom_eq_comp_baseChangeHom,
      toSchemeHom_comp_schemeIsoOfLinearEquiv_hom_assoc, toSchemeHom_comp_baseChangeHom]
    refine congrArg toSchemeHom ?_
    refine (congrArg _ ((grassmannianCongr_baseChange Γ(X, U.val) e.symm _).trans
      (congrArg (·.baseChange Γ(X, U.val)) he))).trans ?_
    rw [baseChangeEquiv_baseChange]
    exact map_id k (.of R Γ(X, U.val)) N
  rw [ker_appₗ_grassmannianClassifiedQuotientπ, h, LinearEquiv.toSubmodule_grassmannianCongr_apply]

end AlgebraicGeometry.Scheme
