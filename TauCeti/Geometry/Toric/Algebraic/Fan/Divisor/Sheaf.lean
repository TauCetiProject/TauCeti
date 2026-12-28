/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Sections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward

/-!
# The sheaf of an invariant divisor on a toric scheme

Let `Φ` be a finite fan and `D = ∑ a_ρ D_ρ` an invariant divisor with integer ray coefficients. On
the affine chart `Spec R[P_σ]` of a cone `σ`, the monomial sections of `D` form the
`R[P_σ]`-module `S_σ(D) ⊆ R[M]` of Laurent polynomials supported on the characters `u` with
`u v_ρ ≥ -a_ρ` for the rays `ρ` of `σ` (`TauCeti.Toric.Fan.coneDivisorSections`). Restriction to a
face `τ ≤ σ` keeps the coefficients and is the localization of `S_σ(D)` at the monomial exposing
`τ` (`TauCeti.Toric.Fan.isLocalizedModule_coneDivisorSectionsRestrictOverChart`). This file glues
the associated sheaves `S_σ(D)~` along these restrictions into the quasi-coherent sheaf `O(D)` on
the toric scheme `X_{Φ,R}` over an arbitrary commutative ring `R`. No regularity of the cones is
assumed, so on a singular chart `O(D)` need not be invertible; over a regular fan every integer
invariant divisor is Cartier and `S_σ(D)` is free of rank one over `R[P_σ]`
(`TauCeti.Toric.Fan.coneDivisorSectionsCartierEquiv`).

The gluing uses `TauCeti.ModulesGlueData` on the diagram of affine charts whose colimit is
`X_{Φ,R}`. The transition morphisms `S_σ(D)~ ⟶ (Spec R[P_τ] → Spec R[P_σ])_* S_τ(D)~` are induced
by face restriction (`TauCeti.AlgebraicGeometry.tildeToPushforward`). They are compatible with
identities and composites because face restrictions are, and they are bijective over the image of
the face chart because face restriction is a localization. Hence the restriction of `O(D)` to the
chart of `σ` is `S_σ(D)~`.

The cones and the ambient real vector space live in the universe of the coefficient ring and the
lattice, as the gluing of modules requires a diagram indexed by a category in that universe.

## Main declarations

* `TauCeti.Toric.Fan.divisorSheafGlueData`: the gluing datum of the sheaves `S_σ(D)~` on the affine
  charts.
* `TauCeti.Toric.Fan.divisorSheaf`: the sheaf `O(D)` on `X_{Φ,R}`.
* `TauCeti.Toric.Fan.restrictDivisorSheafIso`: the restriction of `O(D)` to the chart of `σ` is
  `S_σ(D)~`.
* `TauCeti.Toric.Fan.isQuasicoherent_divisorSheaf`: `O(D)` is quasi-coherent.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.3.3.
* W. Fulton, *Introduction to Toric Varieties*, §3.3.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable (Φ) in
/-- The monomial section module of a cone, as a module over its chart ring. -/
abbrev coneDivisorSectionsModuleCat (σ : Φ.cones) (a : Φ.Ray → ℤ) :
    ModuleCat.{u} (CommRingCat.of (affineChartRing R Φ.lattice σ.val)) :=
  ModuleCat.of _ (Φ.coneDivisorSections R σ a)

/-- Face restriction of monomial sections, as a morphism of modules over the larger chart ring. -/
abbrev coneDivisorSectionsRestrictHom {σ τ : Φ.cones} (h : τ ≤ σ) (a : Φ.Ray → ℤ) :
    Φ.coneDivisorSectionsModuleCat R σ a ⟶
      (ModuleCat.restrictScalars (chartRestrictRingHom R h).hom).obj
        (Φ.coneDivisorSectionsModuleCat R τ a) :=
  letI := Module.compHom (Φ.coneDivisorSections R τ a) (chartRestrictRingHom R h).hom
  ModuleCat.ofHom (coneDivisorSectionsRestrictOverChart h a)

/-- Face restriction of monomial sections keeps each coefficient. -/
-- Rewrite before simp visits the ring map inside the restriction morphism.
@[simp↓]
theorem coe_coneDivisorSectionsRestrictHom_apply {σ τ : Φ.cones} (h : τ ≤ σ) {a : Φ.Ray → ℤ}
    (f : Φ.coneDivisorSections R σ a) :
    Subtype.val (p := (· ∈ Φ.coneDivisorSections R τ a))
      (coneDivisorSectionsRestrictHom R h a f) = f :=
  coe_coneDivisorSectionsRestrictOverChart h f

/-- The Cartier frame commutes with face restriction for every chart function. -/
-- Match the restriction morphism before simp simplifies its chart ring map.
@[simp↓]
theorem coneDivisorSectionsRestrictHom_cartierEquiv {σ τ : Φ.cones} {a : Φ.Ray → ℤ}
    {m : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ → m ρ.primitiveGenerator = -a ρ)
    (h : τ ≤ σ) (g : affineChartRing R Φ.lattice σ.val) :
    coneDivisorSectionsRestrictHom R h a (coneDivisorSectionsCartierEquiv (R := R) hm g) =
      coneDivisorSectionsCartierEquiv (R := R) (fun ρ hρ ↦ hm ρ (hρ.trans h))
        (chartRestrictRingHom R h g) := by
  apply Subtype.ext
  refine (coe_coneDivisorSectionsRestrictHom_apply R h _).trans ?_
  simp only [coe_coneDivisorSectionsCartierEquiv]
  simp only [chartRestrictRingHom, CommRingCat.hom_ofHom]
  rw [← RingHom.comp_apply, ← mapDomainRingHom_comp, AddSubmonoid.subtype_comp_inclusion]

variable (Φ) in
/-- The gluing datum of the sheaves `S_σ(D)~` on the affine charts of a fan, along the morphisms
induced by face restriction of monomial sections. -/
-- Expose the datum so that its charts and transition morphisms reduce in statements about the
-- glued sheaf.
@[expose] def divisorSheafGlueData (a : Φ.Ray → ℤ) : ModulesGlueData (Φ.affineChartDiagram R) where
  obj σ := tilde (Φ.coneDivisorSectionsModuleCat R σ a)
  map f := TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
      (coneDivisorSectionsRestrictHom R (leOfHom f) a) ≫
    (Scheme.Modules.pushforwardCongr (spec_map_chartRestrictRingHom R f)).hom.app _
  map_id σ :=
    TauCeti.AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_id
      (spec_map_chartRestrictRingHom R (𝟙 σ)) ((Φ.affineChartDiagram R).map_id σ)
      (coneDivisorSectionsRestrictHom R (leOfHom (𝟙 σ)) a) fun _ ↦
        Subtype.ext (coe_coneDivisorSectionsRestrictHom_apply R _ _)
  map_comp f g :=
    TauCeti.AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_comp
      (spec_map_chartRestrictRingHom R g) (spec_map_chartRestrictRingHom R f)
      (spec_map_chartRestrictRingHom R (f ≫ g)) ((Φ.affineChartDiagram R).map_comp f g)
      (coneDivisorSectionsRestrictHom R (leOfHom g) a)
      (coneDivisorSectionsRestrictHom R (leOfHom f) a)
      (coneDivisorSectionsRestrictHom R (leOfHom (f ≫ g)) a) fun x ↦ Subtype.ext
        ((coe_coneDivisorSectionsRestrictHom_apply R _ x).trans
          ((coe_coneDivisorSectionsRestrictHom_apply R _ _).trans
            (coe_coneDivisorSectionsRestrictHom_apply R _ x)).symm)

/-- The module of the gluing datum on the chart of `σ` is `S_σ(D)~`. -/
@[simp]
theorem divisorSheafGlueData_obj (a : Φ.Ray → ℤ) (σ : Φ.cones) :
    (Φ.divisorSheafGlueData R a).obj σ = tilde (Φ.coneDivisorSectionsModuleCat R σ a) :=
  (rfl)

/-- The transition morphism of the gluing datum along `τ ≤ σ` is induced by face restriction of
monomial sections. -/
theorem divisorSheafGlueData_map (a : Φ.Ray → ℤ) {τ σ : Φ.cones} (f : τ ⟶ σ) :
    (Φ.divisorSheafGlueData R a).map f =
      TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a) ≫
        (Scheme.Modules.pushforwardCongr (spec_map_chartRestrictRingHom R f)).hom.app _ :=
  (rfl)

/-- The transition maps of the gluing datum are bijective on sections over opens inside the image
of the face chart: restriction to a face is localization at the monomial exposing it. -/
theorem bijective_divisorSheafGlueData_map_app (a : Φ.Ray → ℤ) {τ σ : Φ.cones} (f : τ ⟶ σ)
    {W : ((Φ.affineChartDiagram R).obj σ).Opens}
    (hW : W ≤ ((Φ.affineChartDiagram R).map f).opensRange) :
    Function.Bijective (((Φ.divisorSheafGlueData R a).map f).app W) := by
  obtain ⟨m, hm, htau⟩ := (Φ.isToricCone σ.property).rational.exists_mem_dualSemigroup_inf_ker_eq
    Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f))
  have : IsLocalizedModule
      (Submonoid.powers (single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val) (1 : R)))
      (coneDivisorSectionsRestrictHom R (leOfHom f) a).hom :=
    isLocalizedModule_coneDivisorSectionsRestrictOverChart (leOfHom f) ⟨m, hm⟩ htau a
  have hW' : W ≤ PrimeSpectrum.basicOpen (single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val)
      (1 : R)) := by
    intro x hx
    have hxRange : x ∈ Set.range (faceAffineChartMap R Φ.lattice
        (Φ.isFaceOf_of_le σ.property τ.property (leOfHom f))) := by
      -- `using!` identifies the point types of the diagram objects with those of the affine
      -- charts after rewriting the map, and folds the existential into `Set.range` membership.
      simpa only [affineChartDiagram_map] using! Scheme.Hom.mem_opensRange.mp (hW hx)
    rwa [range_faceAffineChartMap R Φ.lattice (Φ.isToricCone σ.property).fg _ ⟨m, hm⟩ htau]
      at hxRange
  -- The transition morphism is the morphism induced by face restriction, followed by an
  -- isomorphism identifying pushforwards along equal morphisms.
  let e := (Scheme.Modules.pushforwardCongr (spec_map_chartRestrictRingHom R f)).app
    (tilde (Φ.coneDivisorSectionsModuleCat R τ a))
  have : IsIso (e.hom.app W) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp e.isIso_hom W
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp
    (TauCeti.AlgebraicGeometry.bijective_tildeToPushforward_app (chartRestrictRingHom R (leOfHom f))
      (coneDivisorSectionsRestrictHom R (leOfHom f) a) _ hW')

/-- The transition morphism of the gluing datum sends the section of a monomial section over an
open of the chart of `σ` to the section of its restriction to the chart of `τ` over the preimage. -/
theorem divisorSheafGlueData_map_toOpen (a : Φ.Ray → ℤ) {τ σ : Φ.cones} (f : τ ⟶ σ)
    (U : ((Φ.affineChartDiagram R).obj σ).Opens) (x : Φ.coneDivisorSections R σ a) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (((Φ.divisorSheafGlueData R a).map f).val.app (.op U)
      (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a) U x) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ a) ((Φ.affineChartDiagram R).map f ⁻¹ᵁ U)
        (coneDivisorSectionsRestrictHom R (leOfHom f) a x)) :=
  TauCeti.AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_toOpen
    (spec_map_chartRestrictRingHom R f) (coneDivisorSectionsRestrictHom R (leOfHom f) a) U x

/-- Over an open of the toric scheme, the transition morphism of the glued sheaf sends the section
of a monomial section on the chart of `σ` to the section of its restriction to the face `τ`. -/
theorem divisorSheafGlueData_transition_toOpen (a : Φ.Ray → ℤ) {τ σ : Φ.cones} (f : τ ⟶ σ)
    (U : (Limits.colimit (Φ.affineChartDiagram R)).Opens) (x : Φ.coneDivisorSections R σ a) :
    ((Φ.divisorSheafGlueData R a).transition f).app U
        (tilde.toOpen (Φ.coneDivisorSectionsModuleCat R σ a)
          (Limits.colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U) x) =
      tilde.toOpen (Φ.coneDivisorSectionsModuleCat R τ a)
        (Limits.colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
        (coneDivisorSectionsRestrictHom R (leOfHom f) a x) := by
  refine ((Φ.divisorSheafGlueData R a).transition_app_apply f U _).trans ?_
  -- The gluing formula uses `Hom.app`, whose underlying map is the presheaf's `val.app`.
  refine (congrArg _ (Φ.divisorSheafGlueData_map_toOpen R a f
    (Limits.colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U) x)).trans ?_
  exact ConcreteCategory.congr_hom (tilde.toOpen_res
    (Φ.coneDivisorSectionsModuleCat R τ a)
    ((Φ.affineChartDiagram R).map f ⁻¹ᵁ (Limits.colimit.ι (Φ.affineChartDiagram R) σ ⁻¹ᵁ U))
    (Limits.colimit.ι (Φ.affineChartDiagram R) τ ⁻¹ᵁ U)
    (eqToHom (by rw [← Scheme.Hom.comp_preimage, Limits.colimit.w]))) _

variable (Φ) in
/-- The sheaf `O(D)` of the invariant divisor with integer ray coefficients `a` on the toric scheme
`X_{Φ,R}`: the glued sheaf of the modules `S_σ(D)~` of monomial sections on the affine charts. -/
-- Expose the glued sheaf so that the projections and the gluing of morphisms of
-- `TauCeti.ModulesGlueData` apply to it.
@[expose] def divisorSheaf (a : Φ.Ray → ℤ) : (Φ.finiteFanScheme R).Modules :=
  (Φ.divisorSheafGlueData R a).glued

variable (Φ) in
/-- **The sheaf `O(D)` on an affine chart**: its restriction to the affine chart of `σ` is the sheaf
associated with the module `S_σ(D)` of monomial sections on that chart. -/
def restrictDivisorSheafIso (a : Φ.Ray → ℤ) (σ : Φ.cones) :
    (Φ.divisorSheaf R a).restrict (Φ.affineChartι R σ) ≅
      tilde (Φ.coneDivisorSectionsModuleCat R σ a) :=
  (Φ.divisorSheafGlueData R a).restrictGluedIso
    (fun f _ hW ↦ bijective_divisorSheafGlueData_map_app R a f hW) σ

/-- The restriction isomorphism is induced by the projection of the glued sheaf onto the chart. -/
theorem restrictDivisorSheafIso_hom (a : Φ.Ray → ℤ) (σ : Φ.cones) :
    (Φ.restrictDivisorSheafIso R a σ).hom = (Φ.divisorSheafGlueData R a).restrictGluedHom σ :=
  ModulesGlueData.restrictGluedIso_hom _ _ σ

/-- On an open of a chart, the restriction isomorphism projects sections over its image to
sections of the associated sheaf of monomial sections, using the equality of the open with
the preimage of its image. -/
theorem restrictDivisorSheafIso_hom_app_apply (a : Φ.Ray → ℤ) (σ : Φ.cones)
    (W : (affineChart R Φ.lattice σ.val).Opens)
    (s : Γ((Φ.divisorSheaf R a).restrict (Φ.affineChartι R σ), W)) :
    (Φ.restrictDivisorSheafIso R a σ).hom.app W s =
      (tilde (Φ.coneDivisorSectionsModuleCat R σ a)).presheaf.map
        (eqToHom ((Φ.affineChartι R σ).preimage_image_eq W).symm).op
        (((Φ.divisorSheafGlueData R a).π σ).app (Φ.affineChartι R σ ''ᵁ W) s) := by
  rw [restrictDivisorSheafIso_hom]
  exact (Φ.divisorSheafGlueData R a).restrictGluedHom_app_apply σ W s

/-- The projections defining the chart isomorphisms of `O(D)` commute with face restriction. -/
theorem restrictDivisorSheafIso_hom_naturality {σ τ : Φ.cones} (a : Φ.Ray → ℤ) (f : τ ⟶ σ) :
    ((Scheme.Modules.restrictFunctorCongr
        (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f))).app
        (Φ.divisorSheaf R a)).hom ≫
      (Φ.restrictDivisorSheafIso R a τ).hom =
    ((Scheme.Modules.restrictFunctorComp (Spec.map (chartRestrictRingHom R (leOfHom f)))
        (Φ.affineChartι R σ)).app (Φ.divisorSheaf R a)).hom ≫
      (Scheme.Modules.restrictFunctor (Spec.map (chartRestrictRingHom R (leOfHom f)))).map
        (Φ.restrictDivisorSheafIso R a σ).hom ≫
      ((Scheme.Modules.restrictAdjunction (Spec.map (chartRestrictRingHom R (leOfHom f)))).homEquiv
        _ _).symm
        (TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
          (coneDivisorSectionsRestrictHom R (leOfHom f) a)) := by
  let D := Φ.divisorSheafGlueData R a
  let y := TauCeti.AlgebraicGeometry.tildeToPushforward (chartRestrictRingHom R (leOfHom f))
    (coneDivisorSectionsRestrictHom R (leOfHom f) a)
  have htransition := D.transition_eq_of_map_comp_pushforwardCongr f
    (spec_map_chartRestrictRingHom R f) y
    (Φ.divisorSheafGlueData_map R a f)
  rw [restrictDivisorSheafIso_hom R a τ, restrictDivisorSheafIso_hom R a σ,
    D.restrictGluedHom_eq τ, D.restrictGluedHom_eq σ, ← D.π_transition f, htransition]
  exact Scheme.Modules.restrictAdjunction_homEquiv_symm_comp_pushforward_map
    (Φ.specMap_chartRestrictRingHom_comp_affineChartι R (leOfHom f)) (D.π σ) y

/-- The sheaf `O(D)` is quasi-coherent. -/
instance isQuasicoherent_divisorSheaf (a : Φ.Ray → ℤ) :
    (Φ.divisorSheaf R a).IsQuasicoherent := by
  refine ((Φ.divisorSheaf R a).isQuasicoherent_iff_of_iSup_eq_top
    (fun σ ↦ (Φ.affineChartι R σ).opensRange) ?_).2 fun σ ↦ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨σ, y, rfl⟩
  -- On the image of a chart, `O(D)` is, up to the isomorphism of the chart with its image, the
  -- sheaf associated with the monomial sections on the chart.
  let e := (Φ.affineChartι R σ).isoOpensRange
  rw [← Scheme.Modules.isQuasicoherent_restrict_iff_of_isIso _ e.hom]
  exact (SheafOfModules.isQuasicoherent (affineChart R Φ.lattice σ.val).ringCatSheaf).prop_of_iso
    (((Scheme.Modules.restrictFunctorComp e.hom (Φ.affineChartι R σ).opensRange.ι).app _).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (Scheme.Hom.isoOpensRange_hom_ι _)).app _ ≪≫
      Φ.restrictDivisorSheafIso R a σ).symm inferInstance

end TauCeti.Toric.Fan
