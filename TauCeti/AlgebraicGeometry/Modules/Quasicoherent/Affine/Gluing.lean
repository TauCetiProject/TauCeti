/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Gluing
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic

/-!
# Quasi-coherent modules from their sections over affine opens

A quasi-coherent module on a scheme `X` is determined by its sections over the affine opens of `X`
and their restrictions to basic opens. Conversely, suppose given a `Γ(X, U)`-module `M_U` for every
affine open `U`, with restriction maps `M_U → M_{D(f)}` for `f ∈ Γ(X, U)` which compose and which
are localizations at the powers of `f`. This file constructs a quasi-coherent module with sections
`M_U` over `U`, compatibly with restriction to basic opens, by gluing the sheaves associated with
the modules `M_U` on the charts `Spec Γ(X, U)`. No compatibility between affine opens is needed
unless one is a basic open of the other.

## Main definitions

* `TauCeti.AffineModuleData X`: compatible modules over the rings of functions on the affine opens.
* `TauCeti.AffineModuleData.sheaf`: the quasi-coherent module which they define.
* `TauCeti.AffineModuleData.sectionsEquiv`: its sections over an affine open `U` are the module over
  `U`.
* `TauCeti.AffineModuleData.lift`: the morphism from a module `E` to `D.sheaf` defined by compatible
  linear maps from the sections of `E` over the affine opens `U` to the modules `D.obj U`.

## Main results

* `TauCeti.AffineModuleData.res_self`: the restriction map from an affine open to itself is the
  identity.
* `TauCeti.AffineModuleData.sectionsEquiv_map`: the identification `sectionsEquiv` of the sections is
  compatible with restriction to basic opens.
* `TauCeti.AffineModuleData.sectionsEquiv_map_eq_iff`: restriction between any two affine opens
  `V ⊆ U` is determined by the restriction maps to the common basic opens of `U` and `V`.
* `TauCeti.AffineModuleData.isQuasicoherent_sheaf`: the module is quasi-coherent.
* `TauCeti.AffineModuleData.sectionsEquiv_lift_app`, `TauCeti.AffineModuleData.hom_ext`: the
  universal property of `D.sheaf`. The morphism `lift` is given on affine opens by the maps which
  define it, and a morphism to `D.sheaf` is determined by its values on affine opens.

## References

* R. Hartshorne, *Algebraic Geometry*, II.5.
* The Stacks Project, [Tag 01LG](https://stacks.math.columbia.edu/tag/01LG), for relative gluing
  over affine opens.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti

open _root_.AlgebraicGeometry Scheme AffineZariskiSite

universe u

variable (X : Scheme.{u})

/-- Data defining a quasi-coherent module on a scheme `X` by its sections over affine opens: a
module over `Γ(X, U)` for every affine open `U`, with restriction maps along the inclusions `D(f) ⊆
U` of basic opens, which compose and are localizations. -/
structure AffineModuleData where
  /-- The module over an affine open. -/
  obj (U : X.AffineZariskiSite) : ModuleCat.{u} Γ(X, U.toOpens)
  /-- Restriction to a basic open `V` of `U`, which is the meaning of `V ≤ U` in the small affine
  Zariski site. -/
  res {U V : X.AffineZariskiSite} (h : V ≤ U) :
    obj U ⟶ (ModuleCat.restrictScalars (restrictHom h).hom).obj (obj V)
  /-- Restrictions compose. -/
  res_res {U V W : X.AffineZariskiSite} (hVU : V ≤ U) (hWV : W ≤ V) (m : obj U) :
    res hWV (res hVU m) = res (hWV.trans hVU) m
  /-- Restriction to a basic open `D(f)` is the localization at `f`. -/
  isLocalizedModule (U : X.AffineZariskiSite) (f : Γ(X, U.toOpens)) :
    IsLocalizedModule (.powers f) (res (U.basicOpen_le f)).hom

attribute [simp] AffineModuleData.res_res

namespace AffineModuleData

variable {X} (D : AffineModuleData X)

/-- Restriction from an affine open to itself is the identity. This follows from the other
conditions, so it is not a field of `AffineModuleData`. -/
@[simp]
theorem res_self (U : X.AffineZariskiSite) (m : D.obj U) : D.res (le_refl U) m = m := by
  -- Restriction to `D(1)` is injective, since it is the localization at `1`.
  have := D.isLocalizedModule U 1
  exact IsLocalizedModule.injective_of_isSMulRegular_powers (D.res (U.basicOpen_le 1)).hom
    (IsSMulRegular.one _) (D.res_res (le_refl U) (U.basicOpen_le 1) m)

/-- The sheaves associated with the modules `D.obj U`, as a gluing datum on the charts of `X`. -/
private def glueData : ModulesGlueData (specDiagram X) where
  obj U := tilde (D.obj U)
  map f := AlgebraicGeometry.tildeToPushforward (restrictHom (leOfHom f))
      (D.res (leOfHom f)) ≫ (Modules.pushforwardCongr (g := (specDiagram X).map f) rfl).hom.app _
  map_id _ _ _ :=
    AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_id
      _ ((specDiagram X).map_id _) (D.res _) (D.res_self _) _ _
  map_comp f g _ _ :=
    AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_app_apply_of_eq_comp
      _ _ _ ((specDiagram X).map_comp f g) (D.res (leOfHom g)) (D.res (leOfHom f))
      (D.res (leOfHom (f ≫ g))) (fun m ↦ (D.res_res (leOfHom g) (leOfHom f) m).symm) _ _

private theorem glueData_map {V U : X.AffineZariskiSite} (h : V ≤ U) :
    D.glueData.map (homOfLE h) =
      AlgebraicGeometry.tildeToPushforward (restrictHom h) (D.res h) :=
  -- The comparison along `rfl` is the identity.
  (congrArg (fun e ↦ _ ≫ e.hom.app _) (Modules.pushforwardCongr_refl _)).trans (Category.comp_id _)

private theorem bijective_glueData_map_app {V U : X.AffineZariskiSite} (f : V ⟶ U)
    (W : ((specDiagram X).obj U).Opens) (hW : W ≤ ((specDiagram X).map f).opensRange) :
    Function.Bijective ((D.glueData.map f).app W) := by
  obtain ⟨g, hg⟩ := leOfHom f
  obtain rfl : U.basicOpen g = V := Subtype.ext hg
  have := D.isLocalizedModule U g
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _, D.glueData_map]
  exact AlgebraicGeometry.bijective_tildeToPushforward_app _
    (D.res (leOfHom f)) g (hW.trans (opensRange_specDiagram_map U g).le)

/-- The quasi-coherent module on `X` defined by compatible modules over the affine opens. -/
def sheaf : X.Modules :=
  (Modules.pushforward (colimitSpecDiagramIso X).hom).obj D.glueData.glued

/-- The projection of `D.sheaf` to the sheaf associated with `D.obj U` on the chart of `U`. -/
private def toChart (U : X.AffineZariskiSite) :
    D.sheaf ⟶ (Modules.pushforward U.property.fromSpec).obj (tilde (D.obj U)) :=
  D.glueData.pushforwardπ (colimitSpecDiagramIso X).hom U ≫
    (Modules.pushforwardCongr (ι_colimitSpecDiagramIso_hom U)).hom.app (tilde (D.obj U))

/-- The projection to the chart of `U` is bijective on sections over `U`. -/
private theorem bijective_toChart_app (U : X.AffineZariskiSite) :
    Function.Bijective ((D.toChart U).app U.toOpens) := by
  have hU : (colimitSpecDiagramIso X).hom ⁻¹ᵁ U.toOpens =
      (colimit.ι (specDiagram X) U).opensRange := by
    rw [← Scheme.Hom.preimage_image_eq (colimitSpecDiagramIso X).hom
      (colimit.ι (specDiagram X) U).opensRange, ← Scheme.Hom.opensRange_comp]
    simp only [ι_colimitSpecDiagramIso_hom]
    exact congrArg _ U.property.opensRange_fromSpec.symm
  have h₁ := D.glueData.bijective_pushforwardπ_app _ D.bijective_glueData_map_app hU.le
  have h₂ := ConcreteCategory.bijective_of_isIso
    (((Modules.pushforwardCongr (ι_colimitSpecDiagramIso_hom U)).hom.app
      (tilde (D.obj U))).app U.toOpens)
  exact h₂.comp h₁

private theorem toChart_comp {V U : X.AffineZariskiSite} (h : V ≤ U) :
    D.toChart U ≫ (Modules.pushforward U.property.fromSpec).map
      (AlgebraicGeometry.tildeToPushforward (restrictHom h) (D.res h)) ≫
      (Modules.pushforwardComp (Spec.map (restrictHom h)) U.property.fromSpec).hom.app _ ≫
      (Modules.pushforwardCongr (IsAffineOpen.map_fromSpec _ _ _)).hom.app _ =
    D.toChart V := by
  rw [← D.glueData_map h]
  exact D.glueData.pushforwardπ_comp_pushforwardCongr_map (colimitSpecDiagramIso X).hom (homOfLE h)
    (ι_colimitSpecDiagramIso_hom V) (ι_colimitSpecDiagramIso_hom U) _

/-- The sections over an affine open `U` of the module defined by `D` are `D.obj U`. -/
def sectionsEquiv (U : X.AffineZariskiSite) : Γ(D.sheaf, U.toOpens) ≃ₗ[Γ(X, U.toOpens)] D.obj U :=
  U.property.sectionsEquivOfTilde (D.toChart U) (D.bijective_toChart_app U)

/-- Restriction of sections of the module defined by `D` from an affine open `U` to a basic open `V`
of `U` is given by the restriction maps of `D`. -/
@[simp]
theorem sectionsEquiv_map {U V : X.AffineZariskiSite} (h : V ≤ U) (s : Γ(D.sheaf, U.toOpens)) :
    D.sectionsEquiv V (D.sheaf.presheaf.map (homOfLE (toOpens_mono h)).op s) =
      D.res h (D.sectionsEquiv U s) := by
  have hs : (D.toChart U).app U.toOpens s =
      tilde.toOpen (D.obj U) (U.property.fromSpec ⁻¹ᵁ U.toOpens) (D.sectionsEquiv U s) :=
    (U.property.toOpen_sectionsEquivOfTilde _ (D.bijective_toChart_app U) s).symm
  have hV : V.property.fromSpec ⁻¹ᵁ V.toOpens ≤ V.property.fromSpec ⁻¹ᵁ U.toOpens :=
    V.property.fromSpec.preimage_mono (toOpens_mono h)
  have key : (D.toChart V).app U.toOpens s =
      tilde.toOpen (D.obj V) (V.property.fromSpec ⁻¹ᵁ U.toOpens)
        (D.res h (D.sectionsEquiv U s)) := by
    refine congr(Modules.Hom.app $(D.toChart_comp h) U.toOpens s).symm.trans ?_
    let W := U.property.fromSpec ⁻¹ᵁ U.toOpens
    let t := AlgebraicGeometry.tildeToPushforward (restrictHom h) (D.res h)
    have ht : t.app W (tilde.toOpen (D.obj U) W (D.sectionsEquiv U s)) =
        tilde.toOpen (D.obj V) (Spec.map (restrictHom h) ⁻¹ᵁ W)
          (D.res h (D.sectionsEquiv U s)) := by
      have := AlgebraicGeometry.tildeToPushforward_comp_pushforwardCongr_toOpen rfl
        (D.res h) W (D.sectionsEquiv U s)
      rwa [Modules.pushforwardCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at this
    have hW : V.property.fromSpec ⁻¹ᵁ U.toOpens = Spec.map (restrictHom h) ⁻¹ᵁ W := by
      rw [← U.property.map_fromSpec V.property (homOfLE (toOpens_mono h)).op,
        Scheme.Hom.comp_preimage]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (tilde.toOpen_res (D.obj V) _ _ (eqToHom hW)) (D.res h (D.sectionsEquiv U s)))
    refine Eq.trans ?_ (congrArg ((tilde (D.obj V)).presheaf.map (eqToHom hW).op)
      ((congrArg (t.app W) hs).trans ht))
    -- The pushforward comparisons act on sections by restriction along equalities of opens
    -- (`Modules.pushforwardCongr_hom_app_app`, `Modules.pushforwardComp_hom_app_app`).
    rfl
  refine (V.property.sectionsEquivOfTilde_eq_iff _ (D.bijective_toChart_app V)).2 ?_
  refine (Modules.Hom.naturality_apply (D.toChart V) (homOfLE (toOpens_mono h)) s).trans ?_
  refine (congrArg _ key).trans ?_
  exact ConcreteCategory.congr_hom (tilde.toOpen_res (D.obj V) _ _ (homOfLE hV)) _

/-- Restriction of sections of the module defined by `D` between any two affine opens `V ⊆ U`, where
`V` need not be a basic open of `U`: a section `s` over `U`, with element `D.sectionsEquiv U s` of
`D.obj U`, restricts to the section over `V` with element `m` if and only if the two elements have
the same restriction to every common basic open of `U` and `V`. -/
theorem sectionsEquiv_map_eq_iff {U V : X.AffineZariskiSite} (h : V.toOpens ≤ U.toOpens)
    (s : Γ(D.sheaf, U.toOpens)) (m : D.obj V) :
    D.sectionsEquiv V (D.sheaf.presheaf.map (homOfLE h).op s) = m ↔
      ∀ (W : X.AffineZariskiSite) (hWU : W ≤ U) (hWV : W ≤ V),
        D.res hWU (D.sectionsEquiv U s) = D.res hWV m := by
  -- Restriction from `U` to `W` factors through `V`.
  have key {W : X.AffineZariskiSite} (hWU : W ≤ U) (hWV : W ≤ V) :
      D.sheaf.presheaf.map (homOfLE (toOpens_mono hWV)).op
          (D.sheaf.presheaf.map (homOfLE h).op s) =
        D.sheaf.presheaf.map (homOfLE (toOpens_mono hWU)).op s := by
    rw [← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro rfl W hWU hWV
    rw [← D.sectionsEquiv_map hWU, ← D.sectionsEquiv_map hWV, key hWU hWV]
  -- The affine open `V` is covered by opens `W` which are basic opens of both `U` and `V`.
  refine (D.sectionsEquiv V).eq_symm_apply.1 <|
    TopCat.Presheaf.IsSheaf.section_ext D.sheaf.isSheaf fun x hx ↦ ?_
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.property V.property x ⟨h hx, hx⟩
  have hWU : V.basicOpen g ≤ U := ⟨f, hfg⟩
  have hWV : V.basicOpen g ≤ V := V.basicOpen_le g
  refine ⟨(V.basicOpen g).toOpens, toOpens_mono hWV, hfg.le hxf,
    (key hWU hWV).trans ((D.sectionsEquiv _).injective ?_)⟩
  rw [D.sectionsEquiv_map hWU, D.sectionsEquiv_map hWV, LinearEquiv.apply_symm_apply, hm _ hWU hWV]

/-- The module defined by `D` is quasi-coherent. -/
instance isQuasicoherent_sheaf : D.sheaf.IsQuasicoherent := by
  refine D.sheaf.isQuasicoherent_of_isLocalizedModule (fun U : X.AffineZariskiSite ↦ U.toOpens)
    (fun U ↦ U.property) (isOpenCover_toOpens X).iSup_eq_top fun U f ↦ ?_
  have := D.isLocalizedModule U f
  let e : Γ(D.sheaf, X.basicOpen f) ≃ₗ[Γ(X, U.toOpens)]
      (ModuleCat.restrictScalars (restrictHom (U.basicOpen_le f)).hom).obj
        (D.obj (U.basicOpen f)) :=
    -- On the sections over `D(f)`, `r` acts through its restriction to `D(f)`, by definition
    -- (`Scheme.Modules.basicOpen_smul_def`).
    ((ModuleCat.restrictScalars (restrictHom (U.basicOpen_le f)).hom).mapIso
      (D.sectionsEquiv (U.basicOpen f)).toModuleIso).toLinearEquiv
  have h : D.sheaf.basicOpenRestrict f =
      e.symm.toLinearMap ∘ₗ (D.res (U.basicOpen_le f)).hom ∘ₗ (D.sectionsEquiv U).toLinearMap :=
    LinearMap.ext fun s ↦ e.eq_symm_apply.2 <|
      (congrArg (D.sectionsEquiv (U.basicOpen f)) (D.sheaf.basicOpenRestrict_apply f s)).trans
        (D.sectionsEquiv_map (U.basicOpen_le f) s)
  rw [h]
  infer_instance

section Lift

variable {D} {E : X.Modules}

/-- Morphisms into the module defined by `D` are equal if they agree on the sections over the affine
opens, as maps to the modules `D.obj U`. -/
theorem hom_ext {f g : E ⟶ D.sheaf} (h : ∀ (U : X.AffineZariskiSite) (s : Γ(E, U.toOpens)),
    D.sectionsEquiv U (f.app U.toOpens s) = D.sectionsEquiv U (g.app U.toOpens s)) : f = g :=
  Modules.hom_ext_of_isAffineOpen fun U hU ↦
    ConcreteCategory.hom_ext _ _ fun s ↦ (D.sectionsEquiv ⟨U, hU⟩).injective (h ⟨U, hU⟩ s)

variable (φ : ∀ U : X.AffineZariskiSite, Γ(E, U.toOpens) →ₗ[Γ(X, U.toOpens)] D.obj U)
  (hφ : ∀ {U V : X.AffineZariskiSite} (h : V ≤ U) (s : Γ(E, U.toOpens)),
    φ V (E.presheaf.map (homOfLE (toOpens_mono h)).op s) = D.res h (φ U s))

include hφ in
/-- Maps `Γ(E, U) → D.obj U` which are compatible with restriction to basic opens are compatible
with restriction between any two affine opens. -/
private theorem sectionsEquiv_symm_map {U V : X.affineOpens} (i : V.val ⟶ U.val)
    (s : Γ(E, U.val)) :
    (D.sectionsEquiv V).symm (φ V (E.presheaf.map i.op s)) =
      D.sheaf.presheaf.map i.op ((D.sectionsEquiv U).symm (φ U s)) := by
  refine (D.sectionsEquiv V).symm_apply_eq.2 <|
    ((D.sectionsEquiv_map_eq_iff (U := U) (V := V) i.le _ _).2 fun W hWU hWV ↦ ?_).symm
  rw [LinearEquiv.apply_symm_apply, ← hφ hWU, ← hφ hWV, ← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (_ ≫ i)]

/-- The morphism `E ⟶ D.sheaf` defined by linear maps `Γ(E, U) → D.obj U` for the affine opens `U`
which are compatible with restriction to basic opens. It is the only morphism with these maps on
sections (`TauCeti.AffineModuleData.hom_ext`). -/
def lift : E ⟶ D.sheaf :=
  -- By definition, a member of `X.AffineZariskiSite` is a member of `X.affineOpens`.
  SheafOfModules.homOfIsBasis X.isBasis_range_affineOpens
    (fun U ↦ (D.sectionsEquiv U).symm.toLinearMap ∘ₗ φ U)
    (fun {_ _} i s ↦ sectionsEquiv_symm_map φ hφ i s)

/-- On sections over an affine open `U`, the morphism `lift φ hφ` is `φ U`. -/
@[simp]
theorem sectionsEquiv_lift_app (U : X.AffineZariskiSite) (s : Γ(E, U.toOpens)) :
    D.sectionsEquiv U ((lift φ hφ).app U.toOpens s) = φ U s :=
  (D.sectionsEquiv U).eq_symm_apply.1 <|
    SheafOfModules.homOfIsBasis_app (M := E) (N := D.sheaf) X.isBasis_range_affineOpens
      (fun U ↦ (D.sectionsEquiv U).symm.toLinearMap ∘ₗ φ U)
      (fun {_ _} i s ↦ sectionsEquiv_symm_map φ hφ i s) U s

end Lift

end AffineModuleData

end TauCeti
