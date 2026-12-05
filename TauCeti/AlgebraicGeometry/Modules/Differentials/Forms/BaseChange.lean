/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange

/-!
# Base change of the pullback of differential forms

Let `X'` and `Y'` be the base changes of schemes `X` and `Y` over `Spec R` along a ring map
`R → S`, given as cartesian squares with projections `g_X : X' ⟶ X` and `g_Y : Y' ⟶ Y`. Let
`f : X ⟶ Y` be a morphism over `Spec R` and `f' : X' ⟶ Y'` a morphism over `Spec S` with
`g_X ≫ f = f' ≫ g_Y`, for instance the base change of `f`. Then pullback of differential
`p`-forms along `f'` is the base change of pullback along `f`: read through the identifications
`differentialFormsBaseChangeIso : g^* Ωᵖ_{X/R} ≅ Ωᵖ_{X'/S}`, the morphism
`f'^* Ωᵖ_{Y'/S} ⟶ Ωᵖ_{X'/S}` is the pullback along `g_X` of `f^* Ωᵖ_{Y/R} ⟶ Ωᵖ_{X/R}`. This is
the exterior-power version of the base-change compatibility of the cotangent map
(`TauCeti.AlgebraicGeometry.pullback_cotangentMap_comp_relativeDifferentialsPullbackHom`). On
global sections, base change of a global form commutes with pullback of forms.

For automorphisms this gives the base-change invariance of the kernel of the action on global
forms. Suppose that `R → S` is faithfully flat, for instance a field extension, that `X` is
quasi-compact and quasi-separated, and that `Ωᵖ_{X/R}` is quasi-coherent. Base change of global
`p`-forms is then injective, and its image spans the global `p`-forms on `X'` over `S`
(`AlgebraicGeometry.Scheme.Hom.span_range_pullbackSections_of_isPullback`). So an
automorphism `a'` of `X'` over `Spec S` lying over an automorphism `a` of `X` fixes every global
`p`-form exactly when `a` does. For `p = 2` on a surface this is the invariance of symplecticity
under extension of the base field.

## Main declarations

All in the namespace `TauCeti.AlgebraicGeometry`:

* `pullback_differentialFormsPullbackHom_comp_differentialFormsBaseChangeIso_hom`: pullback of
  `p`-forms commutes with base change, as morphisms of sheaves;
* `differentialFormsPullback_differentialFormsBaseChangeIso_hom_app`: the same on global
  `p`-forms;
* `mem_ker_differentialFormsRepresentation_iff_of_isPullback`: an
  automorphism acts trivially on global `p`-forms exactly when its base change along a faithfully
  flat ring map does.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Chapter 15, Definition 1.1 and Remark 1.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH) (flat base change).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Sheaf

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
  {f : X ⟶ Y} {f' : X' ⟶ Y'} [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of S))]
  {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}

open Scheme.Modules in
/-- `pullback_differentialFormsPullbackHom_comp_differentialFormsBaseChangeIso_hom`, with the
sheaves of differential forms replaced by arbitrary sheaves equal to the exterior powers. -/
private lemma pullback_exteriorPower_comp_aux (w : g_X ≫ f = f' ≫ g_Y)
    (C_X : CommSq g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (C_Y : CommSq g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (p : ℕ)
    {DX : X.Modules} {DY : Y.Modules} {DX' : X'.Modules} {DY' : Y'.Modules}
    (hX : DX = (SheafOfModules.exteriorPower X.sheaf p).obj (X.relativeDifferentials R))
    (hY : DY = (SheafOfModules.exteriorPower Y.sheaf p).obj (Y.relativeDifferentials R))
    (hX' : DX' = (SheafOfModules.exteriorPower X'.sheaf p).obj (X'.relativeDifferentials S))
    (hY' : DY' = (SheafOfModules.exteriorPower Y'.sheaf p).obj (Y'.relativeDifferentials S)) :
    (pullback g_X).map ((pullback f).map (eqToHom hY) ≫
        (pullbackExteriorPowerComparison f p).app (Y.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R f) ≫ eqToHom hX.symm) ≫
      ((pullback g_X).map (eqToHom hX) ≫
        (pullbackExteriorPowerComparison g_X p).app (X.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map (relativeDifferentialsPullbackHom C_X) ≫
        eqToHom hX'.symm) =
    (pullbackComp g_X f).hom.app DY ≫ (pullbackCongr w).hom.app DY ≫
      (pullbackComp f' g_Y).inv.app DY ≫
      (pullback f').map ((pullback g_Y).map (eqToHom hY) ≫
        (pullbackExteriorPowerComparison g_Y p).app (Y.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower Y'.sheaf p).map (relativeDifferentialsPullbackHom C_Y) ≫
        eqToHom hY'.symm) ≫
      ((pullback f').map (eqToHom hY') ≫
        (pullbackExteriorPowerComparison f' p).app (Y'.relativeDifferentials S) ≫
        (SheafOfModules.exteriorPower X'.sheaf p).map (cotangentMap S f') ≫ eqToHom hX'.symm) := by
  -- As in `pullbackExteriorPowerComparison_comp_comm`, name the functors and comparison maps.
  let WX : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf p
  let WY : Y.Modules ⥤ Y.Modules := SheafOfModules.exteriorPower Y.sheaf p
  let WY' : Y'.Modules ⥤ Y'.Modules := SheafOfModules.exteriorPower Y'.sheaf p
  let W : X'.Modules ⥤ X'.Modules := SheafOfModules.exteriorPower X'.sheaf p
  let ΩX : X.Modules := X.relativeDifferentials R
  let ΩY : Y.Modules := Y.relativeDifferentials R
  let ΩY' : Y'.Modules := Y'.relativeDifferentials S
  let cf : (pullback f).obj (WY.obj ΩY) ⟶ WX.obj ((pullback f).obj ΩY) :=
    (pullbackExteriorPowerComparison f p).app ΩY
  let cgX : (pullback g_X).obj (WX.obj ΩX) ⟶ W.obj ((pullback g_X).obj ΩX) :=
    (pullbackExteriorPowerComparison g_X p).app ΩX
  let cgY : (pullback g_Y).obj (WY.obj ΩY) ⟶ WY'.obj ((pullback g_Y).obj ΩY) :=
    (pullbackExteriorPowerComparison g_Y p).app ΩY
  let cf' : (pullback f').obj (WY'.obj ΩY') ⟶ W.obj ((pullback f').obj ΩY') :=
    (pullbackExteriorPowerComparison f' p).app ΩY'
  -- After `subst`, the `eqToHom`s are identities; restate the goal with the named maps, whose
  -- composites are taken in the categories of modules on schemes.
  subst hX hY hX' hY'
  change (pullback g_X).map ((pullback f).map (𝟙 _) ≫ cf ≫ WX.map (cotangentMap R f) ≫ 𝟙 _) ≫
      ((pullback g_X).map (𝟙 _) ≫ cgX ≫ W.map (relativeDifferentialsPullbackHom C_X) ≫ 𝟙 _) =
    (pullbackComp g_X f).hom.app (WY.obj ΩY) ≫ (pullbackCongr w).hom.app (WY.obj ΩY) ≫
      (pullbackComp f' g_Y).inv.app (WY.obj ΩY) ≫
      (pullback f').map ((pullback g_Y).map (𝟙 _) ≫ cgY ≫
        WY'.map (relativeDifferentialsPullbackHom C_Y) ≫ 𝟙 _) ≫
      ((pullback f').map (𝟙 _) ≫ cf' ≫ W.map (cotangentMap S f') ≫ 𝟙 _)
  rw [(pullback f).map_id, (pullback g_X).map_id, (pullback g_Y).map_id, (pullback f').map_id]
  simp only [Category.id_comp, Category.comp_id]
  have N1 : (pullback g_X).map (WX.map (cotangentMap R f)) ≫ cgX =
      (pullbackExteriorPowerComparison g_X p).app ((pullback f).obj ΩY) ≫
        W.map ((pullback g_X).map (cotangentMap R f)) :=
    (pullbackExteriorPowerComparison g_X p).naturality (cotangentMap R f)
  have N2 : (pullback f').map (WY'.map (relativeDifferentialsPullbackHom C_Y)) ≫ cf' =
      (pullbackExteriorPowerComparison f' p).app ((pullback g_Y).obj ΩY) ≫
        W.map ((pullback f').map (relativeDifferentialsPullbackHom C_Y)) :=
    (pullbackExteriorPowerComparison f' p).naturality (relativeDifferentialsPullbackHom C_Y)
  -- Pass the cotangent map of `f` across the comparison along `g_X`, apply the naturality of the
  -- cotangent map under base change, and pass the comparisons across the square.
  rw [Functor.map_comp, Category.assoc, reassoc_of% N1, ← W.map_comp,
    pullback_cotangentMap_comp_relativeDifferentialsPullbackHom w C_X C_Y]
  have hc : (pullback g_X).map cf ≫
        (pullbackExteriorPowerComparison g_X p).app ((pullback f).obj ΩY) ≫
        W.map ((pullbackComp g_X f).hom.app ΩY) ≫ W.map ((pullbackCongr w).hom.app ΩY) ≫
        W.map ((pullbackComp f' g_Y).inv.app ΩY) =
      (pullbackComp g_X f).hom.app (WY.obj ΩY) ≫ (pullbackCongr w).hom.app (WY.obj ΩY) ≫
        (pullbackComp f' g_Y).inv.app (WY.obj ΩY) ≫ (pullback f').map cgY ≫
        (pullbackExteriorPowerComparison f' p).app ((pullback g_Y).obj ΩY) :=
    pullbackExteriorPowerComparison_comp_comm w p ΩY
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hc, ← reassoc_of% N2]

/-- **Pullback of differential forms commutes with base change.** For a morphism `f : X ⟶ Y`
over `Spec R`, a morphism `f' : X' ⟶ Y'` over `Spec S` and base changes `g_X : X' ⟶ X`,
`g_Y : Y' ⟶ Y` along `Spec S ⟶ Spec R` with `g_X ≫ f = f' ≫ g_Y`, the pullback of `p`-forms
along `f'` is the base change of the pullback of `p`-forms along `f`, under the identifications
`differentialFormsBaseChangeIso`. -/
@[reassoc]
theorem pullback_differentialFormsPullbackHom_comp_differentialFormsBaseChangeIso_hom
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) (p : ℕ) :
    (Scheme.Modules.pullback g_X).map (differentialFormsPullbackHom R f p) ≫
        (differentialFormsBaseChangeIso H_X p).hom =
      (Scheme.Modules.pullbackComp g_X f).hom.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (Scheme.Modules.pullbackCongr w).hom.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (Scheme.Modules.pullbackComp f' g_Y).inv.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (Scheme.Modules.pullback f').map (differentialFormsBaseChangeIso H_Y p).hom ≫
        differentialFormsPullbackHom S f' p := by
  rw [differentialFormsPullbackHom_def, differentialFormsPullbackHom_def,
    differentialFormsBaseChangeIso_hom, differentialFormsBaseChangeIso_hom]
  exact pullback_exteriorPower_comp_aux w H_X.toCommSq H_Y.toCommSq p
    (differentialForms_def R X p) (differentialForms_def R Y p) (differentialForms_def S X' p)
    (differentialForms_def S Y' p)

end Sheaf

section GlobalSections

open Scheme.Modules

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
  {f : X ⟶ Y} {f' : X' ⟶ Y'} [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of S))]
  {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}

/-- **Pullback of global differential forms commutes with base change.** In the situation of
`pullback_differentialFormsPullbackHom_comp_differentialFormsBaseChangeIso_hom`, base change of a
global `p`-form on `Y` to `Y'` followed by pullback along `f'` is pullback along `f` followed by
base change to `X'`. -/
theorem differentialFormsPullback_differentialFormsBaseChangeIso_hom_app
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) (p : ℕ) (s : Γ(differentialForms R (Y ↘ Spec (.of R)) p, ⊤)) :
    differentialFormsPullback S f' p ((differentialFormsBaseChangeIso H_Y p).hom.app ⊤
        (g_Y.pullbackSections _ ⊤ s)) =
      (differentialFormsBaseChangeIso H_X p).hom.app ⊤
        (g_X.pullbackSections _ ⊤ (differentialFormsPullback R f p s)) := by
  have key : (pullbackComp g_X f).inv.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (pullback g_X).map (differentialFormsPullbackHom R f p) ≫
        (differentialFormsBaseChangeIso H_X p).hom =
      (pullbackCongr w).hom.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (pullbackComp f' g_Y).inv.app (differentialForms R (Y ↘ Spec (.of R)) p) ≫
        (pullback f').map (differentialFormsBaseChangeIso H_Y p).hom ≫
        differentialFormsPullbackHom S f' p := by
    rw [pullback_differentialFormsPullbackHom_comp_differentialFormsBaseChangeIso_hom H_X H_Y w p,
      Iso.inv_hom_id_app_assoc]
  -- Pullback along `w` carries the pullback of `s` along `g_X ≫ f` to that along `f' ≫ g_Y`.
  have hs₀ : ((pullbackCongr w).hom.app (differentialForms R (Y ↘ Spec (.of R)) p)).app ⊤
      ((g_X ≫ f).pullbackSections _ ⊤ s) = (f' ≫ g_Y).pullbackSections _ ⊤ s := by
    simpa using Scheme.Hom.pullbackSectionsLE_congr (g_X ≫ f) _ ⊤ ⊤ le_top w s
  -- The same, evaluated on `(g_X ≫ f) ⁻¹ᵁ ⊤`, which is `⊤` by `rfl` (`Scheme.Hom.preimage_top`).
  have hs : ((pullbackCongr w).hom.app (differentialForms R (Y ↘ Spec (.of R)) p)).app
      ((g_X ≫ f) ⁻¹ᵁ ⊤) ((g_X ≫ f).pullbackSections _ ⊤ s) =
      (f' ≫ g_Y).pullbackSections _ ⊤ s := hs₀
  rw [differentialFormsPullback_apply, differentialFormsPullback_apply]
  refine ((pullbackComp_inv_comp_app_pullbackSections f' g_Y _ _ ⊤ s).symm.trans ?_).trans
    (pullbackComp_inv_comp_app_pullbackSections g_X f _ _ ⊤ s)
  rw [key]
  conv_rhs => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hs]
  -- The two sides are evaluated on `(f' ≫ g_Y) ⁻¹ᵁ ⊤` and `(g_X ≫ f) ⁻¹ᵁ ⊤`, both equal to `⊤`
  -- by `rfl` (`Scheme.Hom.preimage_top`).
  rfl

end GlobalSections

section Automorphisms

open Scheme.Modules

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X X' : Scheme.{u}}
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))] {g : X' ⟶ X}

/-- **Automorphisms acting trivially on global forms, under faithfully flat base change.** Let
`X'` be the base change of a quasi-compact quasi-separated scheme `X` over `Spec R` along a
faithfully flat ring map `R → S`, for instance a field extension, with projection `g : X' ⟶ X`,
and suppose that `Ωᵖ_{X/R}` is quasi-coherent. If an automorphism `a'` of `X'` over `Spec S`
lies over an automorphism `a` of `X` over `Spec R`, then the pullback along `a'` fixes every
global `p`-form on `X'` exactly when the pullback along `a` fixes every global `p`-form on `X`. -/
theorem mem_ker_differentialFormsRepresentation_iff_of_isPullback [Module.FaithfullyFlat R S]
    [CompactSpace X] [QuasiSeparatedSpace X] {p : ℕ}
    [(differentialForms R (X ↘ Spec (.of R)) p).IsQuasicoherent]
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : Aut (Over.mk (X ↘ Spec (.of R)))} {a' : Aut (Over.mk (X' ↘ Spec (.of S)))}
    (w : g ≫ a.asIso.hom.left = a'.asIso.hom.left ≫ g) :
    a' ∈ (differentialFormsRepresentation S X' p).ker ↔
      a ∈ (differentialFormsRepresentation R X p).ker := by
  rw [mem_ker_differentialFormsRepresentation_iff, mem_ker_differentialFormsRepresentation_iff]
  -- Base change of global forms, `σ ↦ (g^* σ)` read in `Ωᵖ_{X'/S}`.
  let e := differentialFormsBaseChangeIso H p
  have nat (σ : Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤)) :
      differentialFormsPullback S a'.asIso.hom.left p (e.hom.app ⊤ (g.pullbackSections _ ⊤ σ)) =
        e.hom.app ⊤ (g.pullbackSections _ ⊤ (differentialFormsPullback R a.asIso.hom.left p σ)) :=
    differentialFormsPullback_differentialFormsBaseChangeIso_hom_app H H w p σ
  have he : Function.Bijective (e.hom.app ⊤) := ConcreteCategory.bijective_of_isIso _
  constructor
  · intro h σ
    exact g.pullbackSections_injective_of_isPullback _ H isCompact_univ isQuasiSeparated_univ
      (he.injective ((nat σ).symm.trans (h _)))
  · intro h y
    obtain ⟨z, rfl⟩ := he.surjective y
    have hz : z ∈ Submodule.span S (@Set.range
        Γ((pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p), ⊤) _
        (g.pullbackSections (differentialForms R (X ↘ Spec (.of R)) p) ⊤)) := by
      let : Algebra S Γ(X', g ⁻¹ᵁ ⊤) :=
        ((X'.baseRingToStructurePresheaf S).app (.op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
      -- Global sections are the sections over `g ⁻¹ᵁ ⊤ = ⊤` (`Scheme.Hom.preimage_top`, which
      -- holds by `rfl`), where the base ring acts through the structure presheaf.
      let : Module S Γ((pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p), g ⁻¹ᵁ ⊤) :=
        inferInstanceAs
          (Module S Γ((pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p), ⊤))
      have : IsScalarTower S Γ(X', g ⁻¹ᵁ ⊤)
          Γ((pullback g).obj (differentialForms R (X ↘ Spec (.of R)) p), g ⁻¹ᵁ ⊤) :=
        .of_algebraMap_smul fun c z ↦
          (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S X' _ c z).symm
      exact (g.span_range_pullbackSections_of_isPullback
        (differentialForms R (X ↘ Spec (.of R)) p) H (U := ⊤) isCompact_univ
        isQuasiSeparated_univ).ge Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨σ, rfl⟩ := hz
      exact (nat σ).trans (congrArg _ (congrArg _ (h σ)))
    | zero => rw [map_zero, map_zero]
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul c z _ hc =>
      -- Morphisms of sheaves of modules are linear over global functions, hence over `S`.
      have hl : e.hom.app ⊤ (c • z) = c • e.hom.app ⊤ z :=
        Scheme.Modules.Hom.app_smul e.hom (baseRingToGlobalSections S X' c) z
      rw [hl, _root_.map_smul, hc]

end Automorphisms

end

end TauCeti.AlgebraicGeometry
