/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Pullback.SectionEvaluation

/-!
# Pullback of global sections of finite locally free sheaves

For a morphism of schemes `g : Y ⟶ X` and a finite locally free sheaf `E` on `X`, a global
section `s` of `E` pulls back to a global section `pullbackSection g E s` of the finite locally
free sheaf `g^* E`, semilinearly over the pullback of functions. This is `AlgebraicGeometry.Scheme.Hom.pullbackSections` for the underlying
sheaf of modules, read in the finite locally free sheaf `(pullback g).obj E`.

Pullback of sections is natural in `E`, and the comparisons `𝟙^* E ≅ E` and
`f^* g^* E ≅ (f ≫ g)^* E` carry pulled-back sections to pulled-back sections. Sections which freely
generate `E` pull back to sections which freely generate `g^* E`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackId_hom_app_app_pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_hom_app_app_pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_sectionEvaluation`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_sectionEvaluation_pullbackSection`
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- The pullback along `g : Y ⟶ X` of global sections of a finite locally free sheaf `E` on `X`, as
global sections of the finite locally free sheaf `g^* E`. It is semilinear over the pullback
`Γ(X, ⊤) → Γ(Y, ⊤)` of functions. -/
def pullbackSection (g : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    Γ(E.obj, ⊤) →ₛₗ[g.appTop.hom] Γ(((pullback g).obj E).obj, ⊤) :=
  -- The open `g ⁻¹ᵁ ⊤` is `⊤` by definition, and `g.appTop` is `g.app ⊤`.
  LinearMap.comp (σ₁₂ := g.appTop.hom) (M₂ := Γ((Scheme.Modules.pullback g).obj E.obj, ⊤))
    ((Scheme.Modules.sectionsFunctor ⊤).map (eqToHom (pullback_obj_obj g E).symm)).hom
    (g.pullbackSections E.obj ⊤)

/-- The pullback of a section of a finite locally free sheaf is the pullback of the section of its
underlying sheaf of modules, up to the equality `pullback_obj_obj`. -/
lemma pullbackSection_def (g : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    pullbackSection g E s =
      (eqToHom (pullback_obj_obj g E).symm).app ⊤ (g.pullbackSections E.obj ⊤ s) := (rfl)

/-!
The opens `g ⁻¹ᵁ ⊤` and `⊤` agree by definition, but not syntactically, so `rw` cannot use the lemmas
on `Scheme.Hom.pullbackSections` for sections over `⊤`. Below they enter as terms.
-/

/-- A composite of morphisms of sheaves of modules acts on sections by applying its factors in
turn. -/
private lemma comp_app_apply {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) {U : X.Opens}
    (s : Γ(M, U)) : (φ ≫ ψ).app U s = ψ.app U (φ.app U s) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

/-- Pullback of global sections is natural in the finite locally free sheaf. -/
-- The comparisons below are not simp lemmas: simp first rewrites the underlying morphism on the
-- left-hand side to a morphism of sheaves of modules, so they would never fire.
lemma pullback_map_app_pullbackSection (g : Y ⟶ X) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F)
    (s : Γ(E.obj, ⊤)) :
    ((pullback g).map φ).hom.app ⊤ (pullbackSection g E s) =
      pullbackSection g F (φ.hom.app ⊤ s) := by
  have h : eqToHom (pullback_obj_obj g E).symm ≫ ((pullback g).map φ).hom =
      (Scheme.Modules.pullback g).map φ.hom ≫ eqToHom (pullback_obj_obj g F).symm := by simp
  rw [pullbackSection_def, pullbackSection_def]
  refine (comp_app_apply _ _ _).symm.trans ?_
  rw [h]
  exact (comp_app_apply _ _ _).trans
    (congrArg _ (g.pullbackSections_naturality E.obj ⊤ φ.hom s))

/-- The comparison `𝟙^* E ≅ E` carries the pullback of a section along the identity to that
section. -/
lemma pullbackId_hom_app_app_pullbackSection (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    ((pullbackId X).hom.app E).hom.app ⊤ (pullbackSection (𝟙 X) E s) = s := by
  have h : eqToHom (pullback_obj_obj (𝟙 X) E).symm ≫ ((pullbackId X).hom.app E).hom =
      (Scheme.Modules.pullbackId X).hom.app E.obj := by simp
  rw [pullbackSection_def]
  refine (comp_app_apply _ _ _).symm.trans ?_
  rw [h]
  exact Scheme.Hom.pullbackSections_id E.obj ⊤ s

/-- The comparison `f^* g^* E ≅ (f ≫ g)^* E` carries the iterated pullback of a section to its
pullback along the composite. -/
lemma pullbackComp_hom_app_app_pullbackSection (f : Z ⟶ Y) (g : Y ⟶ X)
    (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    ((pullbackComp f g).hom.app E).hom.app ⊤
        (pullbackSection f ((pullback g).obj E) (pullbackSection g E s)) =
      pullbackSection (f ≫ g) E s := by
  have h : (Scheme.Modules.pullback f).map (eqToHom (pullback_obj_obj g E).symm) ≫
      eqToHom (pullback_obj_obj f ((pullback g).obj E)).symm ≫
        ((pullbackComp f g).hom.app E).hom =
      (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm := by
    simp [eqToHom_map]
  -- The pullback along `f` of the transported section is the transport of the pullback.
  have hf : f.pullbackSections _ ⊤ (pullbackSection g E s) =
      ((Scheme.Modules.pullback f).map (eqToHom (pullback_obj_obj g E).symm)).app ⊤
        (f.pullbackSections _ ⊤ (g.pullbackSections E.obj ⊤ s)) := by
    rw [pullbackSection_def]
    exact (f.pullbackSections_naturality _ ⊤ _ _).symm
  -- The comparison of the pullbacks of modules carries the iterated pullback to the pullback.
  have hc : ((Scheme.Modules.pullbackComp f g).hom.app E.obj).app ⊤
      (f.pullbackSections _ ⊤ (g.pullbackSections E.obj ⊤ s)) =
        (f ≫ g).pullbackSections E.obj ⊤ s := by
    refine (congrArg _ (g.pullbackSections_comp E.obj ⊤ f s).symm).trans ?_
    refine (comp_app_apply _ _ _).symm.trans ?_
    rw [Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app]
    exact ConcreteCategory.id_apply _
  rw [pullbackSection_def f, pullbackSection_def (f ≫ g), hf]
  refine (comp_app_apply _ _ _).symm.trans ((comp_app_apply _ _ _).symm.trans ?_)
  rw [h]
  exact (comp_app_apply _ _ _).trans (congrArg _ hc)

/-- The pullback along `g` of the evaluation of a family `s` of global sections of `E` is the
evaluation of the family of pulled-back sections of `g^* E`, under `g^* 𝒪_X^{(ι)} ≅ 𝒪_Y^{(ι)}`. -/
theorem pullback_map_sectionEvaluation (g : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) {ι : Type u}
    (s : ι → Γ(E.obj, ⊤)) :
    (Scheme.Modules.pullback g).map (E.obj.sectionEvaluation s) ≫
        eqToHom (pullback_obj_obj g E).symm =
      (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom ι).hom ≫
        ((pullback g).obj E).obj.sectionEvaluation fun i ↦ pullbackSection g E (s i) := by
  have h := Scheme.Modules.sectionEvaluation_comp _ (fun i ↦ g.pullbackSections E.obj ⊤ (s i))
    (eqToHom (pullback_obj_obj g E).symm)
  simp only [pullbackSection_def]
  rw [Scheme.Modules.pullback_map_sectionEvaluation]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- If a family of global sections freely generates `E`, that is if its evaluation
`𝒪_X^{(ι)} ⟶ E` is an isomorphism, then the pulled-back sections freely generate `g^* E`. -/
theorem isIso_sectionEvaluation_pullbackSection (g : Y ⟶ X) {E : FiniteLocallyFreeSheaf X}
    {ι : Type u} {s : ι → Γ(E.obj, ⊤)} (hs : IsIso (E.obj.sectionEvaluation s)) :
    IsIso (((pullback g).obj E).obj.sectionEvaluation fun i ↦ pullbackSection g E (s i)) := by
  have h := Scheme.Modules.isIso_sectionEvaluation_pullbackSections g hs
  have h' : IsIso (eqToHom (pullback_obj_obj g E).symm) := inferInstance
  simp only [pullbackSection_def]
  rw [← Scheme.Modules.sectionEvaluation_comp _ (fun i ↦ g.pullbackSections E.obj ⊤ (s i))
    (eqToHom (pullback_obj_obj g E).symm)]
  exact IsIso.comp_isIso' h h'

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
