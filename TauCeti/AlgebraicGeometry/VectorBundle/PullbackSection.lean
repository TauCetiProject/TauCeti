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
free sheaf `g^* E`. This is `AlgebraicGeometry.Scheme.Hom.pullbackSections` for the underlying
sheaf of modules, read in the finite locally free sheaf `(pullback g).obj E`.

Pullback of sections is natural in `E`, and the comparisons `𝟙^* E ≅ E` and
`f^* g^* E ≅ (f ≫ g)^* E` carry pulled-back sections to pulled-back sections. Sections which freely
generate `E` pull back to sections which freely generate `g^* E`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackId_hom_app_app_pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp_hom_app_app_pullbackSection`
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_sectionEvaluation_pullbackSection`
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y Z : Scheme.{u}}

/-- The pullback along `g : Y ⟶ X` of a global section of a finite locally free sheaf on `X`, as a
global section of the finite locally free sheaf `g^* E`. -/
def pullbackSection (g : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    Γ(((pullback g).obj E).obj, ⊤) :=
  (eqToHom (pullback_obj_obj g E).symm).app ⊤ (g.pullbackSections E.obj ⊤ s)

/-- The pullback of a section of a finite locally free sheaf is the pullback of the section of its
underlying sheaf of modules, up to the equality `pullback_obj_obj`. -/
lemma pullbackSection_def (g : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    pullbackSection g E s =
      (eqToHom (pullback_obj_obj g E).symm).app ⊤ (g.pullbackSections E.obj ⊤ s) := (rfl)

/-- Pullback of global sections is natural in the finite locally free sheaf. -/
-- The comparisons below are not simp lemmas: simp first rewrites the underlying morphism on the
-- left-hand side to a morphism of sheaves of modules, so they would never fire.
lemma pullback_map_app_pullbackSection (g : Y ⟶ X) {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F)
    (s : Γ(E.obj, ⊤)) :
    ((pullback g).map φ).hom.app ⊤ (pullbackSection g E s) =
      pullbackSection g F (φ.hom.app ⊤ s) := by
  have h : eqToHom (pullback_obj_obj g E).symm ≫ ((pullback g).map φ).hom =
      (Scheme.Modules.pullback g).map φ.hom ≫ eqToHom (pullback_obj_obj g F).symm := by simp
  exact congr(($h).app ⊤ (g.pullbackSections E.obj ⊤ s)).trans
    (congrArg ((eqToHom (pullback_obj_obj g F).symm).app ⊤)
      (g.pullbackSections_naturality E.obj ⊤ φ.hom s))

/-- The comparison `𝟙^* E ≅ E` carries the pullback of a section along the identity to that
section. -/
lemma pullbackId_hom_app_app_pullbackSection (E : FiniteLocallyFreeSheaf X) (s : Γ(E.obj, ⊤)) :
    ((pullbackId X).hom.app E).hom.app ⊤ (pullbackSection (𝟙 X) E s) = s := by
  have h : eqToHom (pullback_obj_obj (𝟙 X) E).symm ≫ ((pullbackId X).hom.app E).hom =
      (Scheme.Modules.pullbackId X).hom.app E.obj := by simp
  exact congr(($h).app ⊤ ((𝟙 X : X ⟶ X).pullbackSections E.obj ⊤ s)).trans
    (Scheme.Hom.pullbackSections_id E.obj ⊤ s)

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
  let a := (Scheme.Modules.pullbackComp f g).app E.obj
  have h' (t : Γ((Scheme.Modules.pullback (f ≫ g)).obj E.obj, ⊤)) :
      a.hom.app ⊤ (a.inv.app ⊤ t) = t := congr(($a.inv_hom_id).app ⊤ t)
  calc
    _ = (eqToHom (pullback_obj_obj f ((pullback g).obj E)).symm ≫
          ((pullbackComp f g).hom.app E).hom).app ⊤
          (((Scheme.Modules.pullback f).map (eqToHom (pullback_obj_obj g E).symm)).app ⊤
            (f.pullbackSections _ ⊤ (g.pullbackSections E.obj ⊤ s))) :=
      congrArg _ (f.pullbackSections_naturality _ ⊤ (eqToHom (pullback_obj_obj g E).symm)
        (g.pullbackSections E.obj ⊤ s)).symm
    _ = (a.hom ≫ eqToHom (pullback_obj_obj (f ≫ g) E).symm).app ⊤
          (f.pullbackSections _ ⊤ (g.pullbackSections E.obj ⊤ s)) := congr(($h).app ⊤ _)
    _ = (eqToHom (pullback_obj_obj (f ≫ g) E).symm).app ⊤
          (a.hom.app ⊤ (a.inv.app ⊤ ((f ≫ g).pullbackSections E.obj ⊤ s))) :=
      congrArg (a.hom ≫ eqToHom (pullback_obj_obj (f ≫ g) E).symm |>.app ⊤)
        (g.pullbackSections_comp E.obj ⊤ f s).symm
    _ = _ := congrArg _ (h' _)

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
