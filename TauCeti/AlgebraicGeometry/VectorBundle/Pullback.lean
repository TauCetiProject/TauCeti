/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Pullback comparisons and dense-open faithfulness for finite locally free sheaves

This file supplements `TauCeti.AlgebraicGeometry.VectorBundle.Functoriality` with additional
properties of pullback on `FiniteLocallyFreeSheaf`:

* congruence along equal morphisms `pullbackCongr`, square comparisons `pullbackCompIsoOfCommSq`,
  and section-projection comparisons `pullbackCompIsoId`;
* additivity `pullbackAdditive` on `FiniteLocallyFreeSheaf.pullback f`;
* faithfulness of restriction (`AlgebraicGeometry.Scheme.Modules.hom_eq_of_restrictFunctor_map_eq`)
  and pullback (`FiniteLocallyFreeSheaf.pullback_faithful_of_isSchemeTheoreticallyDominant`) into a
  finite locally free sheaf along a quasi-compact, scheme-theoretically dominant open immersion.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

variable {X Y Z W : Scheme.{u}}

/-- Pulling back finite locally free sheaves along equal morphisms gives naturally isomorphic
functors. -/
def pullbackCongr {f g : X ⟶ Y} (h : f = g) : pullback f ≅ pullback g :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk _
      (eqToIso (pullback_obj_obj f E) ≪≫ (Scheme.Modules.pullbackCongr h).app E.obj ≪≫
        eqToIso (pullback_obj_obj g E).symm)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom, ObjectProperty.isoMk_hom,
      Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [(Scheme.Modules.pullbackCongr h).hom.naturality_assoc φ.hom])

/-- On underlying modules, the forward component of `pullbackCongr` is Mathlib's module
congruence comparison. -/
@[simp]
lemma pullbackCongr_hom_app_hom {f g : X ⟶ Y} (h : f = g) (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackCongr h).hom.app E).hom =
      eqToHom (pullback_obj_obj f E) ≫ (Scheme.Modules.pullbackCongr h).hom.app E.obj ≫
        eqToHom (pullback_obj_obj g E).symm :=
  (rfl)

/-- On underlying modules, the inverse component of `pullbackCongr` is the inverse of Mathlib's
module congruence comparison. -/
@[simp]
lemma pullbackCongr_inv_app_hom {f g : X ⟶ Y} (h : f = g) (E : FiniteLocallyFreeSheaf Y) :
    ((pullbackCongr h).inv.app E).hom =
      eqToHom (pullback_obj_obj g E) ≫ (Scheme.Modules.pullbackCongr h).inv.app E.obj ≫
        eqToHom (pullback_obj_obj f E).symm :=
  (rfl)

/-- Congruence along a reflexive equality is the identity natural isomorphism. -/
@[simp]
lemma pullbackCongr_refl (f : X ⟶ Y) : pullbackCongr (rfl : f = f) = Iso.refl (pullback f) := by
  refine Iso.ext (NatTrans.ext (funext fun E ↦ ?_))
  apply ObjectProperty.hom_ext
  simp [Scheme.Modules.pullbackCongr]

/-- The comparison `t^* r^* ≅ l^* b^*` of composite pullbacks around a commutative square
`t ≫ r = l ≫ b` of schemes, on finite locally free sheaves. -/
def pullbackCompIsoOfCommSq {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : pullback r ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  pullbackComp t r ≪≫ pullbackCongr sq.w ≪≫ (pullbackComp l b).symm

@[simp]
lemma pullbackCompIsoOfCommSq_hom_app {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfCommSq sq).hom.app E =
      (pullbackComp t r).hom.app E ≫ (pullbackCongr sq.w).hom.app E ≫
        (pullbackComp l b).inv.app E :=
  (rfl)

@[simp]
lemma pullbackCompIsoOfCommSq_inv_app {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfCommSq sq).inv.app E =
      (pullbackComp l b).hom.app E ≫ (pullbackCongr sq.w).inv.app E ≫
        (pullbackComp t r).inv.app E :=
  (rfl)

/-- For a section `f` of `g`, i.e. `f ≫ g = 𝟙 X`, pulling back along `g` and then along `f` is
naturally isomorphic to the identity functor on `FiniteLocallyFreeSheaf X`. -/
def pullbackCompIsoId {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    pullback g ⋙ pullback f ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  pullbackComp f g ≪≫ pullbackCongr h ≪≫ pullbackId X

@[simp]
lemma pullbackCompIsoId_hom_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackCompIsoId h).hom.app E =
      (pullbackComp f g).hom.app E ≫ (pullbackCongr h).hom.app E ≫
        (pullbackId X).hom.app E :=
  (rfl)

@[simp]
lemma pullbackCompIsoId_inv_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    (pullbackCompIsoId h).inv.app E =
      (pullbackId X).inv.app E ≫ (pullbackCongr h).inv.app E ≫
        (pullbackComp f g).inv.app E :=
  (rfl)

/-- Pullback of finite locally free sheaves is an additive functor. -/
instance pullbackAdditive (f : X ⟶ Y) : (pullback f).Additive where
  map_add {_ _ g h} := ObjectProperty.hom_ext _ (by
    have hg : (g + h).hom = g.hom + h.hom := rfl
    have hr : ((pullback f).map g + (pullback f).map h).hom =
        ((pullback f).map g).hom + ((pullback f).map h).hom := rfl
    simp only [pullback_map_hom, hg, hr, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add])

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Morphisms from an `𝒪_X`-module into the structure sheaf are uniquely determined by their
restriction to a quasi-compact, scheme-theoretically dominant open immersion. -/
theorem hom_eq_of_restrictFunctor_map_eq_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M : X.Modules} {ψ₁ ψ₂ : M ⟶ unit X}
    (h : (restrictFunctor j).map ψ₁ = (restrictFunctor j).map ψ₂) : ψ₁ = ψ₂ := by
  refine hom_ext _ _ fun V ↦ ?_
  ext m
  let i : j ''ᵁ (j ⁻¹ᵁ V) ⟶ V := homOfLE (j.image_preimage_le V)
  let s₁ : Γ(X, V) := ψ₁.app V m
  let s₂ : Γ(X, V) := ψ₂.app V m
  -- Restate the goal on `Γ(X, V)` so `j.app_injective V` applies without unfolding `unit X`.
  change s₁ = s₂
  refine j.app_injective V ?_
  have hjapp (s : Γ(X, V)) : j.app V s = (j.appIso (j ⁻¹ᵁ V)).hom (X.presheaf.map i.op s) := by
    have h1 := (Iso.comp_inv_eq _).mp (j.app_appIso_inv V)
    exact ConcreteCategory.congr_hom h1 s
  rw [hjapp s₁, hjapp s₂]
  congr 1
  have him : ψ₁.app (j ''ᵁ (j ⁻¹ᵁ V)) = ψ₂.app (j ''ᵁ (j ⁻¹ᵁ V)) := by
    have h₁ := restrictFunctor_map_app_restrictAppIso_hom j ψ₁ (j ⁻¹ᵁ V)
    have h₂ := restrictFunctor_map_app_restrictAppIso_hom j ψ₂ (j ⁻¹ᵁ V)
    rw [h] at h₁
    exact (cancel_epi (M.restrictAppIso j (j ⁻¹ᵁ V)).hom).mp (h₁.symm.trans h₂)
  have hnat₁ := ψ₁.mapPresheaf.naturality_apply i.op m
  have hnat₂ := ψ₂.mapPresheaf.naturality_apply i.op m
  simp only [mapPresheaf_app] at hnat₁ hnat₂
  exact hnat₁.symm.trans ((ConcreteCategory.congr_hom him _).trans hnat₂)

/-- Morphisms into a finite free `𝒪_X`-module are uniquely determined by their restriction to a
quasi-compact, scheme-theoretically dominant open immersion. -/
private theorem hom_eq_of_restrictFunctor_map_eq_free {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {I : Type u} [Finite I] {M : X.Modules}
    {φ₁ φ₂ : M ⟶ (FiniteLocallyFreeSheaf.free X I).obj}
    (h : (restrictFunctor j).map φ₁ = (restrictFunctor j).map φ₂) : φ₁ = φ₂ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let F : X.Modules := (FiniteLocallyFreeSheaf.free X I).obj
  let ιk (k : I) : unit X ⟶ F := SheafOfModules.ιFree k
  let p : I → (F ⟶ unit X) :=
    fun k ↦ Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I)
      (fun l ↦ if l = k then 𝟙 _ else 0)
  have htot : ∑ k : I, p k ≫ ιk k = 𝟙 F := by
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun l ↦ ?_
    have hp (k : I) : ιk l ≫ p k = if l = k then 𝟙 _ else 0 :=
      Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ l
    -- `isColimitFreeCofan`'s injections are `ιFree`, but its cone point is only defeq to `F`.
    change ιk l ≫ (∑ k : I, p k ≫ ιk k) = ιk l ≫ 𝟙 F
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single l]
    · rw [← Category.assoc, hp]
      simp
    · intro k _ hk
      rw [← Category.assoc, hp]
      simp [Ne.symm hk]
    · exact fun hl ↦ (hl (Finset.mem_univ l)).elim
  have hcomp (k : I) : φ₁ ≫ p k = φ₂ ≫ p k := by
    refine hom_eq_of_restrictFunctor_map_eq_unit j ?_
    simp only [Functor.map_comp, h]
  calc
    φ₁ = φ₁ ≫ ∑ k : I, p k ≫ ιk k := by rw [htot, Category.comp_id]
    _ = ∑ k : I, (φ₁ ≫ p k) ≫ ιk k := by simp only [Preadditive.comp_sum, Category.assoc]
    _ = ∑ k : I, (φ₂ ≫ p k) ≫ ιk k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hcomp k]
    _ = φ₂ := by
      simp_rw [Category.assoc]
      rw [← Preadditive.comp_sum, htot, Category.comp_id]

/-- Morphisms into a finite locally free `𝒪_X`-module are uniquely determined by their restriction
along a quasi-compact, scheme-theoretically dominant open immersion. -/
theorem hom_eq_of_restrictFunctor_map_eq {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    {M N : X.Modules} (hN : isFiniteLocallyFree X N) {φ₁ φ₂ : M ⟶ N}
    (h : (restrictFunctor j).map φ₁ = (restrictFunctor j).map φ₂) : φ₁ = φ₂ := by
  obtain ⟨𝒰, h𝒰⟩ := (isFiniteLocallyFree_iff_exists_openCover N).mp hN
  refine hom_ext_of_iSup_eq_top (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange fun i ↦ ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := h𝒰 i
  let W := (𝒰.f i).opensRange
  let jW : (j ⁻¹ᵁ W).toScheme ⟶ W.toScheme := j ∣_ W
  have H := (isPullback_morphismRestrict j W).flip
  have : IsOpenImmersion jW := MorphismProperty.of_isPullback H inferInstance
  have : QuasiCompact jW := MorphismProperty.of_isPullback H inferInstance
  have : IsSchemeTheoreticallyDominant jW := IsSchemeTheoreticallyDominant.of_isPullback H
  let isoN : (restrictFunctor W.ι).obj N ≅ (FiniteLocallyFreeSheaf.free W.toScheme I).obj :=
    (restrictFunctorIsoPullback W.ι).app N ≪≫
      (pullbackCongr (𝒰.f i).isoOpensRange_inv_comp.symm).app N ≪≫
      (pullbackComp (𝒰.f i).isoOpensRange.inv (𝒰.f i)).symm.app N ≪≫
      (pullback (𝒰.f i).isoOpensRange.inv).mapIso e ≪≫
      (restrictFunctorIsoPullback (𝒰.f i).isoOpensRange.inv).symm.app _ ≪≫
      restrictFreeIso (𝒰.f i).isoOpensRange.inv I ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj W.toScheme I).symm
  have hres : (restrictFunctor jW).map ((restrictFunctor W.ι).map φ₁ ≫ isoN.hom) =
      (restrictFunctor jW).map ((restrictFunctor W.ι).map φ₂ ≫ isoN.hom) := by
    simp only [Functor.map_comp]
    congr 1
    have hcomp := (restrictFunctorComp jW W.ι).symm ≪≫
      restrictFunctorCongr (morphismRestrict_ι j W) ≪≫ restrictFunctorComp (j ⁻¹ᵁ W).ι j
    rw [← cancel_mono (hcomp.hom.app N)]
    have hnat₁ := hcomp.hom.naturality φ₁
    have hnat₂ := hcomp.hom.naturality φ₂
    simp only [Functor.comp_map] at hnat₁ hnat₂
    rw [hnat₁, hnat₂, h]
  exact (cancel_mono isoN.hom).mp (hom_eq_of_restrictFunctor_map_eq_free jW hres)

end

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

/-- Pullback of finite locally free sheaves along a quasi-compact, scheme-theoretically dominant
open immersion is faithful. -/
theorem pullback_faithful_of_isSchemeTheoreticallyDominant {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    (pullback j).Faithful where
  map_injective {E F} φ₁ φ₂ h := by
    apply ObjectProperty.hom_ext
    refine Scheme.Modules.hom_eq_of_restrictFunctor_map_eq j F.property ?_
    have hnat₁ := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality φ₁.hom
    have hnat₂ := (Scheme.Modules.restrictFunctorIsoPullback j).hom.naturality φ₂.hom
    rw [← cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F.obj), hnat₁, hnat₂]
    have h' : (Scheme.Modules.pullback j).map φ₁.hom = (Scheme.Modules.pullback j).map φ₂.hom := by
      have hh := congrArg (fun x : (pullback j).obj E ⟶ (pullback j).obj F ↦ x.hom) h
      simpa only [pullback_map_hom, cancel_epi, cancel_mono] using hh
    rw [h']

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
