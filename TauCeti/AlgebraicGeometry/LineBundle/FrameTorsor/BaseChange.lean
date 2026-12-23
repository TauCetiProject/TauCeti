/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Power

/-!
# Base change of frames

Let `f : Y ⟶ S'`, `g : S' ⟶ S` and `h : Y ⟶ S` be morphisms of schemes with `f ≫ g = h`, and `M` a
quasi-coherent `𝒪_S`-module. A frame of `g^* M` over `f` is an isomorphism `f^* 𝒪_{S'} ≅ f^* g^* M`,
and a frame of `M` over `h` is an isomorphism `h^* 𝒪_S ≅ h^* M`. The canonical isomorphisms
`f^* 𝒪_{S'} ≅ 𝒪_Y ≅ h^* 𝒪_S` and `f^* g^* M ≅ h^* M` identify the two (`frameBaseChange`).

This file proves that this bijection commutes with restriction, with the action of units, with the
maps of frames that isomorphisms of modules induce and, for an invertible sheaf, with the tensor
powers of frames, and that it is compatible with the comparisons of pullbacks along an identity and
along a composite. These statements are proved for the isomorphisms of modules first
(`frameIsoBaseChange`), and then for the sections of the sheaf of frames `frameSheaf`.

`TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Over` uses them to identify the restrictions of
frame torsors to the slices of the big site.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.frameIsoBaseChange`: the bijection between isomorphisms
  `f^* 𝒪_{S'} ≅ f^* g^* M` and isomorphisms `h^* 𝒪_S ≅ h^* M`.
* `AlgebraicGeometry.Scheme.Modules.frameBaseChange`: the bijection between the frames of `g^* M`
  over `f` and the frames of `M` over `h`.
* `AlgebraicGeometry.Scheme.Modules.frameSheaf_map_frameBaseChange`,
  `AlgebraicGeometry.Scheme.Modules.frameBaseChange_smul`,
  `AlgebraicGeometry.Scheme.Modules.frameBaseChange_frameMapOfIso`: it commutes with restriction,
  with the action of units and with the maps of frames induced by isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.frameBaseChange_id`,
  `AlgebraicGeometry.Scheme.Modules.frameBaseChange_frameBaseChange`: its values for an identity
  and for a composite.
* `AlgebraicGeometry.Scheme.Modules.frameBaseChange_framePow`: it commutes with tensor powers of
  frames.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.SheafOfModules TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {S S' S'' Y Y' : Scheme.{u}}

section Hom

variable {f : Y ⟶ S'} {g : S' ⟶ S} {h : Y ⟶ S}

/-- For `f ≫ g = h`, the isomorphisms `f^* 𝒪_{S'} ≅ f^* g^* M` correspond to the isomorphisms
`h^* 𝒪_S ≅ h^* M`, by conjugation with `f^* 𝒪_{S'} ≅ 𝒪_Y ≅ h^* 𝒪_S` and `f^* g^* M ≅ h^* M`. -/
def frameIsoBaseChange (w : f ≫ g = h) (M : S.Modules) :
    ((pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M)) ≃
      ((pullback h).obj (𝟙_ S.Modules) ≅ (pullback h).obj M) :=
  Iso.isoCongr (pullbackObjUnitIso f ≪≫ (pullbackObjUnitIso h).symm)
    ((pullbackComp f g ≪≫ pullbackCongr w).app M)

/-- The morphism underlying `frameIsoBaseChange w M φ` is the composite
`h^* 𝒪_S ≅ 𝒪_Y ≅ f^* 𝒪_{S'} ≅ f^* g^* M ≅ h^* M`. -/
lemma frameIsoBaseChange_hom (w : f ≫ g = h) (M : S.Modules)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M)) :
    (frameIsoBaseChange w M φ).hom =
      ((pullbackObjUnitIso h).hom ≫ (pullbackObjUnitIso f).inv) ≫ φ.hom ≫
        (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M := by
  simp [frameIsoBaseChange, Iso.isoCongr, -pullbackObjUnitIso_hom]

/-- The restriction along `k` of the comparison `f^* g^* M ≅ h^* M` is the comparison for
`k ≫ f` and `k ≫ h`. -/
private lemma pullHom_pullbackComp (w : f ≫ g = h) (M : S.Modules) (k : Y' ⟶ Y) (f' : Y' ⟶ S')
    (h' : Y' ⟶ S) (hf : k ≫ f = f') (hh : k ≫ h = h') :
    pullHom (F := modulesPseudofunctor) (M₁ := (pullback g).obj M) (M₂ := M) (f₁ := f) (f₂ := h)
        ((pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M) k f' h' hf hh =
      (pullbackComp f' g).hom.app M ≫
        (pullbackCongr (by rw [← hf, ← hh, ← w, Category.assoc] : f' ≫ g = h')).hom.app M := by
  subst w hf hh
  refine (modulesPseudofunctor_pullHom _ k _ _ rfl rfl).trans ?_
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  refine (pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc k f g M _).trans ?_
  simp [pullbackCongr]

/-- `frameIsoBaseChange` commutes with restriction along `k : Y' ⟶ Y`. -/
lemma pullHom_frameIsoBaseChange (w : f ≫ g = h) (M : S.Modules)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M))
    (k : Y' ⟶ Y) (f' : Y' ⟶ S') (h' : Y' ⟶ S) (hf : k ≫ f = f') (hh : k ≫ h = h')
    (φ' : (pullback f').obj (𝟙_ S'.Modules) ≅ (pullback f').obj ((pullback g).obj M))
    (hφ : φ'.hom = pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S'.Modules)
      (M₂ := (pullback g).obj M) (f₁ := f) (f₂ := f) φ.hom k f' f' hf hf) :
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := M) (f₁ := h) (f₂ := h)
        (frameIsoBaseChange w M φ).hom k h' h' hh hh =
      (frameIsoBaseChange (by rw [← hf, ← hh, ← w, Category.assoc] : f' ≫ g = h') M φ').hom := by
  rw [frameIsoBaseChange_hom, frameIsoBaseChange_hom, hφ]
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules)
    (M₂ := 𝟙_ S'.Modules) (M₃ := M) (f₁ := h) (f₂ := f) (f₃ := h)
    ((pullbackObjUnitIso h).hom ≫ (pullbackObjUnitIso f).inv) _ k h' f' h' hh hf hh).trans ?_
  refine congrArg₂ (· ≫ ·) (pullHom_pullbackObjUnitIso h f k h' f' hh hf) ?_
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := 𝟙_ S'.Modules)
    (M₂ := (pullback g).obj M) (M₃ := M) (f₁ := f) (f₂ := f) (f₃ := h)
    φ.hom _ k f' f' h' hf hf hh).trans ?_
  exact congrArg _ (pullHom_pullbackComp w M k f' h' hf hh)

/-- `frameIsoBaseChange` commutes with multiplication by a unit of `Γ(Y, 𝒪_Y)`. -/
lemma frameIsoBaseChange_smul (w : f ≫ g = h) (M : S.Modules) (r : Γ(Y, ⊤)ˣ)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M)) :
    frameIsoBaseChange w M (asIso (globalSectionsSmul _ (r : Γ(Y, ⊤))) ≪≫ φ) =
      asIso (globalSectionsSmul _ (r : Γ(Y, ⊤))) ≪≫ frameIsoBaseChange w M φ := by
  ext1
  simp only [Iso.trans_hom, frameIsoBaseChange_hom, asIso_hom, Category.assoc,
    globalSectionsSmul_naturality_assoc]

/-- `frameIsoBaseChange` is natural in isomorphisms `ι : M ≅ N` of modules. -/
lemma frameIsoBaseChange_trans_mapIso (w : f ≫ g = h) {M N : S.Modules} (ι : M ≅ N)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M)) :
    frameIsoBaseChange w N (φ ≪≫ (pullback f).mapIso ((pullback g).mapIso ι)) =
      frameIsoBaseChange w M φ ≪≫ (pullback h).mapIso ι := by
  ext1
  have H := (pullbackComp f g ≪≫ pullbackCongr w).hom.naturality ι.hom
  simp only [Functor.comp_map, Iso.trans_hom, NatTrans.comp_app, Category.assoc] at H
  simp [frameIsoBaseChange_hom, H]

/-- For `g = 𝟙 S'`, `frameIsoBaseChange` is composition with the pullback of `(𝟙 S')^* M ≅ M`. -/
lemma frameIsoBaseChange_id (f : Y ⟶ S') (M : S'.Modules)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback (𝟙 S')).obj M)) :
    frameIsoBaseChange (Category.comp_id f) M φ =
      φ ≪≫ (pullback f).mapIso ((pullbackId S').app M) := by
  ext1
  rw [frameIsoBaseChange_hom, pullbackComp_id_hom]
  simp [-pullbackObjUnitIso_hom]

/-- `frameIsoBaseChange` along `g` and then along `k` is `frameIsoBaseChange` along `g ≫ k`, after
the comparison `g^* k^* M ≅ (g ≫ k)^* M`. -/
lemma frameIsoBaseChange_comp {k : S ⟶ S''} {l : Y ⟶ S''} {m : S' ⟶ S''} (w : f ≫ g = h)
    (w' : h ≫ k = l) (w'' : g ≫ k = m) (M : S''.Modules)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅
      (pullback f).obj ((pullback g).obj ((pullback k).obj M))) :
    frameIsoBaseChange w' M (frameIsoBaseChange w ((pullback k).obj M) φ) =
      frameIsoBaseChange (by rw [← w', ← w, Category.assoc, w''] : f ≫ m = l) M
        (φ ≪≫ (pullback f).mapIso ((pullbackComp g k ≪≫ pullbackCongr w'').app M)) := by
  subst w w' w''
  ext1
  simp only [frameIsoBaseChange_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.trans_hom, pullbackCongr_refl, Iso.refl_hom,
    Category.comp_id]
  rw [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- `frameIsoBaseChange` takes the pullback of the canonical isomorphism `𝒪_{S'} ≅ g^* 𝒪_S` to the
identity of `h^* 𝒪_S`. -/
lemma frameIsoBaseChange_mapIso_pullbackObjUnitIso_symm (w : f ≫ g = h) :
    frameIsoBaseChange w (𝟙_ S.Modules)
        ((pullback f).mapIso (pullbackObjUnitIso g).symm) = Iso.refl _ := by
  ext1
  rw [frameIsoBaseChange_hom]
  have := pullbackObjUnitIso_inv_comp_congr f g w
  simp only [Iso.trans_hom, NatTrans.comp_app] at this
  simp [this, -pullbackObjUnitIso_hom]

/-- `frameIsoBaseChange` commutes with tensor products of frames, after the comparison
`g^* M ⊗ g^* N ≅ g^* (M ⊗ N)`. -/
lemma frameIsoBaseChange_frameTensor (w : f ≫ g = h) (M N : S.Modules)
    (φ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj M))
    (ψ : (pullback f).obj (𝟙_ S'.Modules) ≅ (pullback f).obj ((pullback g).obj N)) :
    frameIsoBaseChange w (M ⊗ N) (asIso (frameTensor f φ.hom ψ.hom) ≪≫
        (pullback f).mapIso (Functor.Monoidal.μIso (pullback g) M N)) =
      asIso (frameTensor h (frameIsoBaseChange w M φ).hom (frameIsoBaseChange w N ψ).hom) := by
  ext1
  have hμ := NatTrans.IsMonoidal.tensor
    (τ := (pullbackComp f g).hom ≫ (pullbackCongr w).hom) M N
  have hu {Z : Scheme.{u}} (a : Y ⟶ Z) : (pullback a).map (λ_ (𝟙_ Z.Modules)).inv ≫
      δ (pullback a) _ _ ≫ ((pullbackObjUnitIso a).hom ⊗ₘ (pullbackObjUnitIso a).hom) =
        (pullbackObjUnitIso a).hom ≫ (λ_ (𝟙_ Y.Modules)).inv := by
    rw [← pullback_η, tensorHom_def, leftUnitor_inv_naturality,
      Functor.OplaxMonoidal.left_unitality]
    simp only [Category.assoc]
  have hu' : (pullback h).map (λ_ (𝟙_ S.Modules)).inv ≫ δ (pullback h) _ _ ≫
      (((pullbackObjUnitIso h).hom ≫ (pullbackObjUnitIso f).inv) ⊗ₘ
        ((pullbackObjUnitIso h).hom ≫ (pullbackObjUnitIso f).inv)) =
      ((pullbackObjUnitIso h).hom ≫ (pullbackObjUnitIso f).inv) ≫
        (pullback f).map (λ_ (𝟙_ S'.Modules)).inv ≫ δ (pullback f) _ _ := by
    rw [← tensorHom_comp_tensorHom, reassoc_of% hu h, Category.assoc,
      Iso.cancel_iso_hom_left, Iso.eq_inv_comp, ← reassoc_of% hu f]
    simp [-pullbackObjUnitIso_hom]
  simp only [NatTrans.comp_app, Functor.LaxMonoidal.comp_μ, Category.assoc] at hμ
  simp only [frameIsoBaseChange_hom, Iso.trans_hom, asIso_hom, frameTensor_def, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Category.assoc, hμ]
  simp only [← tensorHom_comp_tensorHom, Category.assoc] at hu' ⊢
  rw [reassoc_of% hu']

end Hom

section Frame

variable {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}
  {f : Y ⟶ S'} {g : S' ⟶ S} {h : Y ⟶ S}

/-- For `f ≫ g = h`, the frames of `g^* M` over `f : Y ⟶ S'` correspond to the frames of `M` over
`h : Y ⟶ S`, by `frameIsoBaseChange`. -/
def frameBaseChange (w : f ≫ g = h) (M : S.Modules) [M.IsQuasicoherent] :
    (frameSheaf ((pullback g).obj M) hJ).obj.obj (op (Over.mk f)) ≃
      (frameSheaf M hJ).obj.obj (op (Over.mk h)) :=
  (frameSheafObjEquiv ((pullback g).obj M) (Over.mk f)).trans
    ((frameIsoBaseChange w M).trans (frameSheafObjEquiv M (Over.mk h)).symm)

/-- On isomorphisms of modules, `frameBaseChange` is `frameIsoBaseChange`. -/
lemma frameSheafObjEquiv_frameBaseChange (w : f ≫ g = h) (M : S.Modules) [M.IsQuasicoherent]
    (p : (frameSheaf ((pullback g).obj M) hJ).obj.obj (op (Over.mk f))) :
    frameSheafObjEquiv M (Over.mk h) (frameBaseChange w M p) =
      frameIsoBaseChange w M (frameSheafObjEquiv _ (Over.mk f) p) :=
  Equiv.apply_symm_apply _ _

/-- `frameBaseChange` commutes with restriction along a morphism of schemes `Y' ⟶ Y`, seen as a
morphism `k` over `S'` and as a morphism `k'` over `S`. -/
lemma frameSheaf_map_frameBaseChange (w : f ≫ g = h) (M : S.Modules) [M.IsQuasicoherent]
    {f' : Y' ⟶ S'} {h' : Y' ⟶ S} (k : Over.mk f' ⟶ Over.mk f)
    (k' : Over.mk h' ⟶ Over.mk h) (hk : k.left = k'.left)
    (p : (frameSheaf ((pullback g).obj M) hJ).obj.obj (op (Over.mk f))) :
    (frameSheaf M hJ).obj.map k'.op (frameBaseChange w M p) =
      frameBaseChange (by rw [← show k.left ≫ f = f' from Over.w k,
        ← show k'.left ≫ h = h' from Over.w k', hk, Category.assoc, w] : f' ≫ g = h') M
          ((frameSheaf ((pullback g).obj M) hJ).obj.map k.op p) := by
  refine (frameSheafObjEquiv M (Over.mk h')).injective (Iso.ext ?_)
  rw [frameSheafObjEquiv_map_hom, frameSheafObjEquiv_frameBaseChange,
    frameSheafObjEquiv_frameBaseChange]
  refine pullHom_frameIsoBaseChange w M _ k'.left f' h' ?_ (Over.w k') _ ?_
  · rw [← hk]
    exact Over.w k
  · rw [frameSheafObjEquiv_map_hom]
    congr 1

/-- `frameBaseChange` commutes with the action of the units of `Γ(Y, 𝒪_Y)`. -/
lemma frameBaseChange_smul (w : f ≫ g = h) (M : S.Modules) [M.IsQuasicoherent] (u : Γ(Y, ⊤)ˣ)
    (p : (frameSheaf ((pullback g).obj M) hJ).obj.obj (op (Over.mk f))) :
    frameBaseChange w M (GmGrpObjEquiv (hJ := hJ) (Over.mk f) u • p) =
      GmGrpObjEquiv (hJ := hJ) (Over.mk h) u • frameBaseChange w M p := by
  refine (frameSheafObjEquiv M (Over.mk h)).injective ?_
  rw [frameSheafObjEquiv_frameBaseChange, frameSheafObjEquiv_GmGrpObjEquiv_smul,
    frameSheafObjEquiv_GmGrpObjEquiv_smul, frameSheafObjEquiv_frameBaseChange]
  exact frameIsoBaseChange_smul w M u⁻¹ _

/-- `frameBaseChange` commutes with the maps of frames induced by `ι : M ≅ N` and `g^* ι`. -/
lemma frameBaseChange_frameMapOfIso (w : f ≫ g = h) {M N : S.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (ι : M ≅ N)
    (p : (frameSheaf ((pullback g).obj M) hJ).obj.obj (op (Over.mk f))) :
    frameBaseChange w N (frameMapOfIso ((pullback g).mapIso ι) (Over.mk f) p) =
      frameMapOfIso ι (Over.mk h) (frameBaseChange w M p) := by
  refine (frameSheafObjEquiv N (Over.mk h)).injective ?_
  rw [frameSheafObjEquiv_frameBaseChange, frameSheafObjEquiv_frameMapOfIso,
    frameSheafObjEquiv_frameMapOfIso, frameSheafObjEquiv_frameBaseChange]
  exact frameIsoBaseChange_trans_mapIso w ι _

/-- For `g = 𝟙 S'`, `frameBaseChange` is the map of frames induced by `(𝟙 S')^* M ≅ M`. -/
lemma frameBaseChange_id (f : Y ⟶ S') (M : S'.Modules) [M.IsQuasicoherent]
    (p : (frameSheaf ((pullback (𝟙 S')).obj M) hJ).obj.obj (op (Over.mk f))) :
    frameBaseChange (Category.comp_id f) M p =
      frameMapOfIso (N := M) ((pullbackId S').app M) (Over.mk f) p := by
  refine (frameSheafObjEquiv M (Over.mk f)).injective ?_
  rw [frameSheafObjEquiv_frameBaseChange, frameSheafObjEquiv_frameMapOfIso]
  exact frameIsoBaseChange_id f M _

/-- `frameBaseChange` along `g` and then along `k` is `frameBaseChange` along `m = g ≫ k`, after
the map of frames induced by `g^* k^* M ≅ m^* M`. -/
lemma frameBaseChange_frameBaseChange {k : S ⟶ S''} {l : Y ⟶ S''} {m : S' ⟶ S''} (w : f ≫ g = h)
    (w' : h ≫ k = l) (w'' : g ≫ k = m) (M : S''.Modules) [M.IsQuasicoherent]
    (p : (frameSheaf ((pullback g).obj ((pullback k).obj M)) hJ).obj.obj (op (Over.mk f))) :
    frameBaseChange w' M (frameBaseChange w ((pullback k).obj M) p) =
      frameBaseChange (by rw [← w', ← w, Category.assoc, w''] : f ≫ m = l) M
        (frameMapOfIso (M := (pullback g).obj ((pullback k).obj M))
          ((pullbackComp g k ≪≫ pullbackCongr w'').app M) (Over.mk f) p) := by
  refine (frameSheafObjEquiv M (Over.mk l)).injective ?_
  rw [frameSheafObjEquiv_frameBaseChange, frameSheafObjEquiv_frameBaseChange,
    frameSheafObjEquiv_frameBaseChange, frameSheafObjEquiv_frameMapOfIso]
  exact frameIsoBaseChange_comp w w' w'' M _

/-! ### Tensor powers of frames -/

/-- The comparison `(g^* L)^{⊗m} ≅ g^* (L^{⊗m})` on underlying modules. The underlying module of a
pulled back line bundle is only by definition the pullback of the underlying module. -/
private abbrev tensorPowPullbackObjIso (g : S' ⟶ S) (L : InvertibleSheaf S) (m : ℕ) :
    (tensorPow ((InvertibleSheaf.pullback g).obj L) m).obj ≅
      (pullback g).obj (tensorPow L m).obj :=
  (SheafOfModules.isInvertible S').ι.mapIso ((InvertibleSheaf.pullback g).mapTensorPowIso L m).symm

/-- In degree `0` the comparison is the canonical isomorphism `𝒪_{S'} ≅ g^* 𝒪_S`. -/
private lemma tensorPowPullbackObjIso_zero (g : S' ⟶ S) (L : InvertibleSheaf S) :
    tensorPowPullbackObjIso g L 0 = (pullbackObjUnitIso g).symm := by
  ext1
  refine Eq.trans ?_ ((InvertibleSheaf.pullback_ε_hom g).trans (Category.comp_id _))
  exact congrArg (fun e ↦ (SheafOfModules.isInvertible S').ι.map (Iso.inv e))
    ((InvertibleSheaf.pullback g).mapTensorPowIso_zero L)

/-- In degree `m + 1` the comparison is that of degree `m`, tensored with `g^* L` and followed by
`g^* L ⊗ g^* (L^{⊗m}) ≅ g^* (L ⊗ L^{⊗m})`. -/
private lemma tensorPowPullbackObjIso_succ_hom (g : S' ⟶ S) (L : InvertibleSheaf S) (m : ℕ) :
    (tensorPowPullbackObjIso g L (m + 1)).hom =
      (𝟙 _ ⊗ₘ (tensorPowPullbackObjIso g L m).hom) ≫ μ (pullback g) L.obj (tensorPow L m).obj := by
  refine (congrArg (SheafOfModules.isInvertible S').ι.map
    ((InvertibleSheaf.pullback g).mapTensorPowIso_succ_inv L m)).trans
      (((SheafOfModules.isInvertible S').ι.map_comp _ _).trans (congrArg₂ (· ≫ ·)
        (id_tensorHom _ _).symm ((InvertibleSheaf.pullback_μ_hom g L (tensorPow L m)).trans ?_)))
  rw [Functor.Monoidal.inv_δ]
  exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The `(m + 1)`-st tensor power of a frame `p` of `g^* L`, compared with `g^* (L^{⊗(m + 1)})`, is
the tensor product of `p` with the comparison of its `m`-th tensor power. -/
private lemma frameSheafObjEquiv_framePow_succ_trans_mapIso (f : Y ⟶ S') (g : S' ⟶ S)
    (L : InvertibleSheaf S) (m : ℕ)
    (p : (frameSheaf ((InvertibleSheaf.pullback g).obj L).obj hJ).obj.obj (op (Over.mk f))) :
    frameSheafObjEquiv _ (Over.mk f)
        (framePow ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p (m + 1)) ≪≫
          (pullback f).mapIso (tensorPowPullbackObjIso g L (m + 1)) =
      asIso (frameTensor f (frameSheafObjEquiv _ (Over.mk f) p).hom
        (frameSheafObjEquiv _ (Over.mk f)
          (framePow ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p m) ≪≫
            (pullback f).mapIso (tensorPowPullbackObjIso g L m)).hom) ≪≫
        (pullback f).mapIso (Functor.Monoidal.μIso (pullback g) L.obj (tensorPow L m).obj) := by
  have ht := frameTensor_comp_pullback_map f (frameSheafObjEquiv _ (Over.mk f) p).hom
    (frameSheafObjEquiv _ (Over.mk f)
      (framePow ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p m)).hom (𝟙 _)
        (tensorPowPullbackObjIso g L m).hom
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at ht
  refine Iso.ext ((congrArg₂ (fun a b ↦ Iso.hom a ≫ (pullback f).map b)
    (frameSheafObjEquiv_framePow_succ _ _ _ _) (tensorPowPullbackObjIso_succ_hom g L m)).trans ?_)
  exact ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
    (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) ht.symm)

/-- `frameBaseChange` commutes with tensor powers of frames, after the comparison
`(g^* L)^{⊗n} ≅ g^* (L^{⊗n})`. -/
lemma frameBaseChange_framePow (w : f ≫ g = h) (L : InvertibleSheaf S) (n : ℕ)
    (p : (frameSheaf ((InvertibleSheaf.pullback g).obj L).obj hJ).obj.obj (op (Over.mk f))) :
    frameBaseChange w (tensorPow L n).obj
        (frameMapOfIso (M := (tensorPow ((InvertibleSheaf.pullback g).obj L) n).obj)
          (N := ((InvertibleSheaf.pullback g).obj (tensorPow L n)).obj)
          ((SheafOfModules.isInvertible S').ι.mapIso
          ((InvertibleSheaf.pullback g).mapTensorPowIso L n).symm) (Over.mk f)
          (framePow ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p n)) =
      framePow L (op (Over.mk h)) (frameBaseChange w L.obj p) n := by
  -- The underlying module of a pulled back line bundle is only by definition the pullback of the
  -- underlying module, so the comparisons are applied by unification.
  have key (m : ℕ) : frameSheafObjEquiv (tensorPow L m).obj (Over.mk h)
      (frameBaseChange w (tensorPow L m).obj (frameMapOfIso (tensorPowPullbackObjIso g L m)
        (Over.mk f) (framePow ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p m))) =
      frameIsoBaseChange w (tensorPow L m).obj (frameSheafObjEquiv _ (Over.mk f)
        (framePow (hJ := hJ) ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p m) ≪≫
          (pullback f).mapIso (tensorPowPullbackObjIso g L m)) :=
    (frameSheafObjEquiv_frameBaseChange w _ _).trans
      (congrArg _ (frameSheafObjEquiv_frameMapOfIso _ _ _))
  induction n with
  | zero =>
    refine (frameSheafObjEquiv (𝟙_ S.Modules) (Over.mk h)).injective ((key 0).trans ?_)
    have hq : frameSheafObjEquiv (𝟙_ S'.Modules) (Over.mk f)
        (framePow (hJ := hJ) ((InvertibleSheaf.pullback g).obj L) (op (Over.mk f)) p 0) =
          Iso.refl _ :=
      (congrArg _ (framePow_zero _ _ _)).trans (Equiv.apply_symm_apply _ _)
    refine (congrArg₂ (fun a b ↦ frameIsoBaseChange w (𝟙_ S.Modules) (a ≪≫ (pullback f).mapIso b))
      hq (tensorPowPullbackObjIso_zero g L)).trans ?_
    exact (congrArg _ (Iso.refl_trans _)).trans
      ((frameIsoBaseChange_mapIso_pullbackObjUnitIso_symm w).trans
        ((congrArg _ (framePow_zero L _ _)).trans (Equiv.apply_symm_apply _ _)).symm)
  | succ n ih =>
    refine (frameSheafObjEquiv (tensorPow L (n + 1)).obj (Over.mk h)).injective
      ((key (n + 1)).trans ?_)
    refine (congrArg _ (frameSheafObjEquiv_framePow_succ_trans_mapIso f g L n p)).trans
      ((frameIsoBaseChange_frameTensor w L.obj (tensorPow L n).obj
        (frameSheafObjEquiv _ (Over.mk f) p) _).trans ?_)
    rw [frameSheafObjEquiv_framePow_succ, ← ih]
    exact Iso.ext (congrArg₂ (fun a b ↦ frameTensor h (Iso.hom a) (Iso.hom b))
      (frameSheafObjEquiv_frameBaseChange w _ _).symm (key n).symm)

end Frame

end AlgebraicGeometry.Scheme.Modules
