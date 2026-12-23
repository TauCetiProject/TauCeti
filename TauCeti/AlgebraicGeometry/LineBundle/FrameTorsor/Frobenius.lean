/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# Pulling back line bundles along the absolute Frobenius

Let `S` be a scheme in which the prime `p` vanishes and `F_S` its absolute Frobenius. For every
line bundle `L` on `S`, the pullback `F_S^* L` is isomorphic to `L^{⊗p}`. In terms of frames: a
frame `e : h^* 𝒪_S ≅ h^* L` over an `S`-scheme `h : T ⟶ S`, pulled back along the absolute
Frobenius `F_T` of `T`, is a frame of `L` over `F_T ≫ h = h ≫ F_S`, that is, a frame of `F_S^* L`
over `h`. This map of frame sheaves is equivariant along the `p`-th power map of `𝔾_m`, since `F_T`
raises functions to the `p`-th power; so it identifies the frame torsor of `F_S^* L` with the
extension of that of `L` along the `p`-th power map, which is the frame torsor of `L^{⊗p}`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.frameTorsorFrobeniusIso`: the frame torsor of `F_S^* M` is the
  extension of that of `M` along the `p`-th power map of `𝔾_m`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_frobenius`: `F_S^* L ≅ L^{⊗p}` for every line
  bundle `L`.

## References

The statement of `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_frobenius` follows
`picClass_pull_absFrobenius` in `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh-compact/src/Lib/Shimura/Deformation/DrinfeldLifting.lean`, Apache 2.0, Copyright 2026
Anthropic, PBC), which proves it for line bundles given by a linear system on a scheme over a
field. The generality and the frame-torsor proof here are different.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

/-- `pullHom φ g gf₁ gf₂` depends on `g` only up to equality. -/
private lemma pullHom_congr {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄
    ⦃f₂ : Y ⟶ X₂⦄
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
    {g₁ g₂ : Y' ⟶ Y} (h : g₁ = g₂) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g₁ ≫ f₁ = gf₁)
    (h₂ : g₁ ≫ f₂ = gf₂) :
    pullHom φ g₁ gf₁ gf₂ h₁ h₂ = pullHom φ g₂ gf₁ gf₂ (h ▸ h₁) (h ▸ h₂) := by
  subst h
  rfl

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

variable (M : S.Modules)

/-- A morphism `e : h^* 𝒪_S ⟶ h^* M` over an `S`-scheme `h : T ⟶ S`, pulled back along the absolute
Frobenius `F_T` and read as a morphism `h^* 𝒪_S ⟶ h^* F_S^* M` through `F_T ≫ h = h ≫ F_S`. -/
def frobeniusFrameHom (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    (modulesPseudofunctor.map T.hom.op.toLoc).toFunctor.obj (𝟙_ S.Modules : S.Modules) ⟶
      (modulesPseudofunctor.map T.hom.op.toLoc).toFunctor.obj
        ((pullback (S.frobenius p hS)).obj M) :=
  -- The middle object is written as the fibre of `modulesPseudofunctor`, where `pullHom` lives.
  CategoryStruct.comp
    (Y := (modulesPseudofunctor.map (T.hom ≫ S.frobenius p hS).op.toLoc).toFunctor.obj
      (𝟙_ S.Modules : S.Modules))
    ((pullbackObjUnitIso T.hom).hom ≫ (pullbackObjUnitIso (T.hom ≫ S.frobenius p hS)).inv :
      (pullback T.hom).obj (𝟙_ S.Modules) ⟶
        (pullback (T.hom ≫ S.frobenius p hS)).obj (𝟙_ S.Modules))
    (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left
      (T.hom ≫ S.frobenius p hS) (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _) ≫
    (modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T.hom.op.toLoc
      (T.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M)

/-- `frobeniusFrameHom` is the identification `h^* 𝒪_S = (h ≫ F_S)^* 𝒪_S`, then the pullback of
`e` along `F_T`, then the composition isomorphism `(h ≫ F_S)^* M ≅ h^* F_S^* M`. -/
lemma frobeniusFrameHom_def (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    frobeniusFrameHom hS M T e = CategoryStruct.comp
      (Y := (modulesPseudofunctor.map (T.hom ≫ S.frobenius p hS).op.toLoc).toFunctor.obj
        (𝟙_ S.Modules : S.Modules))
      ((pullbackObjUnitIso T.hom).hom ≫ (pullbackObjUnitIso (T.hom ≫ S.frobenius p hS)).inv :
        (pullback T.hom).obj (𝟙_ S.Modules) ⟶
          (pullback (T.hom ≫ S.frobenius p hS)).obj (𝟙_ S.Modules))
      (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
        (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left
        (T.hom ≫ S.frobenius p hS) (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _) ≫
      (modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T.hom.op.toLoc
        (T.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M) :=
  (rfl)

/-- Pulling back along the absolute Frobenius preserves isomorphisms. -/
lemma isIso_frobeniusFrameHom (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) [IsIso e] :
    IsIso (C := T.left.Modules) (frobeniusFrameHom hS M T e) := by
  -- The instance `IsIso e` is stated in `T.left.Modules`, which is the fibre of
  -- `modulesPseudofunctor` by definition; restate it there.
  have hP := @isIso_pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules))
    (M₂ := M) (f₁ := T.hom) (f₂ := T.hom) (φ := e) _ _ _ _ _ ‹IsIso e› _ (frobeniusOver hS T).left
    (T.hom ≫ S.frobenius p hS) (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _)
  exact IsIso.comp_isIso' (pullbackObjUnitIso T.hom ≪≫ (pullbackObjUnitIso _).symm).isIso_hom
    (IsIso.comp_isIso' hP ((Cat.Hom.toNatIso (modulesPseudofunctor.mapComp'
      (S.frobenius p hS).op.toLoc T.hom.op.toLoc (T.hom ≫ S.frobenius p hS).op.toLoc rfl)).app
        M).isIso_hom)

/-- Restricting `e` along the Frobenius of `T` and then along `f : T' ⟶ T` is restricting it along
`f` and then along the Frobenius of `T'`. -/
private lemma pullHom_pullHom_frobeniusOver {N : S.Modules} {T T' : Over S} (f : T' ⟶ T)
    (e : (pullback T.hom).obj N ⟶ (pullback T.hom).obj M)
    (hF : f.left ≫ T.hom ≫ S.frobenius p hS = T'.hom ≫ S.frobenius p hS) :
    pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M)
        (f₁ := T.hom ≫ S.frobenius p hS) (f₂ := T.hom ≫ S.frobenius p hS)
        (pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M)
          (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
          (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _))
        f.left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS) hF hF =
      pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M)
        (f₁ := T'.hom) (f₂ := T'.hom)
        (pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M)
          (f₁ := T.hom) (f₂ := T.hom) e f.left T'.hom T'.hom (Over.w f) (Over.w f))
        (frobeniusOver hS T').left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS)
        (Over.w _) (Over.w _) := by
  -- Both sides restrict `e` along a morphism `T'.left ⟶ T.left`; these agree by naturality of
  -- the absolute Frobenius.
  exact (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M)
    (f₁ := T.hom) (f₂ := T.hom) e _ _ _ f.left _ _ (Over.w (frobeniusOver hS T))
    (Over.w (frobeniusOver hS T)) hF hF).trans
    ((pullHom_congr (F := modulesPseudofunctor) (M₁ := N) (M₂ := M) (f₁ := T.hom) (f₂ := T.hom) e
      (g₁ := f.left ≫ (frobeniusOver hS T).left) (g₂ := (frobeniusOver hS T').left ≫ f.left) (by
        rw [frobeniusOver_left, frobeniusOver_left]
        exact (frobenius_naturality _ _ f.left).symm) (T'.hom ≫ S.frobenius p hS)
      (T'.hom ≫ S.frobenius p hS) _ _).trans
    (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := N) (M₂ := M) (f₁ := T.hom) (f₂ := T.hom)
      e f.left _ _ (frobeniusOver hS T').left _ _ (Over.w f) (Over.w f)
      (Over.w (frobeniusOver hS T')) (Over.w (frobeniusOver hS T'))).symm)

/-- A frame `e : h^* 𝒪_S ≅ h^* M` over an `S`-scheme `h : T ⟶ S`, pulled back along the absolute
Frobenius of `T`, as a frame of `F_S^* M` over `h`. -/
def frobeniusFrameIso (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ≅ (pullback T.hom).obj M) :
    (pullback T.hom).obj (𝟙_ S.Modules) ≅
      (pullback T.hom).obj ((pullback (S.frobenius p hS)).obj M) :=
  -- The instance is stated in the fibre category of `modulesPseudofunctor`, which is by definition
  -- `T.left.Modules`, so it is passed explicitly.
  @asIso T.left.Modules _ _ _ (frobeniusFrameHom hS M T e.hom)
    (isIso_frobeniusFrameHom hS M T e.hom)

@[simp]
lemma frobeniusFrameIso_hom (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ≅ (pullback T.hom).obj M) :
    (frobeniusFrameIso hS M T e).hom = frobeniusFrameHom hS M T e.hom :=
  (rfl)

/-- `frobeniusFrameHom` commutes with restriction along morphisms of `S`-schemes. -/
lemma pullHom_frobeniusFrameHom {T T' : Over S} (f : T' ⟶ T)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules))
        (M₂ := (pullback (S.frobenius p hS)).obj M) (f₁ := T.hom) (f₂ := T.hom)
        (frobeniusFrameHom hS M T e) f.left T'.hom T'.hom (Over.w f) (Over.w f) =
      frobeniusFrameHom hS M T' (pullHom (F := modulesPseudofunctor)
        (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M) (f₁ := T.hom) (f₂ := T.hom)
        e f.left T'.hom T'.hom (Over.w f) (Over.w f)) := by
  have hF : f.left ≫ T.hom ≫ S.frobenius p hS = T'.hom ≫ S.frobenius p hS := by
    rw [← Category.assoc, Over.w f]
  -- Split the pullback of the composite into the pullbacks of its three factors.
  have e₁ := Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := (𝟙_ S.Modules : S.Modules))
    (M₃ := (modulesPseudofunctor.map (S.frobenius p hS).op.toLoc).toFunctor.obj M)
    (f₁ := T.hom) (f₂ := T.hom ≫ S.frobenius p hS) (f₃ := T.hom)
    ((pullbackObjUnitIso T.hom).hom ≫ (pullbackObjUnitIso (T.hom ≫ S.frobenius p hS)).inv :
      (pullback T.hom).obj (𝟙_ S.Modules) ⟶
        (pullback (T.hom ≫ S.frobenius p hS)).obj (𝟙_ S.Modules))
    (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
      (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _) ≫
    (modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T.hom.op.toLoc
      (T.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M)
    f.left T'.hom (T'.hom ≫ S.frobenius p hS) T'.hom (Over.w f) hF (Over.w f)
  have e₂ := Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
    (M₃ := (modulesPseudofunctor.map (S.frobenius p hS).op.toLoc).toFunctor.obj M)
    (f₁ := T.hom ≫ S.frobenius p hS) (f₂ := T.hom ≫ S.frobenius p hS) (f₃ := T.hom)
    (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
      (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _))
    ((modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T.hom.op.toLoc
      (T.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M)
    f.left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS) T'.hom hF hF (Over.w f)
  have e₃ : pullHom (F := modulesPseudofunctor) (M₁ := M)
      (M₂ := (modulesPseudofunctor.map (S.frobenius p hS).op.toLoc).toFunctor.obj M)
      (f₁ := T.hom ≫ S.frobenius p hS) (f₂ := T.hom)
      ((modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T.hom.op.toLoc
        (T.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M)
      f.left (T'.hom ≫ S.frobenius p hS) T'.hom hF (Over.w f) =
      (modulesPseudofunctor.mapComp' (S.frobenius p hS).op.toLoc T'.hom.op.toLoc
        (T'.hom ≫ S.frobenius p hS).op.toLoc rfl).hom.toNatTrans.app M :=
    Pseudofunctor.pullHom_mapComp'_hom _ _ _ _ rfl _ _ _ (Over.w f) hF
  rw [e₃] at e₂
  refine e₁.trans ?_
  rw [pullHom_pullbackObjUnitIso _ _ _ _ _ (Over.w f) hF, e₂,
    pullHom_pullHom_frobeniusOver hS M f e hF]
  -- The two sides differ only in the instance composing the three factors: that of the
  -- categories of `modulesPseudofunctor`, which is by definition that of `T'.left.Modules`.
  exact (frobeniusFrameHom_def hS M T' _).symm

/-- `frobeniusFrameHom` turns multiplication by `r` into multiplication by `r ^ p`. -/
lemma frobeniusFrameHom_globalSectionsSmul_comp (T : Over S) (r : Γ(T.left, ⊤))
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    frobeniusFrameHom hS M T (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ (r ^ p) ≫ frobeniusFrameHom hS M T e := by
  rw [frobeniusFrameHom_def, frobeniusFrameHom_def]
  -- `rw` does not see through the categories of `modulesPseudofunctor`, which are by definition
  -- categories of modules.
  erw [pullHom_globalSectionsSmul_comp]
  simp only [frobeniusOver_left, frobenius_appTop_apply]
  exact ((congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ _) (globalSectionsSmul_naturality _ _).symm).trans (Category.assoc _ _ _))

section Torsor

variable {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology} [M.IsQuasicoherent]

/-- Pulling frames back along the absolute Frobenius commutes with restriction. -/
private lemma frameSheafFrobenius_naturality {T T' : Over S} (f : T ⟶ T')
    (e : (frameSheaf M hJ).obj.obj (op T')) :
    (frameSheafObjEquiv ((pullback (S.frobenius p hS)).obj M) T).symm
        (frobeniusFrameIso hS M T (frameSheafObjEquiv M T ((frameSheaf M hJ).obj.map f.op e))) =
      (frameSheaf ((pullback (S.frobenius p hS)).obj M) hJ).obj.map f.op
        ((frameSheafObjEquiv ((pullback (S.frobenius p hS)).obj M) T').symm
          (frobeniusFrameIso hS M T' (frameSheafObjEquiv M T' e))) := by
  refine (frameSheafObjEquiv _ T).injective (Iso.ext ?_)
  simp only [Equiv.apply_symm_apply, frobeniusFrameIso_hom, frameSheafObjEquiv_map_hom]
  exact (pullHom_frobeniusFrameHom hS M f _).symm

/-- Pulling frames back along the absolute Frobenius, as a morphism of sheaves
`Isom(𝒪_S, M) ⟶ Isom(𝒪_S, F_S^* M)` on the big site of `S`. -/
def frameSheafFrobenius :
    frameSheaf M hJ ⟶ frameSheaf ((pullback (S.frobenius p hS)).obj M) hJ :=
  ObjectProperty.homMk
    { app T := ↾fun e ↦ (frameSheafObjEquiv _ T.unop).symm
        (frobeniusFrameIso hS M T.unop (frameSheafObjEquiv M T.unop e))
      naturality T T' f := by
        ext e
        exact frameSheafFrobenius_naturality hS M f.unop e }

/-- On frames, `frameSheafFrobenius` is `frobeniusFrameIso`. -/
@[simp]
lemma frameSheafObjEquiv_frameSheafFrobenius_hom_app (T : Over S)
    (e : (frameSheaf M hJ).obj.obj (op T)) :
    frameSheafObjEquiv _ T ((frameSheafFrobenius hS M).hom.app (op T) e) =
      frobeniusFrameIso hS M T (frameSheafObjEquiv M T e) :=
  Equiv.apply_symm_apply _ _

/-- Pulling frames back along the absolute Frobenius is equivariant along the `p`-th power map of
`𝔾_m`. -/
lemma frameSheafFrobenius_hom_app_smul (T : (Over S)ᵒᵖ) (g : (GmGrp S J hJ).obj.obj T)
    (e : (frameSheaf M hJ).obj.obj T) :
    (frameSheafFrobenius hS M).hom.app T (g • e) =
      (gmGrpPowHom hJ p).hom.app T g • (frameSheafFrobenius hS M).hom.app T e := by
  cases T with | op T =>
  obtain ⟨u, rfl⟩ := (GmGrpObjEquiv (hJ := hJ) T).surjective g
  refine (frameSheafObjEquiv _ T).injective (Iso.ext ?_)
  rw [gmGrpPowHom_hom_app, ← map_pow, frameSheafObjEquiv_GmGrpObjEquiv_smul,
    frameSheafObjEquiv_frameSheafFrobenius_hom_app, frameSheafObjEquiv_frameSheafFrobenius_hom_app,
    frameSheafObjEquiv_GmGrpObjEquiv_smul]
  simp only [Iso.trans_hom, asIso_hom, frobeniusFrameIso_hom]
  rw [frobeniusFrameHom_globalSectionsSmul_comp, ← inv_pow, Units.val_pow_eq_pow_val]
  -- The sides differ only in how `h^* 𝒪_S` is written: as an object of the fibre of
  -- `modulesPseudofunctor`, or of `T.Modules`, which are the same by definition.
  rfl

variable (hJ) (hZ : zariskiTopology ≤ J) [HasWeakSheafify (J.over S) (Type u)]
  [(J.over S).WEqualsLocallyBijective (Type u)]
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S M]

/-- **The frame torsor of `F_S^* M`.** Extending the frame torsor of an invertible sheaf `M` along
the `p`-th power map of `𝔾_m` gives the frame torsor of its pullback along the absolute
Frobenius. -/
def frameTorsorFrobeniusIso :
    (frameTorsor M hJ hZ).map (gmGrpPowHom hJ p) ≅
      frameTorsor ((pullback (S.frobenius p hS)).obj M) hJ hZ :=
  asIso (Sheaf.Torsor.mapLift (frameSheafFrobenius hS M) fun T g e ↦
    frameSheafFrobenius_hom_app_smul hS M T g e)

/-- Composing extension of the frame torsor with the canonical map gives the Frobenius pullback of
frames. -/
@[reassoc (attr := simp)]
lemma toMap_frameTorsorFrobeniusIso_hom :
    (frameTorsor M hJ hZ).toMap (gmGrpPowHom hJ p) ≫
      (frameTorsorFrobeniusIso hS M hJ hZ).hom.hom = frameSheafFrobenius hS M :=
  Sheaf.Torsor.toMap_mapLift (P := frameTorsor M hJ hZ) (φ := gmGrpPowHom hJ p)
    (R := frameTorsor ((pullback (S.frobenius p hS)).obj M) hJ hZ) (frameSheafFrobenius hS M) _

/-- On a canonical generator the comparison is the Frobenius pullback of the frame. -/
@[simp]
lemma frameTorsorFrobeniusIso_hom_hom_hom_app_toMap (T : (Over S)ᵒᵖ)
    (e : (frameSheaf M hJ).obj.obj T) :
    (frameTorsorFrobeniusIso hS M hJ hZ).hom.hom.hom.app T
      (((frameTorsor M hJ hZ).toMap (gmGrpPowHom hJ p)).hom.app T e) =
      (frameSheafFrobenius hS M).hom.app T e :=
  congrArg (fun k : frameSheaf M hJ ⟶ frameSheaf ((pullback (S.frobenius p hS)).obj M) hJ ↦
    k.hom.app T e) (toMap_frameTorsorFrobeniusIso_hom hS M hJ hZ)

/-- The inverse comparison sends the Frobenius pullback of frames to the canonical map. -/
@[reassoc (attr := simp)]
lemma frameSheafFrobenius_comp_frameTorsorFrobeniusIso_inv :
    frameSheafFrobenius hS M ≫ (frameTorsorFrobeniusIso hS M hJ hZ).inv.hom =
      (frameTorsor M hJ hZ).toMap (gmGrpPowHom hJ p) := by
  rw [← toMap_frameTorsorFrobeniusIso_hom hS M hJ hZ, Category.assoc, ← Sheaf.Torsor.comp_hom,
    Iso.hom_inv_id, Sheaf.Torsor.id_hom, Category.comp_id]

end Torsor

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry Scheme Modules

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **Pulling back along the absolute Frobenius is the `p`-th power on line bundles.** If the
prime `p` vanishes on `S`, then `F_S^* L ≅ L^{⊗p}` for every line bundle `L` on `S`. -/
@[simp]
theorem pullback_frobenius (a : LineBundleClass S) :
    pullback (S.frobenius p hS) a = a ^ p := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  refine frameTorsorClass_injective zariskiTopology_le_fpqcTopology le_rfl ?_
  rw [pullback_mk, ← mk_tensorPow, frameTorsorClass_mk, frameTorsorClass_mk,
    Sheaf.NonabelianH1.mk_eq_mk_iff]
  -- The underlying sheaf of `(InvertibleSheaf.pullback F_S).obj L` is by definition `F_S^* L`.
  exact ⟨(frameTorsorFrobeniusIso hS L.obj _ le_rfl).symm ≪≫ frameTorsorPowIso _ le_rfl L p⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
