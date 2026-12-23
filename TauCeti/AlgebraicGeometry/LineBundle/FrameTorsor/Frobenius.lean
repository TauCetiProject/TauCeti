/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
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
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The absolute Frobenius `F_T` of an `S`-scheme `h : T ⟶ S`, as a morphism over `S` from `T`
over `h ≫ F_S` to `T`. -/
def frobeniusOver (T : Over S) : Over.mk (T.hom ≫ S.frobenius p hS) ⟶ T :=
  Over.homMk (T.left.frobenius p (Scheme.natCast_eq_zero_of_hom T.hom hS))
    (frobenius_naturality _ hS T.hom)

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
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
      (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) T.hom
      (T.hom ≫ S.frobenius p hS) T.hom rfl (Category.comp_id _))

/-- Pulling back along the absolute Frobenius preserves isomorphisms. -/
lemma isIso_frobeniusFrameHom (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) [IsIso e] :
    IsIso (C := T.left.Modules) (frobeniusFrameHom hS M T e) := by
  have hP : IsIso (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules))
      (M₂ := M) (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left
      (T.hom ≫ S.frobenius p hS) (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _)) :=
    (isIso_pullHom_iff _ _ _ _ _ _).2 (Functor.mapIso _ (asIso e)).isIso_hom
  have hC : IsIso (pullHom (F := modulesPseudofunctor) (M₁ := M)
      (M₂ := (pullback (S.frobenius p hS)).obj M) (f₁ := S.frobenius p hS) (f₂ := 𝟙 S)
      ((pullbackId S).inv.app _) T.hom (T.hom ≫ S.frobenius p hS) T.hom rfl
      (Category.comp_id _)) :=
    (isIso_pullHom_iff _ _ _ _ _ _).2 (Functor.mapIso _ ((pullbackId S).app _).symm).isIso_hom
  exact IsIso.comp_isIso' (pullbackObjUnitIso T.hom ≪≫ (pullbackObjUnitIso _).symm).isIso_hom
    (IsIso.comp_isIso' hP hC)

/-- Restricting `e` along the Frobenius of `T` and then along `f : T' ⟶ T` is restricting it along
`f` and then along the Frobenius of `T'`. -/
lemma pullHom_pullHom_frobeniusOver {T T' : Over S} (f : T' ⟶ T)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M)
    (hF : f.left ≫ T.hom ≫ S.frobenius p hS = T'.hom ≫ S.frobenius p hS) :
    pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
        (f₁ := T.hom ≫ S.frobenius p hS) (f₂ := T.hom ≫ S.frobenius p hS)
        (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
          (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
          (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _))
        f.left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS) hF hF =
      pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
        (f₁ := T'.hom) (f₂ := T'.hom)
        (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
          (f₁ := T.hom) (f₂ := T.hom) e f.left T'.hom T'.hom (Over.w f) (Over.w f))
        (frobeniusOver hS T').left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS)
        (Over.w _) (Over.w _) := by
  -- Both sides restrict `e` along a morphism `T'.left ⟶ T.left`; these agree by naturality of
  -- the absolute Frobenius, and the remaining equality proofs are irrelevant.
  have k : ∀ (g₁ g₂ : T'.left ⟶ T.left) (_ : g₁ = g₂) h₁ h₂ h₃ h₄,
      pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
        (f₁ := T.hom) (f₂ := T.hom) e g₁ (T'.hom ≫ S.frobenius p hS)
        (T'.hom ≫ S.frobenius p hS) h₁ h₂ =
      pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
        (f₁ := T.hom) (f₂ := T.hom) e g₂ (T'.hom ≫ S.frobenius p hS)
        (T'.hom ≫ S.frobenius p hS) h₃ h₄ := by
    rintro _ _ rfl _ _ _ _
    rfl
  exact (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
    (f₁ := T.hom) (f₂ := T.hom) e _ _ _ f.left _ _).trans ((k _ _ (frobenius_naturality _
      (Scheme.natCast_eq_zero_of_hom T.hom hS) f.left).symm _ _ _ _).trans
    (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e f.left _ _ (frobeniusOver hS T').left _ _).symm)

/-- Restricting the identification `h^* F_S^* M = h^* 𝟙^* F_S^* M`, read over `h ≫ F_S`, along
`f : T' ⟶ T` gives the same identification over `T'`. -/
lemma pullHom_pullHom_pullbackId_inv {T T' : Over S} (f : T' ⟶ T)
    (hF : f.left ≫ T.hom ≫ S.frobenius p hS = T'.hom ≫ S.frobenius p hS) :
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
        (f₁ := T.hom ≫ S.frobenius p hS) (f₂ := T.hom)
        (pullHom (F := modulesPseudofunctor) (M₁ := M)
          (M₂ := (pullback (S.frobenius p hS)).obj M) (f₁ := S.frobenius p hS) (f₂ := 𝟙 S)
          ((pullbackId S).inv.app _) T.hom (T.hom ≫ S.frobenius p hS) T.hom rfl
          (Category.comp_id _))
        f.left (T'.hom ≫ S.frobenius p hS) T'.hom hF (Over.w f) =
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
        (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) T'.hom
        (T'.hom ≫ S.frobenius p hS) T'.hom rfl (Category.comp_id _) := by
  -- Restricting along `T.hom` and then `f.left` is restricting along `T'.hom`; the remaining
  -- equality proofs are irrelevant.
  have k : ∀ (g₁ g₂ : T'.left ⟶ S) (_ : g₁ = g₂) h₁ h₂ h₃ h₄,
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
        (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) g₁
        (T'.hom ≫ S.frobenius p hS) T'.hom h₁ h₂ =
      pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
        (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) g₂
        (T'.hom ≫ S.frobenius p hS) T'.hom h₃ h₄ := by
    rintro _ _ rfl _ _ _ _
    rfl
  exact (pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M)
    (M₂ := (pullback (S.frobenius p hS)).obj M) (f₁ := S.frobenius p hS) (f₂ := 𝟙 S)
    ((pullbackId S).inv.app _) _ _ _ f.left _ _).trans (k _ _ (Over.w f) _ _ _ _)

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
  have e₁ := Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := (𝟙_ S.Modules : S.Modules))
    (M₃ := (pullback (S.frobenius p hS)).obj M) (f₁ := T.hom) (f₂ := T.hom ≫ S.frobenius p hS)
    (f₃ := T.hom)
    ((pullbackObjUnitIso T.hom).hom ≫ (pullbackObjUnitIso (T.hom ≫ S.frobenius p hS)).inv :
      (pullback T.hom).obj (𝟙_ S.Modules) ⟶
        (pullback (T.hom ≫ S.frobenius p hS)).obj (𝟙_ S.Modules))
    (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
      (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _) ≫
    pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
      (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) T.hom
      (T.hom ≫ S.frobenius p hS) T.hom rfl (Category.comp_id _))
    f.left T'.hom (T'.hom ≫ S.frobenius p hS) T'.hom (Over.w f) hF (Over.w f)
  have e₂ := Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
    (M₃ := (pullback (S.frobenius p hS)).obj M) (f₁ := T.hom ≫ S.frobenius p hS)
    (f₂ := T.hom ≫ S.frobenius p hS) (f₃ := T.hom)
    (pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := M)
      (f₁ := T.hom) (f₂ := T.hom) e (frobeniusOver hS T).left (T.hom ≫ S.frobenius p hS)
      (T.hom ≫ S.frobenius p hS) (Over.w _) (Over.w _))
    (pullHom (F := modulesPseudofunctor) (M₁ := M) (M₂ := (pullback (S.frobenius p hS)).obj M)
      (f₁ := S.frobenius p hS) (f₂ := 𝟙 S) ((pullbackId S).inv.app _) T.hom
      (T.hom ≫ S.frobenius p hS) T.hom rfl (Category.comp_id _))
    f.left (T'.hom ≫ S.frobenius p hS) (T'.hom ≫ S.frobenius p hS) T'.hom hF hF (Over.w f)
  refine e₁.trans ?_
  rw [pullHom_pullbackObjUnitIso _ _ _ _ _ (Over.w f) hF, e₂,
    pullHom_pullHom_frobeniusOver hS M f e hF, pullHom_pullHom_pullbackId_inv hS M f hF]
  delta frobeniusFrameHom
  -- The two sides differ only in the instance composing the three factors: that of the
  -- categories of `modulesPseudofunctor`, which is by definition that of `T'.left.Modules`.
  rfl

/-- `frobeniusFrameHom` turns multiplication by `r` into multiplication by `r ^ p`. -/
lemma frobeniusFrameHom_globalSectionsSmul_comp (T : Over S) (r : Γ(T.left, ⊤))
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    frobeniusFrameHom hS M T (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ (r ^ p) ≫ frobeniusFrameHom hS M T e := by
  delta frobeniusFrameHom
  -- `rw` does not see through the categories of `modulesPseudofunctor`, which are by definition
  -- categories of modules.
  erw [pullHom_globalSectionsSmul_comp]
  simp only [frobeniusOver, Over.homMk_left, frobenius_appTop_apply]
  exact ((congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ _) (globalSectionsSmul_naturality _ _).symm).trans (Category.assoc _ _ _))

section Torsor

variable {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S M]

/-- Pulling frames back along the absolute Frobenius commutes with restriction. -/
lemma frameSheafFrobenius_naturality {T T' : Over S} (f : T ⟶ T')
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

/-- **The frame torsor of `F_S^* M`.** Extending the frame torsor of an invertible sheaf `M` along
the `p`-th power map of `𝔾_m` gives the frame torsor of its pullback along the absolute
Frobenius. -/
def frameTorsorFrobeniusIso :
    (frameTorsor M hJ hZ).map (gmGrpPowHom hJ p) ≅
      frameTorsor ((pullback (S.frobenius p hS)).obj M) hJ hZ :=
  asIso (Sheaf.Torsor.mapLift (frameSheafFrobenius hS M) fun T g e ↦
    frameSheafFrobenius_hom_app_smul hS M T g e)

end Torsor

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry Scheme Modules

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **Pulling back along the absolute Frobenius is the `p`-th power on line bundles.** If the
prime `p` vanishes on `S`, then `F_S^* L ≅ L^{⊗p}` for every line bundle `L` on `S`. -/
theorem pullback_frobenius (a : LineBundleClass S) :
    pullback (S.frobenius p hS) a = a ^ p := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  refine frameTorsorClass_injective zariskiTopology_le_fpqcTopology le_rfl ?_
  rw [pullback_mk, ← mk_tensorPow, frameTorsorClass_mk, frameTorsorClass_mk,
    Sheaf.NonabelianH1.mk_eq_mk_iff]
  -- The underlying sheaf of `(InvertibleSheaf.pullback F_S).obj L` is by definition `F_S^* L`.
  exact ⟨(frameTorsorFrobeniusIso hS L.obj _ le_rfl).symm ≪≫ frameTorsorPowIso _ le_rfl L p⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
