/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.CategoryTheory.Sites.Descent.PullHomMapObj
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
  bundle `L`, and `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_iterateFrobenius`:
  `(F_S^n)^* L ≅ L^{⊗pⁿ}` for its iterates.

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

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

variable (M : S.Modules)

/-- A morphism `e : h^* 𝒪_S ⟶ h^* M` over an `S`-scheme `h : T ⟶ S`, pulled back along the absolute
Frobenius `F_T` and read as a morphism `h^* 𝒪_S ⟶ h^* F_S^* M` through `F_T ≫ h = h ≫ F_S`
(`CategoryTheory.Pseudofunctor.pullHomMapObj`) and `𝒪_S ≅ F_S^* 𝒪_S`. -/
def frobeniusFrameHom (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    (pullback T.hom).obj (𝟙_ S.Modules) ⟶
      (pullback T.hom).obj ((pullback (S.frobenius p hS)).obj M) :=
  (pullback T.hom).map (pullbackObjUnitIso (S.frobenius p hS)).inv ≫
    Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := (𝟙_ S.Modules : S.Modules))
      (N := M) (f₁ := T.hom) (f₂ := T.hom) (S.frobenius p hS) e
      (T.left.frobenius p (natCast_eq_zero_of_hom T.hom hS)) T.hom T.hom
      (frobenius_naturality _ hS T.hom) (frobenius_naturality _ hS T.hom)

/-- `frobeniusFrameHom` is the identification `h^* 𝒪_S ≅ h^* F_S^* 𝒪_S`, then the pullback of `e`
along `F_T`, read as a morphism `h^* F_S^* 𝒪_S ⟶ h^* F_S^* M`. -/
lemma frobeniusFrameHom_def (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    frobeniusFrameHom hS M T e =
      (pullback T.hom).map (pullbackObjUnitIso (S.frobenius p hS)).inv ≫
        Pseudofunctor.pullHomMapObj (F := modulesPseudofunctor) (M := (𝟙_ S.Modules : S.Modules))
          (N := M) (f₁ := T.hom) (f₂ := T.hom) (S.frobenius p hS) e
          (T.left.frobenius p (natCast_eq_zero_of_hom T.hom hS)) T.hom T.hom
          (frobenius_naturality _ hS T.hom) (frobenius_naturality _ hS T.hom) :=
  (rfl)

/-- A frame `e : h^* 𝒪_S ≅ h^* M` over an `S`-scheme `h : T ⟶ S`, pulled back along the absolute
Frobenius of `T`, as a frame of `F_S^* M` over `h`. -/
def frobeniusFrameIso (T : Over S)
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ≅ (pullback T.hom).obj M) :
    (pullback T.hom).obj (𝟙_ S.Modules) ≅
      (pullback T.hom).obj ((pullback (S.frobenius p hS)).obj M) :=
  (pullback T.hom).mapIso (pullbackObjUnitIso (S.frobenius p hS)).symm ≪≫
    Pseudofunctor.pullHomMapObjIso (F := modulesPseudofunctor) (M := (𝟙_ S.Modules : S.Modules))
      (N := M) (f₁ := T.hom) (f₂ := T.hom) (S.frobenius p hS) e
      (T.left.frobenius p (natCast_eq_zero_of_hom T.hom hS)) T.hom T.hom
      (frobenius_naturality _ hS T.hom) (frobenius_naturality _ hS T.hom)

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
  -- Restrict the two factors separately. The second factors are both `e` restricted along a
  -- morphism `T'.left ⟶ T.left`; these agree by naturality of the absolute Frobenius.
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := (𝟙_ S.Modules : S.Modules)) (M₂ := (pullback (S.frobenius p hS)).obj (𝟙_ S.Modules))
    (M₃ := (pullback (S.frobenius p hS)).obj M) (f₁ := T.hom) (f₂ := T.hom) (f₃ := T.hom)
    _ _ f.left T'.hom T'.hom T'.hom (Over.w f) (Over.w f) (Over.w f)).trans
    (congrArg₂ (· ≫ ·) (Pseudofunctor.pullHom_map (F := modulesPseudofunctor) _ T.hom f.left
      T'.hom (Over.w f)) ?_)
  exact ((Pseudofunctor.pullHom_pullHomMapObj _ _ _ _ _ _ _ _ _ _ (Over.w f) (Over.w f)).trans
    (by simp only [frobenius_naturality _ (natCast_eq_zero_of_hom T.hom hS) f.left])).trans
    (Pseudofunctor.pullHomMapObj_pullHom _ _ _ _ _ _ _ _ _ _).symm

/-- `frobeniusFrameHom` turns multiplication by `r` into multiplication by `r ^ p`. -/
lemma frobeniusFrameHom_globalSectionsSmul_comp (T : Over S) (r : Γ(T.left, ⊤))
    (e : (pullback T.hom).obj (𝟙_ S.Modules) ⟶ (pullback T.hom).obj M) :
    frobeniusFrameHom hS M T (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ (r ^ p) ≫ frobeniusFrameHom hS M T e := by
  have key {A B C D : T.left.Modules} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (s : Γ(T.left, ⊤)) :
      a ≫ (globalSectionsSmul B s ≫ b) ≫ c = globalSectionsSmul A s ≫ a ≫ b ≫ c := by
    rw [Category.assoc, ← globalSectionsSmul_naturality_assoc]
  rw [frobeniusFrameHom_def, frobeniusFrameHom_def,
    ← frobenius_appTop_apply (natCast_eq_zero_of_hom T.hom hS)]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (globalSectionsSmul_naturality_assoc _ _ _).symm
  -- Multiplication by `r` restricts along `F_T` to multiplication by `F_T^♯ r = r ^ p`.
  exact ((Pseudofunctor.pullHomMapObj_def _ _ _ _ _ _ _).trans
    (congrArg (_ ≫ · ≫ _) (pullHom_globalSectionsSmul_comp r e _ _ _ _ _))).trans
    ((key _ _ _ _).trans (congrArg (_ ≫ ·) (Pseudofunctor.pullHomMapObj_def _ _ _ _ _ _ _).symm))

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

end Torsor

section Invertible

variable {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
  [HasWeakSheafify (J.over S) (Type u)] [(J.over S).WEqualsLocallyBijective (Type u)]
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

end Invertible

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

/-- Pulling back along the `n`-fold absolute Frobenius is the `p ^ n`-th power on line bundles. -/
@[simp]
theorem pullback_iterateFrobenius (n : ℕ) (a : LineBundleClass S) :
    pullback (S.iterateFrobenius p hS n) a = a ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterateFrobenius_succ, ← pullback_comp, pullback_frobenius, pullback_pow, ih, ← pow_mul,
      ← pow_succ]

end TauCeti.AlgebraicGeometry.LineBundleClass
