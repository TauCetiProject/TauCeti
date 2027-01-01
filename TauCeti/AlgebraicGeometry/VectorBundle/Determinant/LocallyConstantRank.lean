/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.LocallyConstantRank

/-!
# The determinant of a vector bundle of locally constant rank

The rank of a finite locally free sheaf `E` on a scheme `X` is only locally constant: on a
disconnected scheme it may differ between components. Its determinant `det E` is the invertible
sheaf which over each open set `X_n = {x | rank E x = n}` is the top exterior power `⋀ⁿ E`.

It is the exterior power of `E` in the locally constant degree `rank E`
(`FiniteLocallyFreeSheaf.locallyConstantExteriorPower`), which has rank
`(rank E).choose (rank E) = 1` everywhere, so it is an invertible sheaf
`FiniteLocallyFreeSheaf.det E`. An isomorphism `E ≅ F` preserves the rank, so the determinant is a
functor `FiniteLocallyFreeSheaf.determinantCore X` on the core of the category of finite locally
free sheaves. On sheaves of constant rank `r` it agrees with the fixed-rank determinant
`FiniteLocallyFreeSheaf.determinant X r` (`FiniteLocallyFreeSheaf.detIsoDeterminant`).

## Main declarations

* `FiniteLocallyFreeSheaf.det`: the determinant `⋀^{rank E} E` of a finite locally free sheaf, an
  invertible sheaf;
* `FiniteLocallyFreeSheaf.determinantCore X`: the determinant as a functor on the core of the
  category of finite locally free sheaves;
* `FiniteLocallyFreeSheaf.detIsoDeterminant`: in constant rank `r`, `det E` is the fixed-rank
  determinant `⋀ʳ E`;
* `LineBundleClass.mk_det_congr`: isomorphic sheaves have the same determinant class;
* `LineBundleClass.mk_det_free`: a finite free sheaf has trivial determinant.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16
* F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves I:
  Preliminaries on det and Div*, Math. Scand. 39 (1976), Chapter I
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

noncomputable section

variable {X : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- The **determinant** `det E = ⋀^{rank E} E` of a finite locally free sheaf `E`: over each open
set where `E` has rank `n` it is the top exterior power `⋀ⁿ E`. It has rank `(rank E).choose
(rank E) = 1` everywhere, so it is an invertible sheaf. -/
def det (E : FiniteLocallyFreeSheaf X) : InvertibleSheaf X :=
  ⟨(AlgebraicGeometry.locallyConstantExteriorPower E.rank).obj E.obj,
    locallyConstantExteriorPower_obj_obj E.rank E ▸
      (isInvertible_iff_forall_rank_eq_one ((locallyConstantExteriorPower X E.rank).obj E)).2
        fun x ↦ by simp⟩

/-- The underlying sheaf of `det E` is `⋀^{rank E}` of the underlying `𝒪_X`-module of `E`. -/
@[simp]
lemma det_obj (E : FiniteLocallyFreeSheaf X) :
    (det E).obj = (AlgebraicGeometry.locallyConstantExteriorPower E.rank).obj E.obj :=
  (rfl)

/-- `⋀^r` of a composite, followed by transport along `r = r''`, is the composite of the
transported maps along `r = r'` and `r' = r''`. -/
private lemma locallyConstantExteriorPower_map_comp_comp_eqToHom
    {r r' r'' : LocallyConstant X ℕ} (h : r = r') (h' : r' = r'') (h'' : r = r'')
    {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) :
    (AlgebraicGeometry.locallyConstantExteriorPower r).map (φ ≫ ψ) ≫
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj P) h'') =
      ((AlgebraicGeometry.locallyConstantExteriorPower r).map φ ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj N) h)) ≫
        (AlgebraicGeometry.locallyConstantExteriorPower r').map ψ ≫
          eqToHom
            (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj P) h') := by
  subst h h'
  simp

/-- Between finite locally free sheaves of equal rank, the determinant map is the exterior
power at their common rank. -/
def detMap {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) (h : E.rank = F.rank) :
    det E ⟶ det F :=
  ObjectProperty.homMk <|
    (AlgebraicGeometry.locallyConstantExteriorPower E.rank).map φ.hom ≫
      eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj) h)

/-- The underlying morphism of a determinant map is the exterior-power map and rank transport. -/
@[simp]
theorem detMap_hom {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) (h : E.rank = F.rank) :
    (detMap φ h).hom = eqToHom (det_obj E) ≫
      (AlgebraicGeometry.locallyConstantExteriorPower E.rank).map φ.hom ≫
      eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj) h) ≫
      eqToHom (det_obj F).symm := by
  -- Both outer transports are reflexive on the defining exterior powers.
  let a := (AlgebraicGeometry.locallyConstantExteriorPower E.rank).map φ.hom ≫
    eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj) h)
  change a = 𝟙 _ ≫ (AlgebraicGeometry.locallyConstantExteriorPower E.rank).map φ.hom ≫
    eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj) h) ≫
    𝟙 _
  simp [a]

/-- Determinant maps preserve the identity. -/
@[simp]
theorem detMap_id (E : FiniteLocallyFreeSheaf X) : detMap (𝟙 E) rfl = 𝟙 (det E) := by
  ext1
  -- The rank identification is reflexive on the same bundle.
  change (AlgebraicGeometry.locallyConstantExteriorPower E.rank).map (𝟙 E.obj) ≫ 𝟙 _ = 𝟙 _
  simp

/-- Determinant maps compose along equal-rank morphisms. -/
@[reassoc]
theorem detMap_comp {E F G : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) (ψ : F ⟶ G)
    (h : E.rank = F.rank) (h' : F.rank = G.rank) :
    detMap (φ ≫ ψ) (h.trans h') = detMap φ h ≫ detMap ψ h' := by
  ext1
  simp only [detMap, ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom]
  exact locallyConstantExteriorPower_map_comp_comp_eqToHom h h' (h.trans h') φ.hom ψ.hom

/-- In a common presentation of equal ranks, a determinant map is the corresponding
exterior-power map conjugated by the rank identifications. -/
theorem detMap_hom_of_rank_eq {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F)
    {r : LocallyConstant X ℕ} (hE : E.rank = r) (hF : F.rank = r) :
    (detMap φ (hE.trans hF.symm)).hom =
      eqToHom (det_obj E) ≫
        eqToHom (congrArg
          (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj E.obj) hE) ≫
        (AlgebraicGeometry.locallyConstantExteriorPower r).map φ.hom ≫
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj)
          hF.symm) ≫ eqToHom (det_obj F).symm := by
  rw [detMap_hom]
  have h {a b c : LocallyConstant X ℕ} (ha : a = c) (hb : b = c)
      {M N : X.Modules} (k : M ⟶ N) :
      (AlgebraicGeometry.locallyConstantExteriorPower a).map k ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj N)
            (ha.trans hb.symm)) =
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj M) ha) ≫
          (AlgebraicGeometry.locallyConstantExteriorPower c).map k ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj N)
            hb.symm) := by
    subst a b
    simp
  simpa only [Category.assoc] using congrArg
    (fun k ↦ eqToHom (det_obj E) ≫ k ≫ eqToHom (det_obj F).symm) (h hE hF φ.hom)

/-- The morphism of determinants induced by an isomorphism `E ≅ F` in the core: `⋀^{rank E}` of
it, followed by the identification `⋀^{rank E} F = ⋀^{rank F} F` given by `rank E = rank F`. This
is the action of `determinantCore` on morphisms. -/
private def determinantCoreMap {E F : Core (FiniteLocallyFreeSheaf X)} (e : E ⟶ F) :
    det E.of ⟶ det F.of :=
  detMap e.iso.hom (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e.iso))

variable (X) in
/-- The determinant is functorial on the core of the category of finite locally free sheaves:
an isomorphism `E ≅ F` preserves the rank and induces the isomorphism
`⋀^{rank E} E ≅ ⋀^{rank E} F = ⋀^{rank F} F` of determinants. -/
def determinantCore : Core (FiniteLocallyFreeSheaf X) ⥤ InvertibleSheaf X where
  obj E := det E.of
  -- A named map keeps the transport proof out of the statements of the functor laws: inlined, it
  -- appears there as a separate auxiliary proof, and the kernel then needs far too long to check
  -- the equation lemma `determinantCore.eq_1` (which doc-gen4 asks for) outside the module system.
  map := determinantCoreMap
  map_id E := by
    simpa only [determinantCoreMap, coreCategory_id_iso, Iso.refl_hom] using detMap_id E.of
  map_comp {E F G} e f := by
    simpa only [determinantCoreMap, coreCategory_comp_iso, Iso.trans_hom] using detMap_comp
      e.iso.hom f.iso.hom
      (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e.iso))
      (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso f.iso))

/-- The determinant of an object of the core is `det` of the underlying finite locally free
sheaf. -/
@[simp]
lemma determinantCore_obj (E : Core (FiniteLocallyFreeSheaf X)) :
    (determinantCore X).obj E = det E.of :=
  (rfl)

/-- An isomorphism of finite locally free sheaves induces an isomorphism of their determinants. -/
def detCongr {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) : det E ≅ det F :=
  eqToIso (determinantCore_obj (Core.mk E)).symm ≪≫
    (determinantCore X).mapIso (Core.isoMk e) ≪≫
    eqToIso (determinantCore_obj (Core.mk F))

/-- The underlying determinant morphism is the map of the core functor, with object transports. -/
theorem detCongr_hom_hom {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    (detCongr e).hom.hom =
      eqToHom (congrArg (·.obj) (determinantCore_obj (Core.mk E)).symm) ≫
        ((determinantCore X).mapIso (Core.isoMk e)).hom.hom ≫
        eqToHom (congrArg (·.obj) (determinantCore_obj (Core.mk F))) := by
  unfold detCongr
  -- Both transports come from the reflexive object formula of the core determinant;
  -- the underlying maps of these transports are identities.
  rfl

/-- The inverse determinant congruence is the inverse map of the core functor. -/
theorem detCongr_inv_hom {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    (detCongr e).inv.hom =
      eqToHom (congrArg (·.obj) (determinantCore_obj (Core.mk F)).symm) ≫
        ((determinantCore X).mapIso (Core.isoMk e)).inv.hom ≫
        eqToHom (congrArg (·.obj) (determinantCore_obj (Core.mk E))) := by
  unfold detCongr
  -- As for `detCongr_hom_hom`, the two object transports are reflexive.
  rfl

/-- The congruence of the identity is the identity. -/
@[simp] theorem detCongr_refl (E : FiniteLocallyFreeSheaf X) :
    detCongr (Iso.refl E) = Iso.refl (det E) := by
  have h : Core.isoMk (Iso.refl E) = Iso.refl (Core.mk E) := by
    ext
    rfl
  simp [detCongr, h]

/-- Determinant congruence preserves composition of isomorphisms. -/
@[simp] theorem detCongr_trans {E F G : FiniteLocallyFreeSheaf X} (e : E ≅ F) (e' : F ≅ G) :
    detCongr (e ≪≫ e') = detCongr e ≪≫ detCongr e' := by
  have h : Core.isoMk (e ≪≫ e') = Core.isoMk e ≪≫ Core.isoMk e' := by
    ext
    rfl
  ext1
  simp [detCongr, h]

/-- Determinant congruence preserves inverse isomorphisms. -/
@[simp] theorem detCongr_symm {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    detCongr e.symm = (detCongr e).symm := by
  have h : Core.isoMk e.symm = (Core.isoMk e).symm := by
    ext
    rfl
  ext1
  simp [detCongr, h]

/-- The determinant acts on an isomorphism `E ≅ F` through `⋀^{rank E}`, followed by the
identification `⋀^{rank E} F = ⋀^{rank F} F` given by `rank E = rank F`. -/
@[simp]
lemma determinantCore_map_hom {E F : Core (FiniteLocallyFreeSheaf X)} (e : E ⟶ F) :
    ((determinantCore X).map e).hom =
      eqToHom (by rw [determinantCore_obj, det_obj]) ≫
        (AlgebraicGeometry.locallyConstantExteriorPower E.of.rank).map e.iso.hom.hom ≫
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.of.obj)
          (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e.iso))) ≫
        eqToHom (by rw [determinantCore_obj, det_obj]) :=
  -- The outer `eqToHom`s are identities; they only record `determinantCore_obj` and `det_obj`,
  -- which are not syntactic equalities outside this file.
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- The forward map of determinant congruence agrees with the equal-rank determinant map. -/
theorem detCongr_hom_eq_detMap {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) :
    (detCongr e).hom = detMap e.hom
      (rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e)) := by
  ext1
  rw [detCongr_hom_hom, Functor.mapIso_hom, determinantCore_map_hom, detMap_hom]
  simp only [Core.isoMk_hom_iso, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The determinant carries a commuting square with isomorphism comparisons to a square. -/
@[reassoc]
theorem detMap_naturality {A B C D : FiniteLocallyFreeSheaf X}
    {a : A ⟶ B} {b : C ⟶ D} {e : A ≅ C} {e' : B ≅ D}
    (ha : A.rank = B.rank) (hb : C.rank = D.rank) (h : a ≫ e'.hom = e.hom ≫ b) :
    detMap a ha ≫ (detCongr e').hom = (detCongr e).hom ≫ detMap b hb := by
  rw [detCongr_hom_eq_detMap, detCongr_hom_eq_detMap, ← detMap_comp, ← detMap_comp, h]

/-- On a sheaf `E` of constant rank `r`, the determinant `det E` is the fixed-rank determinant
`⋀ʳ E`. -/
def detIsoDeterminant {r : ℕ} (E : FixedRank X r) : det E.obj ≅ (determinant X r).obj E :=
  ObjectProperty.isoMk _ <| eqToIso (det_obj E.obj) ≪≫
    (AlgebraicGeometry.locallyConstantExteriorPowerIso E.obj.rank (FixedRank.rank_apply E)).app
      E.obj.obj ≪≫ eqToIso (determinant_obj_obj E).symm

/-- On underlying sheaves, `detIsoDeterminant` is `locallyConstantExteriorPowerIso`. -/
lemma detIsoDeterminant_hom_hom {r : ℕ} (E : FixedRank X r) :
    (detIsoDeterminant E).hom.hom =
      eqToHom (det_obj E.obj) ≫
        (AlgebraicGeometry.locallyConstantExteriorPowerIso E.obj.rank
          (FixedRank.rank_apply E)).hom.app E.obj.obj ≫
        eqToHom (determinant_obj_obj E).symm :=
  (rfl)

/-- The exterior-power comparison in constant degree is natural across a rank identification. -/
@[reassoc]
private theorem exteriorPowerIso_naturality_of_rank_eq {a b : LocallyConstant X ℕ} {n : ℕ}
    (h : a = b) (ha : ∀ x, a x = n) (hb : ∀ x, b x = n)
    {M N : X.Modules} (φ : M ⟶ N) :
    (AlgebraicGeometry.locallyConstantExteriorPower a).map φ ≫
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj N) h) ≫
        (AlgebraicGeometry.locallyConstantExteriorPowerIso b hb).hom.app N =
      (AlgebraicGeometry.locallyConstantExteriorPowerIso a ha).hom.app M ≫
        (SheafOfModules.exteriorPower X.sheaf n).map φ := by
  subst b
  simpa only [eqToHom_refl, Category.id_comp] using
    (AlgebraicGeometry.locallyConstantExteriorPowerIso a ha).hom.naturality φ

/-- The comparison between locally constant and fixed-rank determinants is natural. -/
@[reassoc]
theorem detIsoDeterminant_naturality {r : ℕ} {E F : FixedRank X r} (φ : E ⟶ F) :
    detMap φ.hom (LocallyConstant.ext fun x ↦ (FixedRank.rank_apply E x).trans
        (FixedRank.rank_apply F x).symm) ≫ (detIsoDeterminant F).hom =
      (detIsoDeterminant E).hom ≫ (determinant X r).map φ := by
  ext1
  let h : E.obj.rank = F.obj.rank := LocallyConstant.ext fun x ↦
    (FixedRank.rank_apply E x).trans (FixedRank.rank_apply F x).symm
  simp only [ObjectProperty.FullSubcategory.comp_hom, detMap_hom,
    detIsoDeterminant_hom_hom, determinant_map_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [exteriorPowerIso_naturality_of_rank_eq_assoc h (FixedRank.rank_apply E)
    (FixedRank.rank_apply F)]
  -- The fixed exterior power is expressed in the sheaf presentation of `X.Modules`.
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A determinant map built from object transport is itself object transport. -/
theorem detMap_eqToHom {E F : FiniteLocallyFreeSheaf X} (e : E = F) :
    detMap (eqToHom e) (congrArg rank e) = eqToHom (congrArg det e) := by
  subst F
  simp

end FiniteLocallyFreeSheaf

namespace InvertibleSheaf

/-- The determinant of the finite locally free sheaf underlying a line bundle is that line
bundle itself, since the underlying sheaf has rank one. -/
def detToFiniteLocallyFreeIso (L : InvertibleSheaf X) :
    FiniteLocallyFreeSheaf.det ((toFiniteLocallyFree X).obj L) ≅ L :=
  let E := (toFixedRankOne X).obj L
  eqToIso (congrArg FiniteLocallyFreeSheaf.det (toFixedRankOne_obj_obj X L).symm) ≪≫
    FiniteLocallyFreeSheaf.detIsoDeterminant E ≪≫
    ObjectProperty.isoMk _ ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso X).app E) ≪≫
      eqToIso (congrArg (·.obj) (toFixedRankOne_obj_obj X L)))

/-- The rank-one determinant isomorphism is the fixed-rank comparison followed by the
rank-one determinant isomorphism on underlying sheaves. -/
@[simp]
theorem detToFiniteLocallyFreeIso_hom_hom (L : InvertibleSheaf X) :
    (detToFiniteLocallyFreeIso L).hom.hom =
      eqToHom (congrArg (fun K ↦ (FiniteLocallyFreeSheaf.det K).obj)
        (toFixedRankOne_obj_obj X L).symm) ≫
      (FiniteLocallyFreeSheaf.detIsoDeterminant ((toFixedRankOne X).obj L)).hom.hom ≫
      ((FiniteLocallyFreeSheaf.determinantOneIso X).hom.app ((toFixedRankOne X).obj L)).hom ≫
      eqToHom (congrArg (·.obj) (toFixedRankOne_obj_obj X L)) := by
  unfold detToFiniteLocallyFreeIso
  simp

/-- The rank-one determinant comparison is natural in the line bundle. -/
@[reassoc]
theorem detToFiniteLocallyFreeIso_naturality {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    FiniteLocallyFreeSheaf.detMap ((toFiniteLocallyFree X).map φ)
        (LocallyConstant.ext fun x ↦ (rank_toFiniteLocallyFree_apply L x).trans
          (rank_toFiniteLocallyFree_apply M x).symm) ≫ (detToFiniteLocallyFreeIso M).hom =
      (detToFiniteLocallyFreeIso L).hom ≫ φ := by
  let A := toFixedRankOne X
  let ψ := A.map φ
  let eL := toFixedRankOne_obj_obj X L
  let eM := toFixedRankOne_obj_obj X M
  have hmap : (toFiniteLocallyFree X).map φ ≫ eqToHom eM.symm = eqToHom eL.symm ≫ ψ.hom := by
    rw [toFixedRankOne_map_hom]
    simp [eqToHom_trans_assoc]
  have hd := FiniteLocallyFreeSheaf.detMap_naturality
    (e := eqToIso eL.symm) (e' := eqToIso eM.symm)
    (LocallyConstant.ext fun x ↦ (rank_toFiniteLocallyFree_apply L x).trans
      (rank_toFiniteLocallyFree_apply M x).symm)
    (LocallyConstant.ext fun x ↦ (FiniteLocallyFreeSheaf.FixedRank.rank_apply (A.obj L) x).trans
      (FiniteLocallyFreeSheaf.FixedRank.rank_apply (A.obj M) x).symm) hmap
  simp only [FiniteLocallyFreeSheaf.detCongr_hom_eq_detMap, eqToIso.hom,
    FiniteLocallyFreeSheaf.detMap_eqToHom] at hd
  have h := FiniteLocallyFreeSheaf.detIsoDeterminant_naturality ψ
  have hn := (FiniteLocallyFreeSheaf.determinantOneIso X).hom.naturality ψ
  have hψ : ((FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree X 1).map ψ).hom ≫
      eqToHom (congrArg (·.obj) eM) =
      eqToHom (congrArg (·.obj) eL) ≫ φ.hom := by
    simp [FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree, ψ, A,
      toFixedRankOne_map_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.eqToHom_hom, Category.assoc, eqToHom_trans]
  ext1
  have hd' := congrArg (fun k ↦ k.hom) hd
  have h' := congrArg (fun k ↦ k.hom) h
  have hn' := congrArg (fun k ↦ k.hom) hn
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom] at hd' h'
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.comp_map,
    toFiniteLocallyFree_map_hom] at hn'
  simp only [ObjectProperty.FullSubcategory.comp_hom, detToFiniteLocallyFreeIso_hom_hom,
    Category.assoc]
  rw [reassoc_of% hd', reassoc_of% h', reassoc_of% hn', hψ]

end InvertibleSheaf

namespace LineBundleClass

open FiniteLocallyFreeSheaf

/-- The class of the determinant of a finite locally free sheaf depends only on the isomorphism
class of the underlying sheaf of modules. -/
theorem mk_det_congr {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    mk (det E) = mk (det F) :=
  mk_eq_mk_iff.2 ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (detCongr (ObjectProperty.isoMk _ e))⟩

/-- **A finite free sheaf has trivial determinant.** -/
@[simp]
theorem mk_det_free (I : Type u) [Finite I] : mk (det (free X I)) = 1 := by
  let e : I ≃ ULift.{u} (Fin (Nat.card I)) := (Finite.equivFin I).trans Equiv.ulift.symm
  rw [mk_det_congr (F := (FixedRank.free X (Nat.card I)).obj)
    (eqToIso (free_obj X I) ≪≫ _root_.SheafOfModules.freeFunctor.mapIso e.toIso ≪≫
      eqToIso (by rw [FixedRank.free_obj, free_obj, _root_.SheafOfModules.freeFunctor_obj])),
    ← mk_trivial, mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (detIsoDeterminant (FixedRank.free X _) ≪≫ determinantFreeIso X _)⟩

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
