/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Filtered.Presheaf
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Morphisms of quasi-coherent modules on inverse limits with finite affine covers

Consider a cofiltered inverse system of schemes affine over a base with a finite affine
open cover. A morphism out of a finitely presented source on the limit descends to a stage
if the pairwise overlaps of the cover are affine. Two morphisms out of a finite-type source
that agree on the limit agree at a later stage, with no condition on the overlaps.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open Limits hiding pullback
open TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace CategoryTheory.Functor

noncomputable section

section AffineRestrictions

open Scheme.Modules

variable {S : Scheme.{u}} (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)

private abbrev homPresheaf : (Over S)ᵒᵖ ⥤ Type u := qcohPseudofunctor.presheafHom M N

private theorem homPresheaf_map_hom {U V : Over S} (f : U ⟶ V)
    (x : (homPresheaf M N).obj (op V)) :
    let e := pullbackComp f.left V.hom ≪≫ pullbackCongr f.w
    ((homPresheaf M N).map f.op x).hom =
      e.inv.app M.obj ≫ (pullback f.left).map x.hom ≫ e.hom.app N.obj :=
  qcohPseudofunctor_pullHom_hom_eq (L := M) (M := N) x _ _ _ f.w f.w

private theorem homPresheaf_map_eq_iff {U V : Over S} (f : U ⟶ V)
    (x y : (homPresheaf M N).obj (op V)) :
    (homPresheaf M N).map f.op x = (homPresheaf M N).map f.op y ↔
      (pullback f.left).map x.hom = (pullback f.left).map y.hom := by
  let e := pullbackComp f.left V.hom ≪≫ pullbackCongr f.w
  let eM := e.app M.obj
  let eN := e.app N.obj
  constructor
  · intro h
    have h' := (homPresheaf_map_hom M N f x).symm.trans
      ((congrArg (·.hom) h).trans (homPresheaf_map_hom M N f y))
    have he : (eM.inv ≫ (pullback f.left).map x.hom) ≫ eN.hom =
        (eM.inv ≫ (pullback f.left).map y.hom) ≫ eN.hom := by
      simpa only [Category.assoc] using! h'
    exact (cancel_epi eM.inv).1 ((cancel_mono eN.hom).1 he)
  · intro h
    apply ObjectProperty.hom_ext
    exact (homPresheaf_map_hom M N f x).trans
      ((congrArg (fun z ↦ e.inv.app M.obj ≫ z ≫ e.hom.app N.obj) h).trans
        (homPresheaf_map_hom M N f y).symm)

variable {I : Type u} [Category.{u} I] [IsFiltered I]
  (D : Iᵒᵖ ⥤ Over S) [∀ j, IsAffine (D.obj j).left] (c : Cone D)
  (hc : IsLimit ((Over.forget S).mapCone c)) (i : I)

include hc in
private theorem exists_homPresheaf_eq_of_affine_limit [M.obj.IsFiniteType]
    {x y : (homPresheaf M N).obj (op (D.obj (op i)))}
    (h : (homPresheaf M N).map (c.π.app (op i)).op x =
      (homPresheaf M N).map (c.π.app (op i)).op y) :
    ∃ (j : I) (a : i ⟶ j),
      (homPresheaf M N).map (D.map a.op).op x =
        (homPresheaf M N).map (D.map a.op).op y := by
  have (j : Iᵒᵖ) : IsAffine ((D ⋙ Over.forget S).obj j) :=
    inferInstanceAs (IsAffine (D.obj j).left)
  have : M.obj.IsQuasicoherent := M.property
  have : N.obj.IsQuasicoherent := N.property
  let f := (D.obj (op i)).hom
  have : ((pullback f).obj M.obj).IsFiniteType := isFiniteType_pullback f M.obj
  have : ((pullback f).obj M.obj).IsQuasicoherent := isQuasicoherent_pullback f M.obj
  have : ((pullback f).obj N.obj).IsQuasicoherent := isQuasicoherent_pullback f N.obj
  obtain ⟨j, a, ha⟩ := exists_hom_eq_of_affine_limit (D ⋙ Over.forget S)
    ((Over.forget S).mapCone c) hc i (M := (pullback f).obj M.obj)
    (N := (pullback f).obj N.obj) ((homPresheaf_map_eq_iff M N _ x y).1 h)
  exact ⟨j, a, (homPresheaf_map_eq_iff M N _ x y).2 ha⟩

/-- Recovering a section after a change of base commutes with a commuting square in a slice. -/
private theorem recover_over_map {T : Scheme.{u}} (q : T ⟶ S)
    {L K : Over T} {V W : Over S}
    (eL : (Over.map q).obj L ≅ V) (eK : (Over.map q).obj K ≅ W)
    (t : L ⟶ K) (p : V ⟶ W)
    (w : p ≫ eK.inv = eL.inv ≫ (Over.map q).map t)
    (x : (homPresheaf M N).obj (op V))
    (y : (homPresheaf ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj M)
      ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj N)).obj (op K))
    (h : (homPresheaf ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj M)
      ((qcohPseudofunctor.map q.op.toLoc).toFunctor.obj N)).map t.op y =
        (qcohPseudofunctor.overMapCompPresheafHomIso M N q).hom.app (op L)
          ((homPresheaf M N).map eL.hom.op x)) :
    (homPresheaf M N).map p.op ((homPresheaf M N).map eK.inv.op
      ((qcohPseudofunctor.overMapCompPresheafHomIso M N q).inv.app (op K) y)) = x := by
  let P := homPresheaf M N
  let e := qcohPseudofunctor.overMapCompPresheafHomIso M N q
  have hn := e.inv.naturality_apply t.op y
  -- Write the inverse comparison's naturality using the actual slice morphisms.
  change _ = P.map ((Over.map q).map t).op (e.inv.app (op K) y) at hn
  -- Expose the common presheaf and comparison used in the naturality equation.
  change P.map p.op (P.map eK.inv.op (e.inv.app (op K) y)) = x
  rw [← P.map_comp_apply, ← op_comp, w, op_comp, P.map_comp_apply, ← hn, h]
  -- Regard the comparison at the limit object as an isomorphism of types.
  change P.map eL.inv.op ((e.app (op L)).inv ((e.app (op L)).hom (P.map eL.hom.op x))) = x
  rw [Iso.hom_inv_id_apply]
  rw [← P.map_comp_apply, ← op_comp, eL.inv_hom_id, op_id, P.map_id_apply]

include hc in
private theorem exists_homPresheaf_lift_of_affine_limit [M.obj.IsFinitePresentation]
    (x : (homPresheaf M N).obj (op c.pt)) :
    ∃ (j : I) (_ : i ⟶ j) (y : (homPresheaf M N).obj (op (D.obj (op j)))),
      (homPresheaf M N).map (c.π.app (op j)).op y = x := by
  let f := (D.obj (op i)).hom
  let P := homPresheaf M N
  let e := qcohPseudofunctor.overMapCompPresheafHomIso M N f
  let L := Over.mk (c.π.app (op i)).left
  let eL : (Over.map f).obj L ≅ c.pt :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (c.π.app (op i)).w.symm)
  let x' := e.hom.app (op L) (P.map eL.hom.op x)
  have (j : Iᵒᵖ) : IsAffine ((D ⋙ Over.forget S).obj j) :=
    inferInstanceAs (IsAffine (D.obj j).left)
  have : M.obj.IsQuasicoherent := M.property
  have : N.obj.IsQuasicoherent := N.property
  have : ((pullback f).obj M.obj).IsFinitePresentation := isFinitePresentation_pullback f M.obj
  have : ((pullback f).obj N.obj).IsQuasicoherent := isQuasicoherent_pullback f N.obj
  obtain ⟨j, a, y, hy⟩ := exists_hom_of_affine_limit (D ⋙ Over.forget S)
    ((Over.forget S).mapCone c) hc i (M := (pullback f).obj M.obj)
    (N := (pullback f).obj N.obj) x'.hom
  let K := Over.mk (D.map a.op).left
  let eK : (Over.map f).obj K ≅ D.obj (op j) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (D.map a.op).w.symm)
  let t : L ⟶ K := Over.homMk (c.π.app (op j)).left
    (congrArg Over.Hom.left (c.w a.op))
  let M' := (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj M
  let N' := (qcohPseudofunctor.map f.op.toLoc).toFunctor.obj N
  -- The quasicoherent pullback functor has the native module pullback as its underlying object.
  let y' : (homPresheaf M' N').obj (op K) := ObjectProperty.homMk y
  have ht : c.π.app (op j) ≫ eK.inv = eL.inv ≫ (Over.map f).map t := by
    ext
    -- Both comparison isomorphisms act by the identity on the underlying schemes.
    change (c.π.app (op j)).left ≫ 𝟙 _ = 𝟙 _ ≫ (c.π.app (op j)).left
    simp only [Category.comp_id, Category.id_comp]
  refine ⟨j, a, P.map eK.inv.op (e.inv.app (op K) y'), ?_⟩
  refine recover_over_map M N f eL eK t _ ht x y' ?_
  apply ObjectProperty.hom_ext
  -- The slice maps were built from the very cone legs used in the affine factorization.
  refine (homPresheaf_map_hom M' N' t y').trans ?_
  let e' := pullbackComp (c.π.app (op j)).left (D.map a.op).left ≪≫
    pullbackCongr (congrArg Over.Hom.left (c.w a.op))
  -- These slice maps are the underlying scheme maps of the cone and diagram.
  have he : pullbackComp t.left K.hom ≪≫ pullbackCongr t.w = e' := rfl
  -- The affine lift uses the same underlying modules as M' and N'.
  have hy' : (pullback t.left).map y ≫ e'.hom.app N'.obj =
      e'.hom.app M'.obj ≫ x'.hom := hy
  rw [he]
  exact (congrArg (fun z ↦ e'.inv.app M'.obj ≫ z) hy').trans
    (Iso.inv_hom_id_app_assoc e' _ _)

end AffineRestrictions

section Charts

variable {S X Y : Scheme.{u}} (r : X ⟶ S)

private abbrev chart : Over S ⥤ Over S := Over.pullback r ⋙ Over.map r

private theorem isAffine_chart_obj (U : Over S) [IsAffineHom U.hom] [IsAffine X] :
    IsAffine ((chart r).obj U).left := by
  -- The chart is a pullback of the affine morphism `U.hom` over the affine scheme `X`.
  change IsAffine (Limits.pullback U.hom r)
  infer_instance

private abbrev chartProjection : chart r ⟶ 𝟭 (Over S) := (Over.mapPullbackAdj r).counit

/-- A map between charts over the fixed base induces a map between their base changes. -/
private def chartMap (s : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ s = r) : chart r ⟶ chart s where
  app U := Over.homMk (Limits.pullback.map U.hom r U.hom s (𝟙 _) f (𝟙 _)
    (by simp) (by simpa using hf.symm)) (by simp [Category.assoc, hf])
  naturality _ _ g := by
    ext
    apply Limits.pullback.hom_ext <;> simp [chart, Category.assoc]

@[reassoc]
private theorem chartMap_projection (s : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ s = r) (U : Over S) :
    (chartMap r s f hf).app U ≫ (chartProjection s).app U = (chartProjection r).app U := by
  ext
  simp [chartMap, chartProjection]

variable {I : Type u} [Category.{u} I] [IsFiltered I] {D : Iᵒᵖ ⥤ Over S}

private def isLimit_chart (c : Cone D) (hc : IsLimit ((Over.forget S).mapCone c)) :
    IsLimit ((Over.forget S).mapCone ((chart r).mapCone c)) := by
  haveI : IsConnected Iᵒᵖ := IsCofiltered.isConnected _
  have hc' : IsLimit c := isLimitOfReflects (Over.forget S) hc
  -- Postcomposition retains the underlying pullback scheme and the cone maps.
  change IsLimit ((Over.forget X).mapCone ((Over.pullback r).mapCone c))
  exact isLimitOfPreserves (Over.forget X) (isLimitOfPreserves (Over.pullback r) hc')

open Scheme.Modules

variable (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (U : Over S)
  (𝒰 : S.OpenCover.{u})

private theorem isSheafFor_chartProjections :
    (Presieve.ofArrows (fun i ↦ (chart (𝒰.f i)).obj U)
      (fun i ↦ (chartProjection (𝒰.f i)).app U)).IsSheafFor (homPresheaf M N) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    (Pseudofunctor.IsPrestack.isSheaf (F := qcohPseudofunctor) Scheme.fpqcTopology M N)
  exact h.isSheafFor_ofArrows_over (fun i ↦ (chartProjection (𝒰.f i)).app U)
    (Scheme.zariskiTopology_le_fpqcTopology _
      (Scheme.Cover.mem_grothendieckTopology (𝒰.pullback₁ U.hom)))

end Charts

section Global

open Scheme.Modules

variable {I : Type u} [Category.{u} I] [IsFiltered I] {S : Scheme.{u}}
  (𝒰 : S.OpenCover.{u}) [Finite 𝒰.I₀]
  (D : Iᵒᵖ ⥤ Over S) [∀ j, IsAffineHom (D.obj j).hom]
  (c : Cone D) (hc : IsLimit ((Over.forget S).mapCone c)) (i : I)
  (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)

omit [Finite 𝒰.I₀] in
private theorem homPresheaf_ext_on_cover {U : Over S} {x y : (homPresheaf M N).obj (op U)}
    (h : ∀ a, (homPresheaf M N).map ((chartProjection (𝒰.f a)).app U).op x =
      (homPresheaf M N).map ((chartProjection (𝒰.f a)).app U).op y) : x = y :=
  ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible _ _).mp
    (isSheafFor_chartProjections M N U 𝒰)).1 (Subtype.ext (funext h))

include hc in
/-- Equality of maps of pulled back quasi-coherent modules, out of a finite type source, is
detected at a later stage when each stage is affine over the base and the base has a finite
affine open cover. Affineness of the overlaps is not needed.
See [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_hom_eq_of_finite_affine_cover_limit [∀ a, IsAffine (𝒰.X a)] [M.obj.IsFiniteType]
    {x y : (qcohPseudofunctor.presheafHom M N).obj (op (D.obj (op i)))}
    (h : (qcohPseudofunctor.presheafHom M N).map (c.π.app (op i)).op x =
      (qcohPseudofunctor.presheafHom M N).map (c.π.app (op i)).op y) :
    ∃ (j : I) (a : i ⟶ j),
      (qcohPseudofunctor.presheafHom M N).map (D.map a.op).op x =
        (qcohPseudofunctor.presheafHom M N).map (D.map a.op).op y := by
  let P := homPresheaf M N
  let E (a : 𝒰.I₀) := D ⋙ chart (𝒰.f a)
  have (a : 𝒰.I₀) (j : Iᵒᵖ) : IsAffine ((E a).obj j).left :=
    isAffine_chart_obj (𝒰.f a) (D.obj j)
  let x' (a : 𝒰.I₀) := P.map ((chartProjection (𝒰.f a)).app (D.obj (op i))).op x
  let y' (a : 𝒰.I₀) := P.map ((chartProjection (𝒰.f a)).app (D.obj (op i))).op y
  have he (a : 𝒰.I₀) := exists_homPresheaf_eq_of_affine_limit M N (E a)
    ((chart (𝒰.f a)).mapCone c) (isLimit_chart (𝒰.f a) c hc) i (x := x' a) (y := y' a) (by
      -- The cone leg on the chart is the chart functor applied to the original leg.
      change P.map ((chart (𝒰.f a)).map (c.π.app (op i))).op (x' a) =
        P.map ((chart (𝒰.f a)).map (c.π.app (op i))).op (y' a)
      dsimp only [x', y']
      rw [P.map_natTrans_naturality (chartProjection (𝒰.f a)),
        P.map_natTrans_naturality (chartProjection (𝒰.f a))]
      exact congrArg (P.map ((chartProjection (𝒰.f a)).app c.pt).op) h)
  obtain ⟨j, b, hb⟩ := exists_common_equalities P E i x' y' he
  refine ⟨j, b, homPresheaf_ext_on_cover 𝒰 M N fun a ↦ ?_⟩
  exact (P.map_natTrans_naturality (chartProjection (𝒰.f a)) (D.map b.op) x).symm.trans
    ((hb a).trans (P.map_natTrans_naturality (chartProjection (𝒰.f a)) (D.map b.op) y))

private abbrev overlap (a b : 𝒰.I₀) : Limits.pullback (𝒰.f a) (𝒰.f b) ⟶ S :=
  Limits.pullback.fst _ _ ≫ 𝒰.f a

private abbrev overlapFst (a b : 𝒰.I₀) : chart (overlap 𝒰 a b) ⟶ chart (𝒰.f a) :=
  chartMap _ _ (Limits.pullback.fst _ _) rfl

private abbrev overlapSnd (a b : 𝒰.I₀) : chart (overlap 𝒰 a b) ⟶ chart (𝒰.f b) :=
  chartMap _ _ (Limits.pullback.snd _ _) Limits.pullback.condition.symm

omit [Finite 𝒰.I₀] in
private theorem compatible_of_overlap (P : (Over S)ᵒᵖ ⥤ Type u) (U : Over S)
    (x : ∀ a, P.obj (op ((chart (𝒰.f a)).obj U)))
    (hx : ∀ a b, P.map ((overlapFst 𝒰 a b).app U).op (x a) =
      P.map ((overlapSnd 𝒰 a b).app U).op (x b)) :
    Presieve.Arrows.Compatible P (fun a ↦ (chartProjection (𝒰.f a)).app U) x := by
  intro a b V g h eq
  have eq' : g.left ≫ Limits.pullback.fst _ _ = h.left ≫ Limits.pullback.fst _ _ :=
    congrArg Over.Hom.left eq
  have hg : g.left ≫ Limits.pullback.snd U.hom (𝒰.f a) ≫ 𝒰.f a = V.hom := g.w
  have hh : h.left ≫ Limits.pullback.snd U.hom (𝒰.f b) ≫ 𝒰.f b = V.hom := h.w
  let k : V.left ⟶ Limits.pullback (𝒰.f a) (𝒰.f b) :=
    Limits.pullback.lift (g.left ≫ Limits.pullback.snd _ _) (h.left ≫ Limits.pullback.snd _ _)
      (by simpa only [Category.assoc] using hg.trans hh.symm)
  have hk : k ≫ overlap 𝒰 a b = (g.left ≫ Limits.pullback.snd _ _) ≫ 𝒰.f a :=
    Limits.pullback.lift_fst_assoc _ _ _ _
  let l : V ⟶ (chart (overlap 𝒰 a b)).obj U :=
    Over.homMk (Limits.pullback.lift (g.left ≫ Limits.pullback.fst _ _) k (by
      rw [hk, Category.assoc, Category.assoc, Limits.pullback.condition])) (by
        -- The structure map of the overlap chart is the second projection followed by `overlap`.
        change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ ≫ overlap 𝒰 a b = V.hom
        rw [Limits.pullback.lift_snd_assoc]
        exact hk.trans (by simpa only [Category.assoc] using hg))
  have hl : l ≫ (overlapFst 𝒰 a b).app U = g := by
    ext
    apply Limits.pullback.hom_ext <;> simp [l, k, chartMap, Category.assoc]
  have hr : l ≫ (overlapSnd 𝒰 a b).app U = h := by
    ext
    apply Limits.pullback.hom_ext
    · simpa [l, chartMap, Category.assoc] using eq'
    · simp [l, k, chartMap, Category.assoc]
  rw [← hl, ← hr, op_comp, op_comp, P.map_comp_apply, P.map_comp_apply, hx]

include hc in
/-- At a later stage the local lifts of a single limit map agree on every overlap. -/
private theorem exists_compatible_chart_lifts
    [∀ a b, IsAffine (Limits.pullback (𝒰.f a) (𝒰.f b))] [M.obj.IsFiniteType]
    {x : (homPresheaf M N).obj (op c.pt)}
    (y : ∀ a, (homPresheaf M N).obj (op ((chart (𝒰.f a)).obj (D.obj (op i)))))
    (hy : ∀ a, (homPresheaf M N).map ((chart (𝒰.f a)).map (c.π.app (op i))).op (y a) =
      (homPresheaf M N).map ((chartProjection (𝒰.f a)).app c.pt).op x) :
    ∃ (k : I) (b : i ⟶ k),
      Presieve.Arrows.Compatible (homPresheaf M N)
        (fun a ↦ (chartProjection (𝒰.f a)).app (D.obj (op k)))
        (fun a ↦ (homPresheaf M N).map ((chart (𝒰.f a)).map (D.map b.op)).op (y a)) := by
  let P := homPresheaf M N
  let R (ab : 𝒰.I₀ × 𝒰.I₀) := D ⋙ chart (overlap 𝒰 ab.1 ab.2)
  let Q (ab : 𝒰.I₀ × 𝒰.I₀) := (chart (overlap 𝒰 ab.1 ab.2)).mapCone c
  have (ab : 𝒰.I₀ × 𝒰.I₀) (k : Iᵒᵖ) : IsAffine ((R ab).obj k).left :=
    isAffine_chart_obj (overlap 𝒰 ab.1 ab.2) (D.obj k)
  let U := D.obj (op i)
  let z₁ (ab : 𝒰.I₀ × 𝒰.I₀) := P.map ((overlapFst 𝒰 ab.1 ab.2).app U).op (y ab.1)
  let z₂ (ab : 𝒰.I₀ × 𝒰.I₀) := P.map ((overlapSnd 𝒰 ab.1 ab.2).app U).op (y ab.2)
  have hz (ab : 𝒰.I₀ × 𝒰.I₀) := exists_homPresheaf_eq_of_affine_limit M N (R ab) (Q ab)
    (isLimit_chart (overlap 𝒰 ab.1 ab.2) c hc) i (x := z₁ ab) (y := z₂ ab) (by
      let η₁ := overlapFst 𝒰 ab.1 ab.2
      let η₂ := overlapSnd 𝒰 ab.1 ab.2
      let p : c.pt ⟶ D.obj (op i) := c.π.app (op i)
      -- Express chart restrictions along the limit leg before applying naturality.
      change P.map ((chart (overlap 𝒰 ab.1 ab.2)).map p).op (P.map (η₁.app U).op (y ab.1)) =
        P.map ((chart (overlap 𝒰 ab.1 ab.2)).map p).op (P.map (η₂.app U).op (y ab.2))
      rw [P.map_natTrans_naturality η₁, P.map_natTrans_naturality η₂, hy ab.1, hy ab.2]
      rw [← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp]
      rw [chartMap_projection, chartMap_projection])
  obtain ⟨k, b, hb⟩ := exists_common_equalities P R i z₁ z₂ hz
  refine ⟨k, b, compatible_of_overlap 𝒰 P (D.obj (op k)) _ fun a₁ a₂ ↦ ?_⟩
  have h := hb (a₁, a₂)
  -- Express the overlap transition as the overlap functor applied to the stage transition.
  change P.map ((chart (overlap 𝒰 a₁ a₂)).map (D.map b.op)).op
      (P.map ((overlapFst 𝒰 a₁ a₂).app U).op (y a₁)) =
    P.map ((chart (overlap 𝒰 a₁ a₂)).map (D.map b.op)).op
      (P.map ((overlapSnd 𝒰 a₁ a₂).app U).op (y a₂)) at h
  rw [P.map_natTrans_naturality (overlapFst 𝒰 a₁ a₂),
    P.map_natTrans_naturality (overlapSnd 𝒰 a₁ a₂)] at h
  exact h

include hc in
/-- A morphism between the pullbacks of two quasi-coherent modules to an inverse limit
descends to a stage when its source is finitely presented and the base has a finite affine
open cover with affine pairwise overlaps. Each stage is affine over the base. The recovery
equation uses the presheaf of morphisms, so it includes the canonical pullback comparison.
See [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_hom_of_finite_affine_cover_limit [∀ a, IsAffine (𝒰.X a)]
    [∀ a b, IsAffine (Limits.pullback (𝒰.f a) (𝒰.f b))] [M.obj.IsFinitePresentation]
    (x : (qcohPseudofunctor.presheafHom M N).obj (op c.pt)) :
    ∃ (j : I) (_ : i ⟶ j) (y : (qcohPseudofunctor.presheafHom M N).obj (op (D.obj (op j)))),
      (qcohPseudofunctor.presheafHom M N).map (c.π.app (op j)).op y = x := by
  let P := homPresheaf M N
  let E (a : 𝒰.I₀) := D ⋙ chart (𝒰.f a)
  let C (a : 𝒰.I₀) := (chart (𝒰.f a)).mapCone c
  have (a : 𝒰.I₀) (j : Iᵒᵖ) : IsAffine ((E a).obj j).left :=
    isAffine_chart_obj (𝒰.f a) (D.obj j)
  let x' (a : 𝒰.I₀) := P.map ((chartProjection (𝒰.f a)).app c.pt).op x
  have hx (a : 𝒰.I₀) := exists_homPresheaf_lift_of_affine_limit M N (E a) (C a)
    (isLimit_chart (𝒰.f a) c hc) i (x' a)
  obtain ⟨j, d, y, hy⟩ := exists_common_lifts P E C i x' hx
  obtain ⟨k, b, hcompat⟩ := exists_compatible_chart_lifts 𝒰 D c hc j M N y hy
  let y' (a : 𝒰.I₀) := P.map ((E a).map b.op).op (y a)
  obtain ⟨z, hz, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    (isSheafFor_chartProjections M N (D.obj (op k)) 𝒰) y' hcompat
  refine ⟨k, d ≫ b, z, homPresheaf_ext_on_cover 𝒰 M N fun a ↦ ?_⟩
  refine (P.map_natTrans_naturality (chartProjection (𝒰.f a)) (c.π.app (op k)) z).symm.trans ?_
  -- Compare with the original restriction on this limit chart.
  change P.map ((C a).π.app (op k)).op
    (P.map ((chartProjection (𝒰.f a)).app (D.obj (op k))).op z) = x' a
  rw [hz a]
  dsimp only [y']
  rw [← P.map_comp_apply, ← op_comp, (C a).w b.op]
  exact hy a

end Global

end

end CategoryTheory.Functor
