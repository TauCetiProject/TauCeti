/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.BaseChange
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison

/-!
# Frame torsors on the slices of a big site

Let `X` be a scheme, `J` a topology on schemes between the Zariski and the fpqc topology, and `T` an
`X`-scheme. The slice at `T` of the big `J`-site of `X` is the big `J`-site of the scheme `T.left`
(`CategoryTheory.Over.iteratedSliceEquiv`), and under this identification the restriction of `𝔾_m`
is `𝔾_m` (`AlgebraicGeometry.Scheme.gmGrpOverIso`). So the frame torsor of an invertible sheaf on
`T.left` is a torsor under the restriction of `𝔾_m` to the slice at `T`. This gives an equivalence
`frameTorsorOver hJ hZ T` from the groupoid of invertible sheaves on `T.left` to the category of
these torsors.

This file proves that these equivalences are compatible with base change:

* along `a : T' ⟶ T`, the restriction of the frame torsor of `M` is the frame torsor of `a^* M`
  (`frameTorsorOverRestrictIso`), compatibly with the comparisons of pullbacks along identities and
  composites;
* the restriction to the slice at `T` of the frame torsor of an invertible sheaf `L` on `X` is the
  frame torsor of the pullback of `L` to `T.left` (`frameTorsorOverIso`), compatibly with the
  restriction along `a`;
* extension of the structure group along the `n`-th power of `𝔾_m` is the `n`-th tensor power
  (`frameTorsorOverCompPowIso`), compatibly with the restriction along `a`.

On sections, `frameTorsorOverRestrictIso` and `frameTorsorOverIso` are the bijections
`AlgebraicGeometry.Scheme.Modules.frameBaseChange` between the frames of a pullback `g^* M` over
`f : Y ⟶ S'` and the frames of `M` over `f ≫ g`, while `frameTorsorOverCompPowIso` sends the image
of a frame in the extended torsor to its `n`-th tensor power (`toMap_frameTorsorOverPowIso_hom`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.frameTorsorOver`: the equivalence from invertible sheaves on
  `T.left` to torsors under the restriction of `𝔾_m` to the slice at `T`.
* `AlgebraicGeometry.Scheme.Modules.frameTorsorOverRestrictIso`,
  `AlgebraicGeometry.Scheme.Modules.frameTorsorOverIso`,
  `AlgebraicGeometry.Scheme.Modules.frameTorsorOverCompPowIso`: the comparisons above.
* `AlgebraicGeometry.Scheme.Modules.frameTorsorOverRestrictIso_hom_comp_overMapPullbackId`,
  `AlgebraicGeometry.Scheme.Modules.frameTorsorOverRestrictIso_hom_comp_overMapPullbackCompSymm`,
  `AlgebraicGeometry.Scheme.Modules.frameTorsorOverRestrictIso_hom_comp_overMapPullback_map`,
  `AlgebraicGeometry.Scheme.Modules.mapFunctor_map_frameTorsorOverRestrictIso_hom_comp`: their
  coherence.

## References

* [Stacks Project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG), torsors under a
  sheaf of groups.
-/

public noncomputable section

open CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.SheafOfModules CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)

namespace Modules

variable (hZ : zariskiTopology ≤ J)

/-- The frame torsor of an invertible sheaf on `T.left`, as a torsor under the restriction of `𝔾_m`
to the slice at `T` of the big site of `X`. -/
-- The body is exposed so that the sections of these torsors are, by definition, frames
-- (`frameTorsorOverObjEquiv`).
@[expose] def frameTorsorOver (T : Over X) :
    Core (InvertibleSheaf T.left) ⥤ Sheaf.Torsor ((GmGrp X J hJ).over T) :=
  frameTorsorFunctor hJ hZ ⋙
    Sheaf.Torsor.restrictFunctor ((J.over X).over T) T.iteratedSliceForward (GmGrp T.left J hJ) ⋙
      Sheaf.Torsor.ofIsoFunctor (gmGrpOverIso hJ T)

/-- Every torsor under the restriction of `𝔾_m` to the slice at `T` is the frame torsor of an
invertible sheaf on `T.left`, and morphisms of torsors are isomorphisms of invertible sheaves. -/
instance isEquivalence_frameTorsorOver (T : Over X) : (frameTorsorOver hJ hZ T).IsEquivalence := by
  have : (Sheaf.Torsor.restrictFunctor ((J.over X).over T) T.iteratedSliceForward
      (GmGrp T.left J hJ)).IsEquivalence :=
    Sheaf.Torsor.isEquivalence_restrictFunctor (e := T.iteratedSliceEquiv)
  have : (Sheaf.Torsor.ofIsoFunctor (gmGrpOverIso hJ T)).IsEquivalence :=
    (Sheaf.Torsor.congr (gmGrpOverIso hJ T)).isEquivalence_functor
  rw [frameTorsorOver]
  infer_instance

/-- The sections over `W ⟶ T` of the frame torsor of `M` are the frames of `M` over
`W ⟶ T.left`. -/
-- The body is exposed so that elements of the two types can be compared by definition in the
-- statements about restriction to smaller slices.
@[expose] def frameTorsorOverObjEquiv (T : Over X) (M : Core (InvertibleSheaf T.left))
    (W : Over T) :
    (frameSheaf M.of.obj hJ).obj.obj (op (Over.mk W.hom.left)) ≃
      ((frameTorsorOver hJ hZ T).obj M).sheaf.obj.obj (op W) :=
  Equiv.refl _

variable {hJ hZ}

/-- The restriction of `𝔾_m` acts on the sections of the frame torsor through its action on
frames. -/
lemma smul_frameTorsorOverObjEquiv (T : Over X) (M : Core (InvertibleSheaf T.left)) (W : Over T)
    (r : Γ(W.left.left, ⊤)ˣ) (p : (frameSheaf M.of.obj hJ).obj.obj (op (Over.mk W.hom.left))) :
    HSMul.hSMul (α := ((GmGrp X J hJ).over T).obj.obj (op W))
      (GmGrpObjEquiv (hJ := hJ) W.left r) (frameTorsorOverObjEquiv hJ hZ T M W p) =
    frameTorsorOverObjEquiv hJ hZ T M W (GmGrpObjEquiv (hJ := hJ) (Over.mk W.hom.left) r • p) := by
  refine (Sheaf.Torsor.ofIso_smul (gmGrpOverIso hJ T) _ _ _).trans ?_
  rw [gmGrpOverIso_inv_app]
  -- The restricted torsor has, by definition, the sections of the frame torsor on `T.left`, with
  -- the action of `𝔾_m` on them, and `frameTorsorOverObjEquiv` is the identity of these sections.
  rfl

/-- The restriction maps of the frame torsor on the slice are those of the sheaf of frames. -/
lemma frameTorsorOver_map_frameTorsorOverObjEquiv (T : Over X) (M : Core (InvertibleSheaf T.left))
    {W W' : Over T} (k : W' ⟶ W)
    (p : (frameSheaf M.of.obj hJ).obj.obj (op (Over.mk W.hom.left))) :
    ((frameTorsorOver hJ hZ T).obj M).sheaf.obj.map k.op (frameTorsorOverObjEquiv hJ hZ T M W p) =
      frameTorsorOverObjEquiv hJ hZ T M W'
        ((frameSheaf M.of.obj hJ).obj.map (T.iteratedSliceForward.map k).op p) :=
  (rfl)

/-- An isomorphism of invertible sheaves acts on the sections of the frame torsors by the induced
map of frames. -/
lemma frameTorsorOver_map_hom_app (T : Over X) {M N : Core (InvertibleSheaf T.left)} (e : M ⟶ N)
    (W : Over T) (p : (frameSheaf M.of.obj hJ).obj.obj (op (Over.mk W.hom.left))) :
    ((frameTorsorOver hJ hZ T).map e).hom.hom.app (op W) (frameTorsorOverObjEquiv hJ hZ T M W p) =
      frameTorsorOverObjEquiv hJ hZ T N W
        (frameMapOfIso (M := M.of.obj) (N := N.of.obj)
          ((SheafOfModules.isInvertible T.left).ι.mapIso e.iso) (Over.mk W.hom.left) p) := by
  refine (congrArg (fun k ↦ k.hom.app (op W) p)
    ((Sheaf.Torsor.ofIsoFunctor_map_hom (gmGrpOverIso hJ T) _).trans
      (Sheaf.Torsor.restrictMap_hom ((J.over X).over T) T.iteratedSliceForward
        ((frameTorsorFunctor hJ hZ).map e)))).trans ?_
  -- The sections over `W` of the sheaf restricted along `T.iteratedSliceForward` are, by
  -- definition, the sections over `T.iteratedSliceForward.obj W = Over.mk W.hom.left`.
  exact frameTorsorFunctor_map_hom_app hJ hZ e (op (Over.mk W.hom.left)) p

variable (hJ hZ)

/-! ### Comparisons with restriction

The sections of `frameTorsorOver` are frames only by definition (`frameTorsorOverObjEquiv` is an
identity), and a composite of morphisms of torsors is evaluated on a section by definition. So `rw`
does not find the left-hand sides of the lemmas that evaluate these maps on sections, and the proofs
below apply those lemmas with `congrArg` and `Eq.trans`. -/

/-- **Restriction of frame torsors to a smaller slice.** For `a : T' ⟶ T` over `X` and an invertible
sheaf `M` on `T.left`, the frame torsor of `a^* M` is the restriction along `a` of the frame torsor
of `M`. On sections it is `frameBaseChange` (`frameTorsorOverRestrictIso_hom_app`). -/
def frameTorsorOverRestrictIso {T T' : Over X} (a : T' ⟶ T) (M : Core (InvertibleSheaf T.left)) :
    (frameTorsorOver hJ hZ T').obj ((InvertibleSheaf.pullback a.left).core.obj M) ≅
      (Sheaf.Torsor.overMapPullback a).obj ((frameTorsorOver hJ hZ T).obj M) :=
  asIso
    { hom := ObjectProperty.homMk
        { app W := ↾fun p ↦ frameBaseChange (hJ := hJ) (f := W.unop.hom.left) (g := a.left)
            (h := (W.unop.hom ≫ a).left) (Over.comp_left _ _).symm M.of.obj p
          naturality W W' k := by
            ext p
            refine (congrArg (frameBaseChange (hJ := hJ) _ M.of.obj)
              (frameTorsorOver_map_frameTorsorOverObjEquiv (hZ := hZ) T' _ k.unop p)).trans ?_
            refine (frameSheaf_map_frameBaseChange (hJ := hJ) (Over.comp_left _ _).symm M.of.obj
              (T'.iteratedSliceForward.map k.unop)
              (T.iteratedSliceForward.map ((Over.map a).map k.unop)) rfl p).symm.trans ?_
            exact (frameTorsorOver_map_frameTorsorOverObjEquiv (hZ := hZ) T M
              ((Over.map a).map k.unop) _).symm }
      map_smul W g p := by
        obtain ⟨r, rfl⟩ := (GmGrpObjEquiv (hJ := hJ) W.unop.left).surjective g
        refine (congrArg (frameBaseChange (hJ := hJ) _ M.of.obj)
          (smul_frameTorsorOverObjEquiv (hZ := hZ) T' _ W.unop r p)).trans ?_
        refine (frameBaseChange_smul _ M.of.obj r p).trans ?_
        exact (smul_frameTorsorOverObjEquiv (hZ := hZ) T M ((Over.map a).obj W.unop) r _).symm }

/-- On sections, `frameTorsorOverRestrictIso` is the base change of frames. Not `@[simp]`: `simp`
rewrites the type of the sections with `Functor.core_obj_of`, so the left-hand side is never in simp
normal form. -/
lemma frameTorsorOverRestrictIso_hom_app {T T' : Over X} (a : T' ⟶ T)
    (M : Core (InvertibleSheaf T.left)) (W : Over T')
    (p : (frameSheaf ((InvertibleSheaf.pullback a.left).obj M.of).obj hJ).obj.obj
      (op (Over.mk W.hom.left))) :
    (frameTorsorOverRestrictIso hJ hZ a M).hom.hom.hom.app (op W)
        (frameTorsorOverObjEquiv hJ hZ T' _ W p) =
      frameTorsorOverObjEquiv hJ hZ T M ((Over.map a).obj W)
        (frameBaseChange (hJ := hJ) (f := W.hom.left) (g := a.left) (h := (W.hom ≫ a).left)
          (Over.comp_left _ _).symm M.of.obj p) :=
  (rfl)

/-- **Restriction of the frame torsor to a slice.** For an invertible sheaf `L` on `X`, the frame
torsor of the pullback of `L` to `T.left` is the restriction to the slice at `T` of the frame torsor
of `L`. On sections it is `frameBaseChange` (`frameTorsorOverIso_hom_app`). -/
def frameTorsorOverIso (T : Over X) (L : InvertibleSheaf X) :
    (frameTorsorOver hJ hZ T).obj (Core.mk ((InvertibleSheaf.pullback T.hom).obj L)) ≅
      (frameTorsor L.obj hJ hZ).restrict ((J.over X).over T) (Over.forget T) :=
  asIso
    { hom := ObjectProperty.homMk
        { app W := ↾fun p ↦ frameBaseChange (hJ := hJ) (f := W.unop.hom.left) (g := T.hom)
            (h := W.unop.left.hom) (Over.w W.unop.hom) L.obj p
          naturality W W' k := by
            ext p
            refine (congrArg (frameBaseChange (hJ := hJ) _ L.obj)
              (frameTorsorOver_map_frameTorsorOverObjEquiv (hZ := hZ) T _ k.unop p)).trans ?_
            -- The restriction map along `k` of the frame torsor of `L`, restricted to the slice, is
            -- by definition that of its sheaf of frames along `k.unop.left`.
            exact (frameSheaf_map_frameBaseChange (hJ := hJ) _ L.obj
              (T.iteratedSliceForward.map k.unop) k.unop.left rfl p).symm }
      map_smul W g p := by
        obtain ⟨r, rfl⟩ := (GmGrpObjEquiv (hJ := hJ) W.unop.left).surjective g
        refine (congrArg (frameBaseChange (hJ := hJ) _ L.obj)
          (smul_frameTorsorOverObjEquiv (hZ := hZ) T _ W.unop r p)).trans ?_
        exact (frameBaseChange_smul _ L.obj r p).trans
          (Sheaf.Torsor.restrict_smul ((J.over X).over T) (Over.forget T)
            (frameTorsor L.obj hJ hZ) _ _).symm }

/-- On sections, `frameTorsorOverIso` is the base change of frames. Not `@[simp]`: `simp` rewrites
the type of the sections with `Torsor.restrict_sheaf`, so the left-hand side is never in simp normal
form. -/
lemma frameTorsorOverIso_hom_app (T : Over X) (L : InvertibleSheaf X) (W : Over T)
    (p : (frameSheaf ((InvertibleSheaf.pullback T.hom).obj L).obj hJ).obj.obj
      (op (Over.mk W.hom.left))) :
    (frameTorsorOverIso hJ hZ T L).hom.hom.hom.app (op W) (frameTorsorOverObjEquiv hJ hZ T _ W p) =
      frameBaseChange (hJ := hJ) (f := W.hom.left) (g := T.hom) (h := W.left.hom)
        (Over.w W.hom) L.obj p :=
  (rfl)

/-- `frameTorsorOverRestrictIso` is natural in isomorphisms of invertible sheaves. -/
lemma frameTorsorOverRestrictIso_hom_naturality {T T' : Over X} (a : T' ⟶ T)
    {M N : Core (InvertibleSheaf T.left)} (e : M ⟶ N) :
    (frameTorsorOver hJ hZ T').map ((InvertibleSheaf.pullback a.left).core.map e) ≫
        (frameTorsorOverRestrictIso hJ hZ a N).hom =
      (frameTorsorOverRestrictIso hJ hZ a M).hom ≫
        (Sheaf.Torsor.overMapPullback a).map ((frameTorsorOver hJ hZ T).map e) := by
  apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  refine (congrArg ((frameTorsorOverRestrictIso hJ hZ a N).hom.hom.hom.app (op W))
    (frameTorsorOver_map_hom_app T' ((InvertibleSheaf.pullback a.left).core.map e) W p)).trans ?_
  refine (frameTorsorOverRestrictIso_hom_app hJ hZ a N W _).trans ?_
  refine (frameBaseChange_frameMapOfIso (hJ := hJ) (M := M.of.obj) (N := N.of.obj) _
    ((SheafOfModules.isInvertible T.left).ι.mapIso e.iso) p).trans ?_
  refine Eq.trans ?_ (congrArg (((Sheaf.Torsor.overMapPullback a).map
    ((frameTorsorOver hJ hZ T).map e)).hom.hom.app (op W))
      (frameTorsorOverRestrictIso_hom_app hJ hZ a M W p)).symm
  exact ((Sheaf.Torsor.overMapPullback_map_hom_hom_app a ((frameTorsorOver hJ hZ T).map e) (op W)
    _).trans (frameTorsorOver_map_hom_app T e ((Over.map a).obj W) _)).symm

/-- For the identity of `T`, `frameTorsorOverRestrictIso` followed by the unit isomorphism of the
restriction of torsors is induced by `(𝟙 T)^* M ≅ M`. -/
lemma frameTorsorOverRestrictIso_hom_comp_overMapPullbackId (T : Over X)
    (M : Core (InvertibleSheaf T.left)) :
    (frameTorsorOverRestrictIso hJ hZ (𝟙 T) M).hom ≫
        (Sheaf.Torsor.overMapPullbackId (GmGrp X J hJ) T).hom.app
          ((frameTorsorOver hJ hZ T).obj M) =
      (frameTorsorOver hJ hZ T).map
        (Core.isoMk ((InvertibleSheaf.pullbackId T.left).app M.of)).hom := by
  apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  refine (congrArg (fun k ↦ k.hom.app (op W)
    ((frameTorsorOverRestrictIso hJ hZ (𝟙 T) M).hom.hom.hom.app (op W) p))
    (Sheaf.Torsor.overMapPullbackId_hom_app_hom T ((frameTorsorOver hJ hZ T).obj M))).trans ?_
  refine (congrArg (fun k ↦ k ((frameTorsorOverRestrictIso hJ hZ (𝟙 T) M).hom.hom.hom.app
    (op W) p)) ((J.over X).overMapPullbackId_hom_app_hom_app (Type u) T
      ((frameTorsorOver hJ hZ T).obj M).sheaf (op W))).trans ?_
  refine (congrArg (((frameTorsorOver hJ hZ T).obj M).sheaf.obj.map ((Over.mapId T).inv.app W).op)
    (frameTorsorOverRestrictIso_hom_app hJ hZ (𝟙 T) M W p)).trans ?_
  refine (frameTorsorOver_map_frameTorsorOverObjEquiv T M ((Over.mapId T).inv.app W) _).trans ?_
  refine (frameSheaf_map_frameBaseChange (hJ := hJ) _ M.of.obj
    (𝟙 (Over.mk W.hom.left)) (T.iteratedSliceForward.map ((Over.mapId T).inv.app W)) rfl p).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  refine (frameBaseChange_id (hJ := hJ) _ M.of.obj p).trans ?_
  refine Eq.trans ?_ (frameTorsorOver_map_hom_app T _ W p).symm
  refine congrArg (fun ι ↦ frameMapOfIso (hJ := hJ)
    (M := (pullback (𝟙 T.left)).obj M.of.obj) (N := M.of.obj) ι (Over.mk W.hom.left) p) ?_
  ext1
  exact ((InvertibleSheaf.pullbackId_hom_app_hom _ _).trans (Category.id_comp _)).symm

/-- For a composite `b ≫ a`, `frameTorsorOverRestrictIso` followed by the composition isomorphism of
the restriction of torsors is `(b ≫ a)^* M ≅ b^* a^* M` followed by the comparisons for `b` and for
`a`. -/
lemma frameTorsorOverRestrictIso_hom_comp_overMapPullbackCompSymm {T T' T'' : Over X}
    (a : T' ⟶ T) (b : T'' ⟶ T') (M : Core (InvertibleSheaf T.left)) :
    (frameTorsorOverRestrictIso hJ hZ (b ≫ a) M).hom ≫
        (Sheaf.Torsor.overMapPullbackCompSymm (GmGrp X J hJ) a b (b ≫ a) rfl).hom.app
          ((frameTorsorOver hJ hZ T).obj M) =
      (frameTorsorOver hJ hZ T'').map
          (Core.isoMk ((InvertibleSheaf.pullbackComp b.left a.left).app M.of).symm).hom ≫
        (frameTorsorOverRestrictIso hJ hZ b ((InvertibleSheaf.pullback a.left).core.obj M)).hom ≫
          (Sheaf.Torsor.overMapPullback b).map (frameTorsorOverRestrictIso hJ hZ a M).hom := by
  rw [← cancel_epi ((frameTorsorOver hJ hZ T'').map
    (Core.isoMk ((InvertibleSheaf.pullbackComp b.left a.left).app M.of)).hom),
    ← Functor.map_comp_assoc]
  have h : (Core.isoMk ((InvertibleSheaf.pullbackComp b.left a.left).app M.of)).hom ≫
      (Core.isoMk ((InvertibleSheaf.pullbackComp b.left a.left).app M.of).symm).hom = 𝟙 _ :=
    CoreHom.ext (Iso.self_symm_id _)
  refine Eq.trans ?_ ((congrArg (fun k ↦ (frameTorsorOver hJ hZ T'').map k ≫ _) h).trans
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))).symm
  apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  have w : W.hom.left ≫ b.left ≫ a.left = ((W.hom ≫ b) ≫ a).left := by
    simp only [Over.comp_left, Category.assoc]
  let c : (Over.map a).obj ((Over.map b).obj W) ⟶ (Over.map (b ≫ a)).obj W :=
    Over.homMk (𝟙 W.left) (by simp)
  refine (Sheaf.Torsor.overMapPullbackCompSymm_hom_app_hom_hom_app a b (b ≫ a) rfl
    ((frameTorsorOver hJ hZ T).obj M) (op W) _).trans ?_
  refine (congrArg (fun q ↦ ((frameTorsorOver hJ hZ T).obj M).sheaf.obj.map c.op
    ((frameTorsorOverRestrictIso hJ hZ (b ≫ a) M).hom.hom.hom.app (op W) q))
      (frameTorsorOver_map_hom_app T'' _ W p)).trans ?_
  refine (congrArg (((frameTorsorOver hJ hZ T).obj M).sheaf.obj.map c.op)
    (frameTorsorOverRestrictIso_hom_app hJ hZ (b ≫ a) M W _)).trans ?_
  refine (frameTorsorOver_map_frameTorsorOverObjEquiv T M c _).trans ?_
  refine (frameSheaf_map_frameBaseChange (hJ := hJ) _ M.of.obj
    (𝟙 (Over.mk W.hom.left)) (T.iteratedSliceForward.map c) rfl _).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ ((Sheaf.Torsor.overMapPullback_map_hom_hom_app b
    (frameTorsorOverRestrictIso hJ hZ a M).hom (op W) _).trans
      ((congrArg ((frameTorsorOverRestrictIso hJ hZ a M).hom.hom.hom.app (op ((Over.map b).obj W)))
        (frameTorsorOverRestrictIso_hom_app hJ hZ b _ W p)).trans
          (frameTorsorOverRestrictIso_hom_app hJ hZ a M ((Over.map b).obj W) _))).symm
  refine Eq.trans ?_ (frameBaseChange_frameBaseChange (hJ := hJ) (Over.comp_left _ _).symm
    (Over.comp_left _ _).symm rfl M.of.obj p).symm
  refine congrArg (fun ι ↦ frameBaseChange (hJ := hJ) w M.of.obj
    (frameMapOfIso (hJ := hJ) (M := (pullback b.left).obj ((pullback a.left).obj M.of.obj))
      (N := (pullback (b.left ≫ a.left)).obj M.of.obj) ι (Over.mk W.hom.left) p)) ?_
  ext1
  exact (InvertibleSheaf.pullbackComp_hom_app_hom _ _ _).trans (Category.comp_id _).symm

/-- The restriction along `a : T' ⟶ T` of the comparison `frameTorsorOverIso` for `T` is the
comparison for `T'`, after the identification of `a^*` of the pullback of `L` to `T.left` with the
pullback of `L` to `T'.left`. -/
lemma frameTorsorOverRestrictIso_hom_comp_overMapPullback_map {T T' : Over X} (a : T' ⟶ T)
    (L : InvertibleSheaf X) :
    (frameTorsorOverRestrictIso hJ hZ a
        (Core.mk ((InvertibleSheaf.pullback T.hom).obj L))).hom ≫
        (Sheaf.Torsor.overMapPullback a).map (frameTorsorOverIso hJ hZ T L).hom =
      (frameTorsorOver hJ hZ T').map
          (Core.isoMk ((InvertibleSheaf.pullbackCompIsoOfEq (Over.w a)).app L)).hom ≫
        (frameTorsorOverIso hJ hZ T' L).hom := by
  apply Sheaf.Torsor.hom_ext
  ext ⟨W⟩ p
  refine (Sheaf.Torsor.overMapPullback_map_hom_hom_app a (frameTorsorOverIso hJ hZ T L).hom (op W)
    _).trans ?_
  refine (congrArg ((frameTorsorOverIso hJ hZ T L).hom.hom.hom.app (op ((Over.map a).obj W)))
    (frameTorsorOverRestrictIso_hom_app hJ hZ a _ W p)).trans ?_
  refine (frameTorsorOverIso_hom_app hJ hZ T L ((Over.map a).obj W) _).trans ?_
  refine (frameBaseChange_frameBaseChange (hJ := hJ) _ _ (Over.w a) L.obj p).trans ?_
  refine Eq.trans ?_ ((congrArg ((frameTorsorOverIso hJ hZ T' L).hom.hom.hom.app (op W))
    (frameTorsorOver_map_hom_app T' _ W p)).trans (frameTorsorOverIso_hom_app hJ hZ T' L W _)).symm
  refine congrArg (fun ι ↦ frameBaseChange (hJ := hJ) (Over.w W.hom) L.obj
    (frameMapOfIso (hJ := hJ) (M := (pullback a.left).obj ((pullback T.hom).obj L.obj))
      (N := (pullback T'.hom).obj L.obj) ι (Over.mk W.hom.left) p)) ?_
  ext1
  exact (InvertibleSheaf.pullbackCompIsoOfEq_hom_app_hom (Over.w a) L).symm

/-! ### Tensor powers -/

section Power

/-- On sections over `W`, the restriction of `frameSheafPow` to the slice takes tensor powers. -/
private lemma frameSheafPow_over_app (T : Over X) (M : InvertibleSheaf T.left) (n : ℕ) (W : Over T)
    (p : (frameSheaf M.obj hJ).obj.obj (op (Over.mk W.hom.left))) :
    ((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
      (J.over T.left)).map (frameSheafPow (hJ := hJ) M n)).hom.app (op W) p =
        framePow M (op (Over.mk W.hom.left)) p n :=
  frameSheafPow_hom_app M n _ p

variable (T : Over X) [HasWeakSheafify ((J.over X).over T) (Type u)]
  [((J.over X).over T).WEqualsLocallyBijective (Type u)]

omit [HasWeakSheafify ((J.over X).over T) (Type u)]
  [((J.over X).over T).WEqualsLocallyBijective (Type u)] in
/-- The restriction to the slice of the `n`-th tensor power of frames is equivariant along the
restriction of the `n`-th power of `𝔾_m`. -/
private lemma frameSheafPow_over_app_smul (M : InvertibleSheaf T.left) (n : ℕ) (W : Over T)
    (g : ((GmGrp X J hJ).over T).obj.obj (op W))
    (p : ((frameTorsorOver hJ hZ T).obj (Core.mk M)).sheaf.obj.obj (op W)) :
    ((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
      (J.over T.left)).map (frameSheafPow (hJ := hJ) M n)).hom.app (op W) (g • p) =
      HSMul.hSMul
        (β := ((frameTorsorOver hJ hZ T).obj (Core.mk (tensorPow M n))).sheaf.obj.obj (op W))
        ((((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n)).hom.app (op W) g)
        (((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
          (J.over T.left)).map (frameSheafPow (hJ := hJ) M n)).hom.app (op W) p) := by
  obtain ⟨r, rfl⟩ := (GmGrpObjEquiv (hJ := hJ) W.left).surjective g
  refine (frameSheafPow_over_app hJ T M n W _).trans ?_
  refine (congrArg (fun q ↦ framePow (hJ := hJ) M (op (Over.mk W.hom.left)) q n)
    (smul_frameTorsorOverObjEquiv (hZ := hZ) T _ W r p)).trans ?_
  refine (framePow_smul M _ _ _ n).trans ?_
  rw [← map_pow]
  refine (smul_frameTorsorOverObjEquiv (hZ := hZ) T (Core.mk (tensorPow M n)) W
    (r ^ n) _).symm.trans ?_
  rw [map_pow]
  exact congrArg₂ (HSMul.hSMul (α := ((GmGrp X J hJ).over T).obj.obj (op W))
    (β := ((frameTorsorOver hJ hZ T).obj (Core.mk (tensorPow M n))).sheaf.obj.obj (op W)))
    (gmGrpPowHom_hom_app hJ n (op W.left) _).symm (frameSheafPow_over_app hJ T M n W p).symm

/-- The extension of the frame torsor of `M` along the restriction of the `n`-th power of `𝔾_m` is
the frame torsor of `M^{⊗n}`: the image of a frame goes to its `n`-th tensor power
(`toMap_frameTorsorOverPowIso_hom`). It is the version of `frameTorsorPowIso` on a slice. -/
def frameTorsorOverPowIso (M : InvertibleSheaf T.left) (n : ℕ) :
    ((frameTorsorOver hJ hZ T).obj (Core.mk M)).map
        (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n)) ≅
      (frameTorsorOver hJ hZ T).obj (Core.mk (tensorPow M n)) :=
  asIso (Sheaf.Torsor.mapLift
    (P := (frameTorsorOver hJ hZ T).obj (Core.mk M))
    (R := (frameTorsorOver hJ hZ T).obj (Core.mk (tensorPow M n)))
    ((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
      (J.over T.left)).map (frameSheafPow (hJ := hJ) M n)) fun ⟨W⟩ g p ↦
        frameSheafPow_over_app_smul hJ hZ T M n W g p)

/-- On the image of a frame, `frameTorsorOverPowIso` is the `n`-th tensor power of frames. -/
@[reassoc]
lemma toMap_frameTorsorOverPowIso_hom (M : InvertibleSheaf T.left) (n : ℕ) :
    ((frameTorsorOver hJ hZ T).obj (Core.mk M)).toMap
        (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n)) ≫
        (frameTorsorOverPowIso hJ hZ T M n).hom.hom =
      (T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
        (J.over T.left)).map (frameSheafPow (hJ := hJ) M n) :=
  Sheaf.Torsor.toMap_mapLift _ _

/-- Under the equivalence `frameTorsorOver`, extension along the restriction of the `n`-th power of
`𝔾_m` is the `n`-th tensor power of invertible sheaves, by `frameTorsorOverPowIso`. -/
def frameTorsorOverCompPowIso (n : ℕ) :
    frameTorsorOver hJ hZ T ⋙ Sheaf.Torsor.mapFunctor
        (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n)) ≅
      LineBundle.powerFunctor T.left n ⋙ frameTorsorOver hJ hZ T :=
  NatIso.ofComponents (fun M ↦ frameTorsorOverPowIso hJ hZ T M.of n) (by
    intro M N e
    apply Sheaf.Torsor.map_hom_ext
    refine (Sheaf.Torsor.toMap_mapFunctor_map_assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (toMap_frameTorsorOverPowIso_hom hJ hZ T N.of n)).trans
      (Eq.trans ?_ (toMap_frameTorsorOverPowIso_hom_assoc hJ hZ T M.of n _).symm)
    ext ⟨W⟩ p
    refine (frameSheafPow_over_app hJ T N.of n W _).trans ?_
    refine (congrArg (fun q ↦ framePow (hJ := hJ) N.of (op (Over.mk W.hom.left)) q n)
      (frameTorsorOver_map_hom_app T e W p)).trans ?_
    refine (framePow_frameMapOfIso e.iso _ _ n).trans ?_
    rw [← LineBundle.powerFunctor_map_iso]
    exact ((congrArg (((frameTorsorOver hJ hZ T).map
      ((LineBundle.powerFunctor T.left n).map e)).hom.hom.app (op W))
        (frameSheafPow_over_app hJ T M.of n W p)).trans
      (frameTorsorOver_map_hom_app T ((LineBundle.powerFunctor T.left n).map e) W _)).symm)

/-- The components of `frameTorsorOverCompPowIso` are the isomorphisms `frameTorsorOverPowIso`. -/
@[simp]
lemma frameTorsorOverCompPowIso_hom_app (n : ℕ) (M : Core (InvertibleSheaf T.left)) :
    (frameTorsorOverCompPowIso hJ hZ T n).hom.app M = (frameTorsorOverPowIso hJ hZ T M.of n).hom :=
  (rfl)

/-- The comparison of extension with restriction, followed by the restriction of
`frameTorsorOverPowIso`, is on the image of a frame the restriction of the `n`-th tensor power. -/
private lemma toMap_mapRestrictCanonicalIso_hom_comp_frameTorsorOverPowIso {T T' : Over X}
    [HasWeakSheafify ((J.over X).over T) (Type u)]
    [((J.over X).over T).WEqualsLocallyBijective (Type u)]
    [HasWeakSheafify ((J.over X).over T') (Type u)]
    [((J.over X).over T').WEqualsLocallyBijective (Type u)] (a : T' ⟶ T)
    (M : InvertibleSheaf T.left) (n : ℕ) :
    ((Sheaf.Torsor.overMapPullback a).obj ((frameTorsorOver hJ hZ T).obj (Core.mk M))).toMap
        (((J.over X).overPullback GrpCat.{u} T').map (gmGrpPowHom hJ n)) ≫
      ((((frameTorsorOver hJ hZ T).obj (Core.mk M)).mapRestrictCanonicalIso (Over.map a)
        (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n))).hom ≫
      (Sheaf.Torsor.overMapPullback a).map (frameTorsorOverPowIso hJ hZ T M n).hom).hom =
    ((J.over X).overMapPullback (Type u) a).map
      ((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
        (J.over T.left)).map (frameSheafPow (hJ := hJ) M n)) := by
  refine (Sheaf.Torsor.toMap_mapRestrictCanonicalIso_hom_assoc (Over.map a)
    ((frameTorsorOver hJ hZ T).obj (Core.mk M))
    (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n))
      ((Sheaf.Torsor.overMapPullback a).map (frameTorsorOverPowIso hJ hZ T M n).hom).hom).trans ?_
  rw [Sheaf.Torsor.overMapPullback_map_hom, ← toMap_frameTorsorOverPowIso_hom hJ hZ T M n]
  -- The restriction of the canonical map is taken along `Over.map a`, which is by definition the
  -- functor `overMapPullback`.
  exact (Functor.map_comp _ _ _).symm

/-- `frameTorsorOverPowIso` is compatible with the restriction along `a : T' ⟶ T`: extending the
comparison `frameTorsorOverRestrictIso` for `M`, exchanging extension with restriction and
restricting the comparison for `T` is the comparison for `T'`, followed by
`(a^* M)^{⊗n} ≅ a^* (M^{⊗n})` and the comparison `frameTorsorOverRestrictIso` for `M^{⊗n}`. -/
lemma mapFunctor_map_frameTorsorOverRestrictIso_hom_comp {T T' : Over X}
    [HasWeakSheafify ((J.over X).over T) (Type u)]
    [((J.over X).over T).WEqualsLocallyBijective (Type u)]
    [HasWeakSheafify ((J.over X).over T') (Type u)]
    [((J.over X).over T').WEqualsLocallyBijective (Type u)] (a : T' ⟶ T)
    (M : InvertibleSheaf T.left) (n : ℕ) :
    (Sheaf.Torsor.mapFunctor (((J.over X).overPullback GrpCat.{u} T').map (gmGrpPowHom hJ n))).map
        (frameTorsorOverRestrictIso hJ hZ a (Core.mk M)).hom ≫
      (((frameTorsorOver hJ hZ T).obj (Core.mk M)).mapRestrictCanonicalIso (Over.map a)
        (((J.over X).overPullback GrpCat.{u} T).map (gmGrpPowHom hJ n))).hom ≫
      (Sheaf.Torsor.overMapPullback a).map (frameTorsorOverPowIso hJ hZ T M n).hom =
    (frameTorsorOverPowIso hJ hZ T' ((InvertibleSheaf.pullback a.left).obj M) n).hom ≫
      (frameTorsorOver hJ hZ T').map
        (Core.isoMk ((InvertibleSheaf.pullback a.left).mapTensorPowIso M n).symm).hom ≫
      (frameTorsorOverRestrictIso hJ hZ a (Core.mk (tensorPow M n))).hom := by
  apply Sheaf.Torsor.map_hom_ext
  refine Eq.trans ?_ (toMap_frameTorsorOverPowIso_hom_assoc hJ hZ T'
    ((InvertibleSheaf.pullback a.left).obj M) n ((frameTorsorOver hJ hZ T').map
        (Core.isoMk ((InvertibleSheaf.pullback a.left).mapTensorPowIso M n).symm).hom ≫
      (frameTorsorOverRestrictIso hJ hZ a (Core.mk (tensorPow M n))).hom).hom).symm
  refine ((congrArg (_ ≫ ·) (Sheaf.Torsor.comp_hom _ _)).trans
    (Sheaf.Torsor.toMap_mapFunctor_map_assoc _
      (frameTorsorOverRestrictIso hJ hZ a (Core.mk M)).hom _)).trans ?_
  refine (congrArg ((frameTorsorOverRestrictIso hJ hZ a (Core.mk M)).hom.hom ≫ ·)
    (toMap_mapRestrictCanonicalIso_hom_comp_frameTorsorOverPowIso hJ hZ a M n)).trans ?_
  ext ⟨W⟩ p
  let q : (frameSheaf M.obj hJ).obj.obj (op (Over.mk (W.hom ≫ a).left)) :=
    frameBaseChange (hJ := hJ) (f := W.hom.left) (Over.comp_left _ _).symm M.obj p
  refine (congrArg ((((J.over X).overMapPullback (Type u) a).map
    ((T.iteratedSliceForward.sheafPushforwardContinuous (Type u) ((J.over X).over T)
      (J.over T.left)).map (frameSheafPow (hJ := hJ) M n))).hom.app (op W))
        (frameTorsorOverRestrictIso_hom_app hJ hZ a (Core.mk M) W p)).trans ?_
  -- The sections over `W` of a sheaf restricted along `Over.map a` are, by definition, the sections
  -- over `(Over.map a).obj W`.
  refine (frameSheafPow_over_app hJ T M n ((Over.map a).obj W) q).trans ?_
  refine (frameBaseChange_framePow (hJ := hJ) (f := W.hom.left) (Over.comp_left _ _).symm M n
    p).symm.trans ?_
  refine Eq.trans ?_ ((congrArg (fun r ↦ (frameTorsorOverRestrictIso hJ hZ a
    (Core.mk (tensorPow M n))).hom.hom.hom.app (op W) (((frameTorsorOver hJ hZ T').map
      (Core.isoMk ((InvertibleSheaf.pullback a.left).mapTensorPowIso M n).symm).hom).hom.hom.app
        (op W) r)) (frameSheafPow_over_app hJ T' _ n W p)).trans
          (congrArg ((frameTorsorOverRestrictIso hJ hZ a (Core.mk (tensorPow M n))).hom.hom.hom.app
            (op W)) (frameTorsorOver_map_hom_app T' _ W _))).symm
  exact (frameTorsorOverRestrictIso_hom_app hJ hZ a (Core.mk (tensorPow M n)) W _).symm

end Power

end Modules

end AlgebraicGeometry.Scheme
