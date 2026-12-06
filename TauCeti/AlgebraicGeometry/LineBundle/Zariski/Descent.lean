/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.FrameTransitions
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Zariski
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
public import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.Comparison
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Frame.Torsor
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.CoverDense
import TauCeti.CategoryTheory.Sites.DenseSubsite.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Zariski descent of line bundles

The canonical pullback identifications of the structure sheaf transport
multiplication by transition units in a line bundle descent datum.
Every torsor under the multiplicative group on the big Zariski site is the frame
torsor of an invertible sheaf, yielding the bijection of their isomorphism classes.
For torsors on the small Zariski site, transition units on intersections of opens
give the same module descent construction. The resulting frame torsor restricts
to the original torsor on the opens.

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8).
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
  Pseudofunctor.LocallyDiscreteOpToCat
  TauCeti.AlgebraicGeometry.Descent Scheme.Hom Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X X' Y Y' : Scheme.{u}}

private lemma eq_frame_of_frameChange {S : Scheme.{u}} (a : Y ⟶ S)
    (f : Y ⟶ X) (g : Y ⟶ X') (r : Γ(Y, ⊤)ˣ) (M : S.Modules)
    (p : (pullback f).obj (𝟙_ X.Modules) ⟶ (pullback a).obj M)
    (q : (pullback g).obj (𝟙_ X'.Modules) ⟶ (pullback a).obj M)
    (h : frameChange f g ↑r ≫ q = p) :
    globalSectionsSmul ((pullback a).obj (𝟙_ S.Modules)) ↑r⁻¹ ≫
        ((pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso f).inv ≫ p) =
      (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso g).inv ≫ q := by
  rw [← h]
  simpa only [Category.assoc] using frameChange_cancel_unit a f g r =≫ q

section Torsor

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ Scheme.fpqcTopology}
  (T : Sheaf.Torsor (Scheme.GmGrp S J hJ))

private abbrev frameRatio {Y : Over S} (p q : T.sheaf.obj.obj (op Y)) : Γ(Y.left, ⊤)ˣ :=
  T.sectionRatio (Scheme.GmGrpObjEquiv (J := J) (hJ := hJ) Y) p q

variable (P : LowerSet S.Opens)
  (s : ∀ U : {U : S.Opens // U ∈ P}, T.sheaf.obj.obj (op (Over.mk U.val.ι)))

private def localFrame {Y : Scheme.{u}} (a : Y ⟶ S) {U : {U : S.Opens // U ∈ P}}
    (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) : T.sheaf.obj.obj (op (Over.mk a)) :=
  T.sheaf.obj.map (Over.homMk f hf : Over.mk a ⟶ Over.mk U.val.ι).op (s U)

private lemma map_localFrame {Y Z : Scheme.{u}} {a : Y ⟶ S}
    (g : Z ⟶ Y) {U : {U : S.Opens // U ∈ P}}
    (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) :
    T.sheaf.obj.map (Over.homMk g rfl : Over.mk (g ≫ a) ⟶ Over.mk a).op
        (localFrame T P s a f hf) =
      localFrame T P s (g ≫ a) (g ≫ f) (by rw [Category.assoc, hf]) := by
  rw [localFrame, localFrame, ← ConcreteCategory.comp_apply, ← T.sheaf.obj.map_comp, ← op_comp,
    ← Over.homMk_comp]

/-- The transition units of local sections of a multiplicative-group torsor define
module descent data with local copies of the structure sheaf. -/
private abbrev frameTransitions : FrameTransitions P :=
  fun {_} a {_ _} f g hf hg ↦
    frameRatio T (localFrame T P s a f hf) (localFrame T P s a g hg)

private lemma frameTransitions_map {Y Z : Scheme.{u}} (a : Y ⟶ S) (g : Z ⟶ Y)
    {U V : ↥P} (f : Y ⟶ U.val.toScheme) (k : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hk : k ≫ V.val.ι = a) :
    Units.map g.appTop.hom (frameTransitions T P s a f k hf hk) =
      frameTransitions T P s (g ≫ a) (g ≫ f) (g ≫ k) (by rw [Category.assoc, hf])
        (by rw [Category.assoc, hk]) := by
  let b : Over.mk (g ≫ a) ⟶ Over.mk a := Over.homMk g rfl
  have h := T.sectionRatio_map _ _ b.op _ (Scheme.GmGrp_map_GmGrpObjEquiv b)
    (localFrame T P s a f hf) (localFrame T P s a k hk)
  dsimp only [b] at h
  rw [map_localFrame, map_localFrame] at h
  exact h

private lemma frameTransitions_one {Y : Scheme.{u}} (a : Y ⟶ S) {U : ↥P}
    (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) :
    frameTransitions T P s a f f hf hf = 1 :=
  T.sectionRatio_self _ (localFrame T P s a f hf)

private lemma frameTransitions_mul {Y : Scheme.{u}} (a : Y ⟶ S) {U V W : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme) (k : Y ⟶ W.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) (hk : k ≫ W.val.ι = a) :
    frameTransitions T P s a g k hg hk * frameTransitions T P s a f g hf hg =
      frameTransitions T P s a f k hf hk :=
  T.sectionRatio_mul _ (localFrame T P s a f hf) (localFrame T P s a g hg)
    (localFrame T P s a k hk)

private def frameDescentData :
    modulesPseudofunctor.DescentData (fun U : ↥P ↦ U.val.ι) :=
  descentDataOfTransitions (frameTransitions T P s) (frameTransitions_map T P s)
    (frameTransitions_one T P s) (frameTransitions_mul T P s)

private def frameDescentDataObjIso (U : ↥P) :
    𝟙_ U.val.toScheme.Modules ≅ (frameDescentData T P s).obj U :=
  descentDataOfTransitionsObjIso (frameTransitions T P s) (frameTransitions_map T P s)
    (frameTransitions_one T P s) (frameTransitions_mul T P s) U

private lemma frameDescentData_hom {Y : Scheme.{u}} (a : Y ⟶ S)
    {U V : {U : S.Opens // U ∈ P}} (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) :
    (pullback f).map (frameDescentDataObjIso T P s U).hom ≫
        (frameDescentData T P s).hom a f g hf hg =
      frameChange f g (frameRatio T (localFrame T P s a f hf) (localFrame T P s a g hg)).val ≫
        (pullback g).map (frameDescentDataObjIso T P s V).hom :=
  descentDataOfTransitions_hom (frameTransitions T P s) (frameTransitions_map T P s)
    (frameTransitions_one T P s) (frameTransitions_mul T P s) a f g hf hg

/-- A multiplicative-group torsor with sections on a covering lower set of opens
has transition data realized by an invertible module. -/
private theorem exists_invertible_frameDescentData
    (hcover : ⨆ U : {U : S.Opens // U ∈ P}, U.val = ⊤) :
    ∃ M : S.Modules, SheafOfModules.isInvertible S M ∧
      Nonempty ((modulesPseudofunctor.toDescentData
        (fun U : {U : S.Opens // U ∈ P} ↦ U.val.ι)).obj M ≅ frameDescentData T P s) :=
  ZariskiGlue.exists_invertible_module_descentIso P (frameDescentData T P s)
    (fun U ↦ ⟨frameDescentDataObjIso T P s U⟩) hcover

end Torsor

section Frames

variable {S : Scheme.{u}} {P : LowerSet S.Opens} {M : S.Modules}
  {D : modulesPseudofunctor.DescentData (fun U : ↥P ↦ U.val.ι)}
  (e : (modulesPseudofunctor.toDescentData
    (fun U : ↥P ↦ U.val.ι)).obj M ≅ D)

private def pulledFrame {Y : Scheme.{u}} (a : Y ⟶ S) {U : {U : S.Opens // U ∈ P}}
    (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) :
    (pullback f).obj (D.obj U) ≅ (pullback a).obj M :=
  (pullback f).mapIso (Pseudofunctor.DescentData.isoApp e.symm U) ≪≫
    ((modulesPseudofunctor.compIso U.val.ι.op f.op a.op (by rw [← op_comp, hf]) M).symm :
      (pullback f).obj ((pullback U.val.ι).obj M) ≅ (pullback a).obj M)

private lemma pulledFrame_hom {Y : Scheme.{u}} (a : Y ⟶ S)
    {U : {U : S.Opens // U ∈ P}} (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) :
    (pulledFrame e a f hf).hom =
      (pullback f).map (Pseudofunctor.DescentData.isoApp e.symm U).hom ≫
        ((modulesPseudofunctor.compIso U.val.ι.op f.op a.op (by rw [← op_comp, hf]) M).inv :
          (pullback f).obj ((pullback U.val.ι).obj M) ⟶ (pullback a).obj M) :=
  rfl

private lemma frameChange_comp_pulledFrame {Y : Scheme.{u}} (a : Y ⟶ S)
    {U V : {U : S.Opens // U ∈ P}}
    (f : Y ⟶ U.val.toScheme) (f' : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hf' : f' ≫ V.val.ι = a) :
    D.hom a f f' hf hf' ≫
      (pulledFrame e a f' hf').hom = (pulledFrame e a f hf).hom := by
  rw [pulledFrame_hom, pulledFrame_hom]
  exact Pseudofunctor.DescentData.isoApp_hom_compIso_inv (F := modulesPseudofunctor)
    (f := fun U : {U : S.Opens // U ∈ P} ↦ U.val.ι)
    (D := D) (M := M) e.symm a (i := U) (j := V) f f' hf hf'

end Frames

section LocalSections

variable {S : Scheme.{u}} {P : LowerSet S.Opens}
  {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ Scheme.fpqcTopology}
  {M : S.Modules} [M.IsQuasicoherent]
  {D : modulesPseudofunctor.DescentData (fun U : ↥P ↦ U.val.ι)}
  (e : (modulesPseudofunctor.toDescentData
    (fun U : ↥P ↦ U.val.ι)).obj M ≅ D)

private def descendedSection (U : ↥P) (b : 𝟙_ U.val.toScheme.Modules ≅ D.obj U) :
    (frameSheaf M hJ).obj.obj (op (Over.mk U.val.ι)) :=
  (frameSheafObjEquiv M (Over.mk U.val.ι)).symm
    (pullbackObjUnitIso U.val.ι ≪≫ b ≪≫ (Pseudofunctor.DescentData.isoApp e U).symm)

private lemma descendedSection_map_eq_pulledFrame {Y : Scheme.{u}} (a : Y ⟶ S)
    {U : ↥P} (b : 𝟙_ U.val.toScheme.Modules ≅ D.obj U)
    (f : Y ⟶ U.val.toScheme) (hf : f ≫ U.val.ι = a) :
    (frameSheafObjEquiv M (Over.mk a)
      ((frameSheaf M hJ).obj.map (Over.homMk f hf : Over.mk a ⟶ Over.mk U.val.ι).op
        (descendedSection e U b))).hom =
      (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso f).inv ≫
        (pullback f).map b.hom ≫ (pulledFrame e a f hf).hom := by
  subst a
  rw [frameSheafObjEquiv_map_hom, descendedSection, Equiv.apply_symm_apply]
  simp only [Iso.trans_hom]
  let frame := b.hom ≫ (Pseudofunctor.DescentData.isoApp e U).inv
  refine (pullHom_unit_frame U.val.ι f frame).trans ?_
  let c := modulesPseudofunctor.compIso U.val.ι.op f.op (f ≫ U.val.ι).op
    (by rw [op_comp]) M
  have hc : c.inv = (pullbackComp f U.val.ι).hom.app M :=
    (Pseudofunctor.compIso_inv _ _ _ _ _ _).trans
      ((modulesPseudofunctor_mapComp'_inv_toNatTrans_app U.val.ι f _ rfl M).trans
        (Category.comp_id _))
  have he := congrArg Iso.hom (Pseudofunctor.DescentData.isoApp_symm e U)
  dsimp only [c] at hc
  dsimp only [frame]
  rw [pulledFrame_hom, he, hc]
  exact congrArg ((pullbackObjUnitIso (f ≫ U.val.ι)).hom ≫ (pullbackObjUnitIso f).inv ≫ ·)
    ((pullback f).map_comp_assoc b.hom (Pseudofunctor.DescentData.isoApp e U).inv
      ((pullbackComp f U.val.ι).hom.app M))

private lemma descendedSection_overlap_of_frameChange
    (b : ∀ U : ↥P, 𝟙_ U.val.toScheme.Modules ≅ D.obj U)
    {Y : Scheme.{u}} (a : Y ⟶ S) {U V : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) (r : Γ(Y, ⊤)ˣ)
    (hr : (pullback f).map (b U).hom ≫ D.hom a f g hf hg =
      frameChange f g r ≫ (pullback g).map (b V).hom) :
    Scheme.GmGrpObjEquiv (J := J) (hJ := hJ) (Over.mk a) r •
      (frameSheaf M hJ).obj.map (Over.homMk f hf : Over.mk a ⟶ Over.mk U.val.ι).op
        (descendedSection e U (b U)) =
      (frameSheaf M hJ).obj.map (Over.homMk g hg : Over.mk a ⟶ Over.mk V.val.ι).op
        (descendedSection e V (b V)) := by
  apply (frameSheafObjEquiv M (Over.mk a)).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_GmGrpObjEquiv_smul, Iso.trans_hom, asIso_hom,
    descendedSection_map_eq_pulledFrame (hJ := hJ) e a (b U) f hf,
    descendedSection_map_eq_pulledFrame (hJ := hJ) e a (b V) g hg]
  simp only [Over.mk_hom]
  have h := frameChange_comp_pulledFrame e a f g hf hg
  have he : frameChange f g r ≫ ((pullback g).map (b V).hom ≫ (pulledFrame e a g hg).hom) =
      (pullback f).map (b U).hom ≫ (pulledFrame e a f hf).hom := by
    rw [← Category.assoc, ← hr]
    exact (Category.assoc _ _ _).trans (congrArg ((pullback f).map (b U).hom ≫ ·) h)
  simpa only [Category.assoc] using eq_frame_of_frameChange a f g r M _ _ he

end LocalSections

section BigLocalSections

variable {S : Scheme.{u}} {P : LowerSet S.Opens}
  {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ Scheme.fpqcTopology}
  {T : Sheaf.Torsor (Scheme.GmGrp S J hJ)}
  {s : ∀ U : ↥P, T.sheaf.obj.obj (op (Over.mk U.val.ι))}
  {M : S.Modules} [M.IsQuasicoherent]
  (e : (modulesPseudofunctor.toDescentData
    (fun U : ↥P ↦ U.val.ι)).obj M ≅ frameDescentData T P s)

private lemma descendedSection_overlap {Y : Scheme.{u}} (a : Y ⟶ S)
    {U V : {U : S.Opens // U ∈ P}} (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) :
    Scheme.GmGrpObjEquiv (J := J) (hJ := hJ) (Over.mk a)
        (frameRatio T (localFrame T P s a f hf) (localFrame T P s a g hg)) •
      (frameSheaf M hJ).obj.map (Over.homMk f hf : Over.mk a ⟶ Over.mk U.val.ι).op
        (descendedSection e U (frameDescentDataObjIso T P s U)) =
      (frameSheaf M hJ).obj.map (Over.homMk g hg : Over.mk a ⟶ Over.mk V.val.ι).op
        (descendedSection e V (frameDescentDataObjIso T P s V)) := by
  exact descendedSection_overlap_of_frameChange (hJ := hJ) e (frameDescentDataObjIso T P s)
    a f g hf hg _
    (frameDescentData_hom T P s a f g hf hg)

end BigLocalSections

section TorsorIsomorphism

variable {S : Scheme.{u}} {P : LowerSet S.Opens}
  {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ Scheme.fpqcTopology}
  {T : Sheaf.Torsor (Scheme.GmGrp S J hJ)}
  {s : ∀ U : {U : S.Opens // U ∈ P}, T.sheaf.obj.obj (op (Over.mk U.val.ι))}
  {M : S.Modules} [M.IsQuasicoherent]
  (e : (modulesPseudofunctor.toDescentData
    (fun U : {U : S.Opens // U ∈ P} ↦ U.val.ι)).obj M ≅ frameDescentData T P s)

private def frameMap {V : Over S} {U : {U : S.Opens // U ∈ P}}
    (f : V ⟶ Over.mk U.val.ι) (p : T.sheaf.obj.obj (op V)) :
    (frameSheaf M hJ).obj.obj (op V) :=
  T.translate (T.sheaf.obj.map f.op (s U))
    ((frameSheaf M hJ).obj.map f.op (descendedSection e U (frameDescentDataObjIso T P s U))) p

private lemma frameMap_eq {W : Over S} {U V : {U : S.Opens // U ∈ P}}
    (f : W ⟶ Over.mk U.val.ι) (g : W ⟶ Over.mk V.val.ι) (p : T.sheaf.obj.obj (op W)) :
    frameMap e f p = frameMap e g p := by
  obtain ⟨Y, a, rfl⟩ := Over.mk_surjective W
  have h := descendedSection_overlap e a f.left g.left (Over.w f) (Over.w g)
  simp only [localFrame, Over.homMk_eta] at h
  let p₁ := T.sheaf.obj.map f.op (s U)
  let p₂ := T.sheaf.obj.map g.op (s V)
  simp only [frameMap, T.translate_eq_smul_sectionRatio (Scheme.GmGrpObjEquiv (Over.mk a))]
  rw [← T.sectionRatio_mul (Scheme.GmGrpObjEquiv (Over.mk a)) p₁ p₂ p,
    map_mul, mul_smul, h]

private lemma map_frameMap {W V : Over S} {U : {U : S.Opens // U ∈ P}}
    (f : V ⟶ Over.mk U.val.ι) (g : W ⟶ V) (p : T.sheaf.obj.obj (op V)) :
    (frameSheaf M hJ).obj.map g.op (frameMap e f p) =
      frameMap e (g ≫ f) (T.sheaf.obj.map g.op p) := by
  simp only [frameMap, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact T.map_translate g.op ((frameSheaf M hJ).obj.map g.op) (frameSheaf_map_smul M g) _ p _

private lemma frameMap_smul {V : Over S} {U : {U : S.Opens // U ∈ P}}
    (f : V ⟶ Over.mk U.val.ι) (a : (Scheme.GmGrp S J hJ).obj.obj (op V))
    (p : T.sheaf.obj.obj (op V)) :
    frameMap e f (a • p) = a • frameMap e f p := by
  exact T.translate_smul _ _ a p

private abbrev frameSieve (P : LowerSet S.Opens) : Sieve (Over.mk (𝟙 S)) :=
  Sieve.ofArrows (fun U : {U : S.Opens // U ∈ P} ↦ Over.mk U.val.ι)
    (fun U ↦ Over.homMk U.val.ι (Category.comp_id _))

private lemma frameSieve_mem (hZ : Scheme.zariskiTopology ≤ J)
    (hcover : ⨆ U : {U : S.Opens // U ∈ P}, U.val = ⊤) :
    frameSieve P ∈ (J.over S) (Over.mk (𝟙 S)) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact hZ _ (S.openCoverOfIsOpenCover Subtype.val hcover).mem_grothendieckTopology

private lemma exists_frameFactor (V : Over S) (h : frameSieve P (Over.mkIdTerminal.from V)) :
    ∃ U : {U : S.Opens // U ∈ P}, Nonempty (V ⟶ Over.mk U.val.ι) := by
  obtain ⟨_, f, _, ⟨U⟩, _⟩ := h
  exact ⟨U, ⟨f⟩⟩

private def localFrameMap {V : Over S} (h : frameSieve P (Over.mkIdTerminal.from V))
    (p : T.sheaf.obj.obj (op V)) : (frameSheaf M hJ).obj.obj (op V) :=
  frameMap e (exists_frameFactor V h).choose_spec.some p

private lemma localFrameMap_eq {V : Over S} {U : {U : S.Opens // U ∈ P}}
    (h : frameSieve P (Over.mkIdTerminal.from V)) (f : V ⟶ Over.mk U.val.ι)
    (p : T.sheaf.obj.obj (op V)) :
    localFrameMap e h p = frameMap e f p :=
  frameMap_eq e _ f p

private lemma localFrameMap_naturality {V W : Over S} (g : W ⟶ V)
    (hV : frameSieve P (Over.mkIdTerminal.from V)) (hW : frameSieve P (Over.mkIdTerminal.from W))
    (p : T.sheaf.obj.obj (op V)) :
    (frameSheaf M hJ).obj.map g.op (localFrameMap e hV p) =
      localFrameMap e hW (T.sheaf.obj.map g.op p) :=
  (map_frameMap e (exists_frameFactor V hV).choose_spec.some g p).trans
    (localFrameMap_eq e hW _ _).symm

private lemma localFrameMap_smul {V : Over S} (h : frameSieve P (Over.mkIdTerminal.from V))
    (a : (Scheme.GmGrp S J hJ).obj.obj (op V)) (p : T.sheaf.obj.obj (op V)) :
    localFrameMap e h (a • p) = a • localFrameMap e h p :=
  frameMap_smul e _ a p

private abbrev frameCoverObj (P : LowerSet S.Opens) : ObjectProperty (Over S) :=
  fun V ↦ frameSieve P (Over.mkIdTerminal.from V)

private lemma frameCoverObj_isCoverDense (hR : frameSieve P ∈ (J.over S) (Over.mk (𝟙 S))) :
    (frameCoverObj P).ι.IsCoverDense (J.over S) :=
  (frameCoverObj P).isCoverDense_ι_of_forall_exists_covering _ fun V ↦
    ⟨_, (J.over S).pullback_stable (Over.mkIdTerminal.from V) hR, fun {W} f hf ↦ by
    let t : Limits.IsTerminal (Over.mk (𝟙 S)) := Over.mkIdTerminal
    -- Membership in the frame subcategory is tested on the unique map to the terminal object.
    change frameSieve P (t.from W)
    exact (t.hom_ext (f ≫ t.from V) (t.from W)) ▸ hf⟩

private def localFramePresheafHom :
    (frameCoverObj P).ι.op ⋙ T.sheaf.obj ⟶ (frameCoverObj P).ι.op ⋙ (frameSheaf M hJ).obj where
  app V := ↾fun p ↦ localFrameMap e V.unop.property p
  naturality V W f := by
    ext p
    exact (localFrameMap_naturality e f.unop.hom V.unop.property W.unop.property p).symm

private def descendedFrameTorsorHom [SheafOfModules.isInvertible S M]
    (hZ : Scheme.zariskiTopology ≤ J)
    (hR : frameSieve P ∈ (J.over S) (Over.mk (𝟙 S))) : T ⟶ frameTorsor M hJ hZ := by
  classical
  letI := frameCoverObj_isCoverDense hR
  exact Sheaf.Torsor.homOfCoverDense (frameCoverObj P) (localFramePresheafHom e)
    (fun V a p ↦ localFrameMap_smul e V.property a p)

end TorsorIsomorphism

/-- A multiplicative-group torsor trivialized on a covering lower set of opens is the frame
torsor of an invertible sheaf. -/
public theorem exists_frameTorsorIso_of_isOpenCover {S : Scheme.{u}}
    {J : GrothendieckTopology Scheme.{u}}
    {hJ : J ≤ Scheme.fpqcTopology} (hZ : Scheme.zariskiTopology ≤ J)
    (T : Sheaf.Torsor (Scheme.GmGrp S J hJ)) (P : LowerSet S.Opens)
    (hcover : ⨆ U : {U : S.Opens // U ∈ P}, U.val = ⊤)
    (s : ∀ U : {U : S.Opens // U ∈ P}, T.sheaf.obj.obj (op (Over.mk U.val.ι))) :
    ∃ L : InvertibleSheaf S, Nonempty (T ≅ frameTorsor L.obj hJ hZ) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_invertible_frameDescentData T P s hcover
  have : SheafOfModules.isInvertible S M := hM
  exact ⟨⟨M, hM⟩, ⟨asIso (descendedFrameTorsorHom e hZ (frameSieve_mem hZ hcover))⟩⟩

private abbrev zariski_le_fpqc : Scheme.zariskiTopology.{u} ≤ Scheme.fpqcTopology :=
  Scheme.zariskiTopology_le_fpqcTopology

private def opensWithSection {S : Scheme.{u}}
    (T : Sheaf.Torsor (Scheme.GmGrp S Scheme.zariskiTopology zariski_le_fpqc)) :
    LowerSet S.Opens where
  carrier := {U | Nonempty (T.sheaf.obj.obj (op (Over.mk U.ι)))}
  lower' := fun U V h ⟨p⟩ ↦
    ⟨T.sheaf.obj.map (Over.homMk (S.homOfLE h) (S.homOfLE_ι h) :
      Over.mk V.ι ⟶ Over.mk U.ι).op p⟩

private lemma opensWithSection_covers {S : Scheme.{u}}
    (T : Sheaf.Torsor (Scheme.GmGrp S Scheme.zariskiTopology zariski_le_fpqc)) :
    ⨆ U : {U : S.Opens // U ∈ opensWithSection T}, U.val = ⊤ := by
  have hR := T.coversTop
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ Over.mkIdTerminal,
    GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨(𝒰 : S.OpenCover), h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  have hU (i : 𝒰.I₀) : (𝒰.f i).opensRange ∈ opensWithSection T := by
    let f := 𝒰.f i
    have h := (Sieve.overEquiv_iff _ f).mp (h𝒰 _ _ (.mk i))
    obtain ⟨⟨W, ⟨p⟩⟩, ⟨a⟩⟩ := h
    let b : Over.mk f.opensRange.ι ⟶ Over.mk (f ≫ 𝟙 S) :=
      Over.homMk f.isoOpensRange.inv (by rw [Category.comp_id]; exact f.isoOpensRange_inv_comp)
    exact ⟨T.sheaf.obj.map (b ≫ a).op p⟩
  apply top_unique
  rw [← 𝒰.iSup_opensRange]
  exact iSup_le fun i ↦ le_iSup (fun U : {U : S.Opens // U ∈ opensWithSection T} ↦ U.val)
    ⟨_, hU i⟩

/-- Every torsor under the multiplicative group on the big Zariski site is the frame torsor
of an invertible sheaf. -/
public theorem exists_frameTorsorIso_zariski {S : Scheme.{u}}
    (T : Sheaf.Torsor
      (Scheme.GmGrp S Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology)) :
    ∃ L : InvertibleSheaf S,
      Nonempty (T ≅ frameTorsor L.obj Scheme.zariskiTopology_le_fpqcTopology le_rfl) :=
  exists_frameTorsorIso_of_isOpenCover le_rfl T (opensWithSection T)
    (opensWithSection_covers T) fun U ↦ U.property.some

namespace LineBundleClass

/-- Line-bundle classes are in bijection with multiplicative-group torsor classes on the big
Zariski site, via their frame torsors. -/
public def frameTorsorClassEquivZariski (S : Scheme.{u}) :
    LineBundleClass S ≃ Sheaf.NonabelianH1
      (Scheme.GmGrp S Scheme.zariskiTopology Scheme.zariskiTopology_le_fpqcTopology) :=
  Equiv.ofBijective (frameTorsorClass zariski_le_fpqc le_rfl)
    ⟨frameTorsorClass_injective zariski_le_fpqc le_rfl, fun x ↦ by
      obtain ⟨T, rfl⟩ := Sheaf.NonabelianH1.mk_surjective x
      obtain ⟨L, ⟨e⟩⟩ := exists_frameTorsorIso_zariski T
      refine ⟨mk L, ?_⟩
      rw [frameTorsorClass_mk]
      exact Sheaf.NonabelianH1.mk_eq_mk_iff.mpr ⟨e.symm⟩⟩

/-- The classification sends a line bundle to its frame torsor class. -/
@[simp]
public theorem frameTorsorClassEquivZariski_apply {S : Scheme.{u}} (L : LineBundleClass S) :
    frameTorsorClassEquivZariski S L =
      frameTorsorClass Scheme.zariskiTopology_le_fpqcTopology le_rfl L := by
  exact Equiv.ofBijective_apply _ _ _

end LineBundleClass

section OpenTransitions

variable {S : Scheme.{u}}

private def unitsOnOpen (U : S.Opens) :
    Γ(U.toScheme, ⊤)ˣ ≃* S.restrictedZariskiUnits.obj.obj (op U) :=
  Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) (Over.mk U.ι)

private lemma unitsOnOpen_map {U V : S.Opens} (i : U ⟶ V) (r : Γ(V.toScheme, ⊤)ˣ) :
    S.restrictedZariskiUnits.obj.map i.op (unitsOnOpen V r) =
      unitsOnOpen U (Units.map (S.homOfLE i.le).appTop.hom r) :=
  Scheme.GmGrp_map_GmGrpObjEquiv (S.restrictFunctor.map i) r

private abbrev ratioOfOpenSections (T : Sheaf.Torsor S.restrictedZariskiUnits)
    {U : S.Opens} (p q : T.sheaf.obj.obj (op U)) :
    Γ(U.toScheme, ⊤)ˣ :=
  T.sectionRatio (unitsOnOpen U) p q

private def restrictLocalFrame (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {U : S.Opens} (V : ↥P) (h : U ≤ V.val) :
    T.sheaf.obj.obj (op U) :=
  T.sheaf.obj.map (homOfLE h).op (s V)

private lemma map_openFrame (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {U V : S.Opens} (i : U ⟶ V) (W : ↥P) (h : V ≤ W.val) :
    T.sheaf.obj.map i.op (restrictLocalFrame T P s (U := V) W h) =
      restrictLocalFrame T P s (U := U) W (i.le.trans h) := by
  let j : V ⟶ W.val := homOfLE h
  let k : U ⟶ W.val := homOfLE (i.le.trans h)
  have eq : k.op = j.op ≫ i.op :=
    (congrArg Quiver.Hom.op (Subsingleton.elim k (i ≫ j))).trans op_comp
  exact (ConcreteCategory.congr_hom ((T.sheaf.obj.map_comp j.op i.op).symm) (s W)).trans
    (congrArg (fun f ↦ T.sheaf.obj.map f (s W)) eq.symm)

private def openTransition (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {U : S.Opens} (V W : ↥P) (hV : U ≤ V.val) (hW : U ≤ W.val) :
    Γ(U.toScheme, ⊤)ˣ :=
  ratioOfOpenSections T (U := U) (restrictLocalFrame T P s (U := U) V hV)
    (restrictLocalFrame T P s (U := U) W hW)

private lemma openTransition_map (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {U V : S.Opens} (i : U ⟶ V) (W K : ↥P)
    (hW : V ≤ W.val) (hK : V ≤ K.val) :
    Units.map (S.homOfLE i.le).appTop.hom (openTransition T P s W K hW hK) =
      openTransition T P s W K (i.le.trans hW) (i.le.trans hK) := by
  exact (T.sectionRatio_map _ _ i.op _ (unitsOnOpen_map i) (restrictLocalFrame T P s W hW)
    (restrictLocalFrame T P s K hK)).trans
    (congrArg₂ (ratioOfOpenSections T (U := U)) (map_openFrame T P s i W hW)
      (map_openFrame T P s i K hK))

end OpenTransitions

section BaseChange

variable {S : Scheme.{u}}

private def transitionOnScheme (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) (U V : ↥P)
    (hU : Set.range a ⊆ U.val) (hV : Set.range a ⊆ V.val) : Γ(Y, ⊤)ˣ :=
  pullUnits (factorThroughOpen a (U.val ⊓ V.val) (fun _ hx ↦ ⟨hU hx, hV hx⟩))
    (openTransition T P s U V inf_le_left inf_le_right)

private lemma transitionOnScheme_eq_of_le (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) (U V : ↥P)
    (hU : Set.range a ⊆ U.val) (hV : Set.range a ⊆ V.val)
    (W : S.Opens) (hW : Set.range a ⊆ W) (hWU : W ≤ U.val) (hWV : W ≤ V.val) :
    transitionOnScheme T P s a U V hU hV =
      pullUnits (factorThroughOpen a W hW) (openTransition T P s U V hWU hWV) := by
  let k : W ⟶ U.val ⊓ V.val := homOfLE (le_inf hWU hWV)
  have hUV : Set.range a ⊆ U.val ⊓ V.val := fun _ hx ↦ ⟨hU hx, hV hx⟩
  have hk : factorThroughOpen a W hW ≫ S.homOfLE k.le =
      factorThroughOpen a (U.val ⊓ V.val) hUV := by
    apply (cancel_mono (U.val ⊓ V.val).ι).1
    rw [Category.assoc, S.homOfLE_ι, factorThroughOpen_ι, factorThroughOpen_ι]
  have h : (S.homOfLE k.le).pullUnits (openTransition T P s U V inf_le_left inf_le_right) =
      openTransition T P s U V hWU hWV := by
    apply Units.ext
    rw [val_pullUnits]
    exact congrArg Units.val (openTransition_map T P s k U V inf_le_left inf_le_right)
  exact (congrArg (fun f ↦ pullUnits f (openTransition T P s U V inf_le_left inf_le_right))
      hk.symm).trans
    ((pullUnits_comp (factorThroughOpen a W hW) (S.homOfLE k.le) _).symm.trans
      (congrArg (pullUnits (factorThroughOpen a W hW)) h))

private lemma transitionOnScheme_map (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y Z : Scheme.{u}} (a : Y ⟶ S) (g : Z ⟶ Y) (U V : ↥P)
    (hU : Set.range a ⊆ U.val) (hV : Set.range a ⊆ V.val)
    (hU' : Set.range (g ≫ a) ⊆ U.val) (hV' : Set.range (g ≫ a) ⊆ V.val) :
    pullUnits g (transitionOnScheme T P s a U V hU hV) =
      transitionOnScheme T P s (g ≫ a) U V hU' hV' := by
  let W := U.val ⊓ V.val
  have hW : Set.range a ⊆ W := fun x hx ↦ ⟨hU hx, hV hx⟩
  have hW' : Set.range (g ≫ a) ⊆ W := fun x hx ↦ ⟨hU' hx, hV' hx⟩
  have h : g ≫ factorThroughOpen a W hW = factorThroughOpen (g ≫ a) W hW' := by
    apply (cancel_mono W.ι).1
    rw [Category.assoc, factorThroughOpen_ι, factorThroughOpen_ι]
  exact (pullUnits_comp g (factorThroughOpen a W hW) _).trans
    (congrArg (fun f ↦ pullUnits f (openTransition T P s U V inf_le_left inf_le_right)) h)

private lemma transitionOnScheme_one (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) (U : ↥P)
    (hU : Set.range a ⊆ U.val) : transitionOnScheme T P s a U U hU hU = 1 := by
  rw [transitionOnScheme_eq_of_le T P s a U U hU hU U.val hU le_rfl le_rfl, openTransition,
    ratioOfOpenSections, T.sectionRatio_self, map_one]

private lemma transitionOnScheme_mul (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) (U V W : ↥P)
    (hU : Set.range a ⊆ U.val) (hV : Set.range a ⊆ V.val) (hW : Set.range a ⊆ W.val) :
    transitionOnScheme T P s a V W hV hW * transitionOnScheme T P s a U V hU hV =
      transitionOnScheme T P s a U W hU hW := by
  let Z := U.val ⊓ V.val ⊓ W.val
  have hZ : Set.range a ⊆ Z := fun x hx ↦ ⟨⟨hU hx, hV hx⟩, hW hx⟩
  have hu : Z ≤ U.val := inf_le_left.trans inf_le_left
  have hv : Z ≤ V.val := inf_le_left.trans inf_le_right
  have hw : Z ≤ W.val := inf_le_right
  rw [transitionOnScheme_eq_of_le T P s a V W hV hW Z hZ hv hw,
    transitionOnScheme_eq_of_le T P s a U V hU hV Z hZ hu hv,
    transitionOnScheme_eq_of_le T P s a U W hU hW Z hZ hu hw,
    ← map_mul, openTransition, openTransition, openTransition, ratioOfOpenSections,
    ratioOfOpenSections, ratioOfOpenSections, T.sectionRatio_mul]

private lemma transitionOnOpen (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    (W : S.Opens) (U V : ↥P) (hWU : W ≤ U.val) (hWV : W ≤ V.val)
    (hU : Set.range W.ι ⊆ U.val) (hV : Set.range W.ι ⊆ V.val) :
    transitionOnScheme T P s W.ι U V hU hV = openTransition T P s U V hWU hWV := by
  have hW : Set.range W.ι ⊆ W := W.range_ι.le
  have h : factorThroughOpen W.ι W hW = 𝟙 _ := by
    apply (cancel_mono W.ι).1
    rw [factorThroughOpen_ι, Category.id_comp]
  rw [transitionOnScheme_eq_of_le T P s W.ι U V hU hV W hW hWU hWV, h, pullUnits_id]

/-- The transition units of local sections of a small Zariski torsor define
module descent data with local copies of the structure sheaf. -/
private abbrev smallFrameTransitions (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val)) : FrameTransitions P :=
  fun {_} a {U V} f g hf hg ↦ transitionOnScheme T P s a U V
    (range_subset_of_factor a f hf) (range_subset_of_factor a g hg)

private lemma smallFrameTransitions_map (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y Z : Scheme.{u}} (a : Y ⟶ S) (k : Z ⟶ Y) {U V : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) :
    Units.map k.appTop.hom (smallFrameTransitions T P s a f g hf hg) =
      smallFrameTransitions T P s (k ≫ a) (k ≫ f) (k ≫ g)
        (by rw [Category.assoc, hf]) (by rw [Category.assoc, hg]) := by
  apply Units.ext
  exact (val_pullUnits k _).symm.trans
    (congrArg Units.val (transitionOnScheme_map T P s a k U V _ _ _ _))

private lemma smallFrameTransitions_one (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) {U : ↥P} (f : Y ⟶ U.val.toScheme)
    (hf : f ≫ U.val.ι = a) : smallFrameTransitions T P s a f f hf hf = 1 :=
  transitionOnScheme_one T P s a U (range_subset_of_factor a f hf)

private lemma smallFrameTransitions_mul (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    {Y : Scheme.{u}} (a : Y ⟶ S) {U V W : ↥P}
    (f : Y ⟶ U.val.toScheme) (g : Y ⟶ V.val.toScheme) (k : Y ⟶ W.val.toScheme)
    (hf : f ≫ U.val.ι = a) (hg : g ≫ V.val.ι = a) (hk : k ≫ W.val.ι = a) :
    smallFrameTransitions T P s a g k hg hk * smallFrameTransitions T P s a f g hf hg =
      smallFrameTransitions T P s a f k hf hk :=
  transitionOnScheme_mul T P s a U V W _ _ _

private def smallFrameDescentData (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val)) :
    modulesPseudofunctor.DescentData (fun U : ↥P ↦ U.val.ι) :=
  descentDataOfTransitions (smallFrameTransitions T P s) (smallFrameTransitions_map T P s)
    (smallFrameTransitions_one T P s) (smallFrameTransitions_mul T P s)

private def smallFrameDescentDataObjIso (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val)) (U : ↥P) :
    𝟙_ U.val.toScheme.Modules ≅ (smallFrameDescentData T P s).obj U :=
  descentDataOfTransitionsObjIso (smallFrameTransitions T P s) (smallFrameTransitions_map T P s)
    (smallFrameTransitions_one T P s) (smallFrameTransitions_mul T P s) U

private lemma smallFrameDescentData_hom_onOpen
    (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    (W : S.Opens) (U V : ↥P) (hWU : W ≤ U.val) (hWV : W ≤ V.val) :
    (pullback (S.homOfLE hWU)).map (smallFrameDescentDataObjIso T P s U).hom ≫
        (smallFrameDescentData T P s).hom W.ι
          (S.homOfLE hWU) (S.homOfLE hWV) (S.homOfLE_ι hWU) (S.homOfLE_ι hWV) =
      frameChange (S.homOfLE hWU) (S.homOfLE hWV) (openTransition T P s U V hWU hWV).val ≫
        (pullback (S.homOfLE hWV)).map (smallFrameDescentDataObjIso T P s V).hom := by
  have h := descentDataOfTransitions_hom (smallFrameTransitions T P s)
    (smallFrameTransitions_map T P s) (smallFrameTransitions_one T P s)
    (smallFrameTransitions_mul T P s) W.ι (S.homOfLE hWU) (S.homOfLE hWV)
    (S.homOfLE_ι hWU) (S.homOfLE_ι hWV)
  simp only [smallFrameTransitions, transitionOnOpen T P s W U V hWU hWV] at h
  exact h

end BaseChange

/-- Transition data from local sections of a small Zariski torsor are realized by
an invertible module when the opens carrying those sections cover the scheme. -/
private theorem exists_invertible_smallFrameDescentData {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits)
    (P : LowerSet S.Opens) (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))
    (hcover : ⨆ U : ↥P, U.val = ⊤) :
    ∃ M : S.Modules, SheafOfModules.isInvertible S M ∧
      Nonempty ((modulesPseudofunctor.toDescentData
        (fun U : ↥P ↦ U.val.ι)).obj M ≅ smallFrameDescentData T P s) :=
  ZariskiGlue.exists_invertible_module_descentIso P (smallFrameDescentData T P s)
    (fun U ↦ ⟨smallFrameDescentDataObjIso T P s U⟩) hcover

private def smallOpensWithSection {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits) : LowerSet S.Opens where
  carrier := {U | Nonempty (T.sheaf.obj.obj (op U))}
  lower' := fun _ _ h ⟨p⟩ ↦ ⟨T.sheaf.obj.map (homOfLE h).op p⟩

private lemma smallOpensWithSection_covers {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits) :
    ⨆ U : ↥(smallOpensWithSection T), U.val = ⊤ :=
  (Opens.coversTop_iff S (fun U : ↥(smallOpensWithSection T) ↦ U.val)).1 T.coversTop

/-- The frame torsor of an invertible module restricted to the opens. -/
public abbrev _root_.AlgebraicGeometry.Scheme.Modules.smallFrameTorsor
    {S : Scheme.{u}} (M : S.Modules)
    [SheafOfModules.isInvertible S M] : Sheaf.Torsor S.restrictedZariskiUnits :=
  (frameTorsor M Scheme.zariskiTopology_le_fpqcTopology le_rfl).restrict
    (Opens.grothendieckTopology S) S.restrictFunctor

section LocalComparison

variable {S : Scheme.{u}} {T : Sheaf.Torsor S.restrictedZariskiUnits}
  {P : LowerSet S.Opens} {s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val)}
  {M : S.Modules} [M.IsQuasicoherent]
  (e : (modulesPseudofunctor.toDescentData (fun U : ↥P ↦ U.val.ι)).obj M ≅
    smallFrameDescentData T P s)

variable [SheafOfModules.isInvertible S M]

private def descendedSmallFrame (U : ↥P) :
    M.smallFrameTorsor.sheaf.obj.obj (op U.val) :=
  descendedSection (hJ := zariski_le_fpqc) e U (smallFrameDescentDataObjIso T P s U)

private lemma descendedSmallFrame_overlap (W : S.Opens)
    (U V : ↥P) (i : W ⟶ U.val) (j : W ⟶ V.val) :
    unitsOnOpen W (openTransition T P s U V i.le j.le) •
      M.smallFrameTorsor.sheaf.obj.map i.op (descendedSmallFrame e U) =
      M.smallFrameTorsor.sheaf.obj.map j.op (descendedSmallFrame e V) := by
  exact descendedSection_overlap_of_frameChange (hJ := zariski_le_fpqc) e
    (smallFrameDescentDataObjIso T P s) W.ι
    (S.homOfLE i.le) (S.homOfLE j.le) (S.homOfLE_ι i.le) (S.homOfLE_ι j.le)
    (openTransition T P s U V i.le j.le)
    (smallFrameDescentData_hom_onOpen T P s W U V i.le j.le)

private def localSmallFrameMap (U : ↥P) (p : T.sheaf.obj.obj (op U.val)) :
    M.smallFrameTorsor.sheaf.obj.obj (op U.val) :=
  T.translate (s U) (descendedSmallFrame e U) p

private lemma localSmallFrameMap_smul (U : ↥P)
    (a : S.restrictedZariskiUnits.obj.obj (op U.val)) (p : T.sheaf.obj.obj (op U.val)) :
    localSmallFrameMap e U (a • p) = a • localSmallFrameMap e U p := by
  exact T.translate_smul _ _ a p

private lemma localSmallFrameMap_base (U : ↥P) :
    localSmallFrameMap e U (s U) = descendedSmallFrame e U := by
  exact T.translate_self _ _

private lemma openTransition_smul_map (U V : ↥P) (i : V.val ⟶ U.val) :
    unitsOnOpen V.val (openTransition T P s U V i.le le_rfl) •
      T.sheaf.obj.map i.op (s U) = s V := by
  have hi : homOfLE i.le = i := Subsingleton.elim _ _
  have hj : homOfLE (le_rfl : V.val ≤ V.val) = 𝟙 V.val := Subsingleton.elim _ _
  have hi' : restrictLocalFrame T P s (U := V.val) U i.le = T.sheaf.obj.map i.op (s U) :=
    congrArg (fun f : V.val ⟶ U.val ↦ T.sheaf.obj.map f.op (s U)) hi
  have hj' : restrictLocalFrame T P s (U := V.val) V le_rfl = s V := by
    unfold restrictLocalFrame
    rw [hj, op_id]
    exact ConcreteCategory.congr_hom (T.sheaf.obj.map_id _) (s V)
  exact (congrArg (fun p ↦ unitsOnOpen V.val (openTransition T P s U V i.le le_rfl) • p)
    hi'.symm).trans ((T.sectionRatio_smul (unitsOnOpen V.val) _ _).trans hj')

private lemma localSmallFrameMap_map_base (U V : ↥P) (i : V.val ⟶ U.val) :
    localSmallFrameMap e V (T.sheaf.obj.map i.op (s U)) =
      M.smallFrameTorsor.sheaf.obj.map i.op (descendedSmallFrame e U) := by
  let a := unitsOnOpen V.val (openTransition T P s U V i.le le_rfl)
  have hs := congrArg (localSmallFrameMap e V) (openTransition_smul_map (T := T) (s := s) U V i)
  rw [localSmallFrameMap_smul, localSmallFrameMap_base] at hs
  have h := descendedSmallFrame_overlap e V.val U V i (𝟙 V.val)
  rw [op_id] at h
  have hid : M.smallFrameTorsor.sheaf.obj.map (𝟙 (op V.val)) (descendedSmallFrame e V) =
      descendedSmallFrame e V :=
    ConcreteCategory.congr_hom (M.smallFrameTorsor.sheaf.obj.map_id _) _
  exact (MulAction.injective a) (hs.trans (hid.symm.trans h.symm))

private lemma localSmallFrameMap_naturality (U V : ↥P) (i : V.val ⟶ U.val)
    (p : T.sheaf.obj.obj (op U.val)) :
    M.smallFrameTorsor.sheaf.obj.map i.op (localSmallFrameMap e U p) =
      localSmallFrameMap e V (T.sheaf.obj.map i.op p) := by
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq (S.restrictedZariskiUnits.obj.obj (op U.val))
    (s U) p
  rw [localSmallFrameMap_smul, localSmallFrameMap_base, M.smallFrameTorsor.map_smul,
    T.map_smul, localSmallFrameMap_smul, localSmallFrameMap_map_base]

private abbrev smallCoverObj (P : LowerSet S.Opens) : ObjectProperty S.Opens :=
  fun U ↦ U ∈ P

private lemma smallCoverObj_isCoverDense (P : LowerSet S.Opens)
    (hcover : ⨆ U : ↥P, U.val = ⊤) :
    (smallCoverObj P).ι.IsCoverDense (Opens.grothendieckTopology S) :=
  (smallCoverObj P).isCoverDense_ι_of_forall_exists_covering _ fun U ↦
    ⟨_, (Opens.coversTop_iff S (fun W : ↥P ↦ W.val)).2 hcover U, by
      rintro V f ⟨W, ⟨i⟩⟩
      exact P.lower' i.le W.property⟩

private def localSmallFramePresheafHom :
    (smallCoverObj P).ι.op ⋙ T.sheaf.obj ⟶
      (smallCoverObj P).ι.op ⋙ M.smallFrameTorsor.sheaf.obj where
  app U := ↾fun p ↦ localSmallFrameMap e ⟨U.unop.obj, U.unop.property⟩ p
  naturality U V i := by
    ext p
    exact (localSmallFrameMap_naturality e ⟨U.unop.obj, U.unop.property⟩
      ⟨V.unop.obj, V.unop.property⟩ i.unop.hom p).symm

private def descendedSmallTorsorHom (hcover : ⨆ U : ↥P, U.val = ⊤) :
    T ⟶ M.smallFrameTorsor := by
  classical
  letI := smallCoverObj_isCoverDense P hcover
  exact Sheaf.Torsor.homOfCoverDense (smallCoverObj P) (localSmallFramePresheafHom e)
    (fun V a p ↦ localSmallFrameMap_smul e ⟨V.obj, V.property⟩ a p)

end LocalComparison

/-- A small Zariski torsor under the restricted multiplicative group is realized by
the restricted frame torsor of an invertible sheaf. -/
public theorem exists_frameTorsorIso_smallZariski {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits) :
    ∃ L : InvertibleSheaf S, Nonempty (T ≅ L.obj.smallFrameTorsor) := by
  let P := smallOpensWithSection T
  let s (U : ↥P) := U.property.some
  have hcover := smallOpensWithSection_covers T
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_invertible_smallFrameDescentData T P s hcover
  have : SheafOfModules.isInvertible S M := hM
  exact ⟨⟨M, hM⟩, ⟨asIso (descendedSmallTorsorHom e hcover)⟩⟩

end TauCeti.AlgebraicGeometry
