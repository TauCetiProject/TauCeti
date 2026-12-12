/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Zariski
public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.FrameTorsor
import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Opens

/-!
# Zariski descent of line bundles

A covering family of local sections of a small Zariski torsor gives a unit cocycle on
the pairwise intersections. Gluing the cocycle produces an invertible module. Its small
frame torsor realizes the original torsor through the matching local frames.

## References

* [Stacks Project, Theorem 59.24.1 (03P8)](https://stacks.math.columbia.edu/tag/03P8).
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent Scheme.Hom Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

private abbrev zariski_le_fpqc : Scheme.zariskiTopology.{u} ≤ Scheme.fpqcTopology :=
  Scheme.zariskiTopology_le_fpqcTopology

section OpenTransitions

variable {S : Scheme.{u}}

private abbrev ratioOfOpenSections (T : Sheaf.Torsor S.restrictedZariskiUnits)
    {U : S.Opens} (p q : T.sheaf.obj.obj (op U)) :
    Γ(U.toScheme, ⊤)ˣ :=
  T.sectionRatio (S.restrictedZariskiUnitsObjEquiv U) p q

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
  exact (T.sectionRatio_map _ _ i.op _
    (S.restrictedZariskiUnits_map_restrictedZariskiUnitsObjEquiv i)
    (restrictLocalFrame T P s W hW) (restrictLocalFrame T P s K hK)).trans
    (congrArg₂ (ratioOfOpenSections T (U := U)) (map_openFrame T P s i W hW)
      (map_openFrame T P s i K hK))

variable {T : Sheaf.Torsor S.restrictedZariskiUnits} {P : LowerSet S.Opens}
  (s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val))

private lemma openTransition_self (U : ↥P) :
    (openTransition T P s U U inf_le_left inf_le_right).val = 1 := by
  simp only [openTransition, ratioOfOpenSections, T.sectionRatio_self, Units.val_one]

private def openCocycle : UnitCocycle (fun U : ↥P ↦ (U.val : S.Opens).ι) := by
  apply UnitCocycle.ofOpens (U := fun U : ↥P ↦ U.val)
    (fun U V ↦ (openTransition T P s U V inf_le_left inf_le_right).val)
  · exact openTransition_self s
  · intro U V W
    let Z : S.Opens := U.val ⊓ V.val ⊓ W.val
    have hU : Z ≤ U.val := inf_le_left.trans inf_le_left
    have hV : Z ≤ V.val := inf_le_left.trans inf_le_right
    have hW : Z ≤ W.val := inf_le_right
    have restrict (A B : ↥P) (h : Z ≤ A.val ⊓ B.val) :
        (S.homOfLE h).appTop (openTransition T P s A B inf_le_left inf_le_right).val =
          (openTransition T P s A B (h.trans inf_le_left) (h.trans inf_le_right)).val :=
      (Units.coe_map _ _).symm.trans
        (congrArg Units.val (openTransition_map T P s (homOfLE h) A B inf_le_left inf_le_right))
    rw [restrict U V (le_inf hU hV), restrict V W (le_inf hV hW), restrict U W (le_inf hU hW)]
    have h := T.sectionRatio_mul (S.restrictedZariskiUnitsObjEquiv Z)
      (restrictLocalFrame T P s U hU) (restrictLocalFrame T P s V hV)
      (restrictLocalFrame T P s W hW)
    rw [mul_comm]
    exact congrArg Units.val h

private lemma openCocycle_val (W : S.Opens) (U V : ↥P) (i : W ⟶ U.val) (j : W ⟶ V.val) :
    (openCocycle s).val (S.homOfLE i.le) (S.homOfLE j.le) (by simp) =
      (openTransition T P s U V i.le j.le).val := by
  rw [openCocycle, UnitCocycle.ofOpens_val]
  have hlift : (isPullback_opens_inf U.val V.val).lift (S.homOfLE i.le)
      (S.homOfLE j.le) (by simp) = S.homOfLE (le_inf i.le j.le) :=
    (isPullback_opens_inf U.val V.val).hom_ext (by simp) (by simp)
  rw [hlift]
  exact (Units.coe_map _ _).symm.trans (congrArg Units.val
    (openTransition_map T P s (homOfLE (le_inf i.le j.le)) U V inf_le_left inf_le_right))

end OpenTransitions

namespace Descent.ZariskiGlue

/-- Module descent data with trivial local objects on a covering lower set of opens
are realized by an invertible module, compatibly with their transition maps. -/
public theorem exists_invertible_module_descentIso (P : LowerSet X.Opens)
    (D : modulesPseudofunctor.DescentData
      (fun U : {U : X.Opens // U ∈ P} ↦ U.val.ι))
    (hD : ∀ U : {U : X.Opens // U ∈ P}, Nonempty (𝟙_ U.val.toScheme.Modules ≅ D.obj U))
    (hcover : ⨆ U : {U : X.Opens // U ∈ P}, U.val = ⊤) :
    ∃ M : X.Modules, SheafOfModules.isInvertible X M ∧
      Nonempty ((modulesPseudofunctor.toDescentData
        (fun U : {U : X.Opens // U ∈ P} ↦ U.val.ι)).obj M ≅ D) := by
  have hqc (U : {U : X.Opens // U ∈ P}) : (D.obj U).IsQuasicoherent := by
    obtain ⟨e⟩ := hD U
    exact (SheafOfModules.isQuasicoherent U.val.toScheme.ringCatSheaf).prop_of_iso e inferInstance
  obtain ⟨M, _, ⟨e⟩⟩ := exists_module_descentIso P D hqc hcover
  refine ⟨M, SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
    ⟨{U : X.Opens // U ∈ P}, Subtype.val, hcover, fun U ↦ ?_⟩, ⟨e⟩⟩
  obtain ⟨b⟩ := hD U
  refine ⟨b ≪≫ (Pseudofunctor.DescentData.isoApp e U).symm ≪≫ ?_⟩
  exact ((restrictFunctorIsoPullback U.val.ι).app M).symm

end Descent.ZariskiGlue

section LocalComparison

variable {S : Scheme.{u}} {T : Sheaf.Torsor S.restrictedZariskiUnits}
  {P : LowerSet S.Opens} {s : ∀ U : ↥P, T.sheaf.obj.obj (op U.val)}
  {N : S.Modules} [N.IsQuasicoherent] [SheafOfModules.isInvertible S N]
  (e : (qcohPseudofunctor.toDescentData (fun U : ↥P ↦ U.val.ι)).obj
    (⟨N, inferInstance⟩ : QuasicoherentSheaf S) ≅
    (openCocycle s).twist ((qcohPseudofunctor.toDescentData
      (fun U : ↥P ↦ U.val.ι)).obj (𝟙_ (QuasicoherentSheaf S))))

private def descendedSmallFrame (U : ↥P) :
    (Scheme.Modules.smallFrameTorsor N).sheaf.obj.obj (op U.val) :=
  (Scheme.Modules.smallFrameTorsorObjEquiv N (op U.val)).symm
    ((frameSheafObjEquiv (hJ := zariski_le_fpqc) N (Over.mk U.val.ι)).symm
      ((CategoryTheory.ObjectProperty.ι _).mapIso (Pseudofunctor.DescentData.isoApp e U)).symm)

private lemma descendedSmallFrame_hom (U : ↥P) :
    (frameSheafObjEquiv (hJ := zariski_le_fpqc) N (Over.mk U.val.ι)
      (Scheme.Modules.smallFrameTorsorObjEquiv N (op U.val) (descendedSmallFrame e U))).hom =
        (e.inv.hom U).hom := by
  rw [descendedSmallFrame]
  refine (congrArg (fun a ↦ (frameSheafObjEquiv (hJ := zariski_le_fpqc) N
    (Over.mk U.val.ι) a).hom) (Equiv.apply_symm_apply _ _)).trans ?_
  refine (congrArg Iso.hom (Equiv.apply_symm_apply _ _)).trans ?_
  rw [Iso.symm_hom]
  exact congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.isoApp_inv e U)

omit [SheafOfModules.isInvertible S N] in
private lemma frame_overlap (W : S.Opens) (U V : ↥P) (i : W ⟶ U.val) (j : W ⟶ V.val)
    (p : (frameSheaf N zariski_le_fpqc).obj.obj (op (Over.mk U.val.ι)))
    (q : (frameSheaf N zariski_le_fpqc).obj.obj (op (Over.mk V.val.ι)))
    (hp : (frameSheafObjEquiv (hJ := zariski_le_fpqc) N (Over.mk U.val.ι) p).hom =
      (e.inv.hom U).hom)
    (hq : (frameSheafObjEquiv (hJ := zariski_le_fpqc) N (Over.mk V.val.ι) q).hom =
      (e.inv.hom V).hom)
    (h : pullHom (F := modulesPseudofunctor) (e.inv.hom U).hom (S.homOfLE i.le) W.ι W.ι
        (S.homOfLE_ι i.le) (S.homOfLE_ι i.le) =
      globalSectionsSmul ((pullback W.ι).obj (𝟙_ S.Modules))
          (openTransition T P s U V i.le j.le).val ≫
        pullHom (F := modulesPseudofunctor) (e.inv.hom V).hom (S.homOfLE j.le) W.ι W.ι
          (S.homOfLE_ι j.le) (S.homOfLE_ι j.le)) :
    let f : Over.mk W.ι ⟶ Over.mk U.val.ι := Over.homMk (S.homOfLE i.le) (S.homOfLE_ι i.le)
    let g : Over.mk W.ι ⟶ Over.mk V.val.ι := Over.homMk (S.homOfLE j.le) (S.homOfLE_ι j.le)
    Scheme.GmGrpObjEquiv (hJ := zariski_le_fpqc) (Over.mk W.ι)
      (openTransition T P s U V i.le j.le) • (frameSheaf N zariski_le_fpqc).obj.map f.op p =
    (frameSheaf N zariski_le_fpqc).obj.map g.op q := by
  intro f g
  apply (frameSheafObjEquiv (hJ := zariski_le_fpqc) N (Over.mk W.ι)).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_GmGrpObjEquiv_smul, Iso.trans_hom, asIso_hom,
    frameSheafObjEquiv_map_hom, frameSheafObjEquiv_map_hom, hp, hq]
  dsimp only [f, g, Over.homMk_left, Over.mk_hom]
  exact (congrArg (globalSectionsSmul _ (openTransition T P s U V i.le j.le)⁻¹.val ≫ ·) h).trans
    (globalSectionsSmul_units_inv_comp_assoc _ _ _)

private lemma descendedSmallFrame_overlap (W : S.Opens)
    (U V : ↥P) (i : W ⟶ U.val) (j : W ⟶ V.val) :
    S.restrictedZariskiUnitsObjEquiv W (openTransition T P s U V i.le j.le) •
      N.smallFrameTorsor.sheaf.obj.map i.op (descendedSmallFrame e U) =
      N.smallFrameTorsor.sheaf.obj.map j.op (descendedSmallFrame e V) := by
  apply (N.smallFrameTorsorObjEquiv (op W)).injective
  rw [Scheme.Modules.smallFrameTorsorObjEquiv_smul N,
    Scheme.Modules.smallFrameTorsorObjEquiv_map N i.op,
    Scheme.Modules.smallFrameTorsorObjEquiv_map N j.op, Scheme.restrictedZariskiUnitsObjEquiv_apply]
  have h := (openCocycle s).pullHom_hom_eq_globalSectionsSmul_comp _ _ e.inv W.ι
    (S.homOfLE i.le) (S.homOfLE j.le) (S.homOfLE_ι i.le) (S.homOfLE_ι j.le)
  rw [openCocycle_val s W U V i j] at h
  exact frame_overlap e W U V i j _ _ (descendedSmallFrame_hom e U) (descendedSmallFrame_hom e V) h

end LocalComparison

/-- A small Zariski torsor under the restricted multiplicative group is realized by
the restricted frame torsor of an invertible sheaf. -/
public theorem exists_frameTorsorIso_smallZariski {S : Scheme.{u}}
    (T : Sheaf.Torsor S.restrictedZariskiUnits) :
    ∃ L : InvertibleSheaf S, Nonempty (T ≅ L.obj.smallFrameTorsor) := by
  let P : LowerSet S.Opens := T.opensWithSection
  let s (U : ↥P) := ((T.mem_opensWithSection U.val).mp U.property).some
  have hcover := T.iSup_opensWithSection_eq_top
  have hcov : Sieve.ofArrows _ (fun U : ↥P ↦ Scheme.Opens.ι (X := S) U.val) ∈
      Scheme.fpqcTopology S :=
    zariski_le_fpqc _
      (S.openCoverOfIsOpenCover (fun U : ↥P ↦ U.val) hcover).mem_grothendieckTopology
  obtain ⟨M, hM, ⟨e⟩⟩ := (openCocycle s).exists_isInvertible_iso_twist hcov
  let N : S.Modules := M.obj
  have : N.IsQuasicoherent := M.property
  have : SheafOfModules.isInvertible S N := hM
  have htop : (Opens.grothendieckTopology S).CoversTop (fun U : ↥P ↦ U.val) :=
    (Opens.coversTop_iff (S : Type u) _).mpr hcover
  refine (T.exists_hom_app_eq_of_sdiv_eq (Q := N.smallFrameTorsor) htop s
    (descendedSmallFrame e) fun W U V i j ↦ ?_).elim fun α _ ↦ ⟨⟨M.obj, hM⟩, ⟨asIso α⟩⟩
  exact (T.eq_sdiv_of_smul_eq (T.sectionRatio_smul _ _ _)).symm.trans
    (N.smallFrameTorsor.eq_sdiv_of_smul_eq (descendedSmallFrame_overlap e W V U j i))

end TauCeti.AlgebraicGeometry
