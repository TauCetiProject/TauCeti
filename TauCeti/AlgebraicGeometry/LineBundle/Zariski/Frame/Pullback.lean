/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Torsor
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Pullback

/-!
# Pullback of local frames

The operation `pullbackFrameOnOpen` pulls back a frame of a line bundle along a
morphism on an open contained in the inverse image of the frame's domain. It
commutes with restriction and carries unit scaling and scalar division to their
pullbacks.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
  CategoryTheory.Sheaf TopologicalSpace Opposite MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Descent

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- Pull back a local frame along the restriction of a morphism to an open. -/
def pullbackFrameOnOpen (L : InvertibleSheaf Y) {U : X.Opens} {V : Y.Opens}
    (hUV : U ≤ i ⁻¹ᵁ V) (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op V)) :
    ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor.sheaf.obj.obj (op U) :=
  let s := i.resLE V U hUV
  let hs := i.resLE_comp_ι hUV
  let e := frameSheafObjEquiv L.obj (Y.restrictFunctor.obj V) p
  (frameSheafObjEquiv ((InvertibleSheaf.pullback i).obj L).obj (X.restrictFunctor.obj U)).symm
    (pullbackFrameIso i s hs e)

/-- The map from the unit of a pulled-back frame is the pullback of the original frame map
preceded by the unit comparison. -/
@[simp]
theorem frameSheafObjEquiv_pullbackFrameOnOpen_hom (L : InvertibleSheaf Y)
    {U : X.Opens} {V : Y.Opens} (hUV : U ≤ i ⁻¹ᵁ V)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op V)) :
    (frameSheafObjEquiv ((InvertibleSheaf.pullback i).obj L).obj (X.restrictFunctor.obj U)
      (pullbackFrameOnOpen i L hUV p)).hom =
        pullbackFrameHom i (i.resLE V U hUV) (i.resLE_comp_ι hUV)
          (frameSheafObjEquiv L.obj (Y.restrictFunctor.obj V) p).hom := by
  let E := frameSheafObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
    ((InvertibleSheaf.pullback i).obj L).obj (X.restrictFunctor.obj U)
  let e := frameSheafObjEquiv L.obj (Y.restrictFunctor.obj V) p
  let v := pullbackFrameIso i (i.resLE V U hUV) (i.resLE_comp_ι hUV) e
  exact (congrArg Iso.hom (E.apply_symm_apply v)).trans (pullbackFrameIso_hom _ _ _ _)

/-- Pulling back a local frame commutes with restricting both opens. -/
theorem pullbackFrameOnOpen_map (L : InvertibleSheaf Y) {U' U : X.Opens} {V' V : Y.Opens}
    (f : U' ⟶ U) (j : V' ⟶ V) (hU' : U' ≤ i ⁻¹ᵁ V') (hU : U ≤ i ⁻¹ᵁ V)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op V)) :
    ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor.sheaf.obj.map f.op
        (pullbackFrameOnOpen i L hU p) =
      pullbackFrameOnOpen i L hU' (L.obj.smallFrameTorsor.sheaf.obj.map j.op p) := by
  let M := ((InvertibleSheaf.pullback i).obj L).obj
  let a : X.restrictFunctor.obj U' ⟶ X.restrictFunctor.obj U := X.restrictFunctor.map f
  let b : Y.restrictFunctor.obj V' ⟶ Y.restrictFunctor.obj V := Y.restrictFunctor.map j
  let p' := (frameSheaf L.obj Scheme.zariskiTopology_le_fpqcTopology).obj.map b.op p
  refine (frameSheafObjEquiv M (X.restrictFunctor.obj U')).injective (Iso.ext ?_)
  -- Express restrictions through the frame sheaf on the restricted schemes.
  change (frameSheafObjEquiv M _ ((frameSheaf M _).obj.map a.op
      (pullbackFrameOnOpen i L hU p))).hom =
    (frameSheafObjEquiv M _ (pullbackFrameOnOpen i L hU' p')).hom
  let e := (frameSheafObjEquiv L.obj (Y.restrictFunctor.obj V) p).hom
  let d := a.left
  let h := Over.w a
  let s := i.resLE V U hU
  let s' := i.resLE V' U' hU'
  let hs := i.resLE_comp_ι hU
  let hs' := i.resLE_comp_ι hU'
  let restrict := fun m ↦ pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ X.Modules : X.Modules))
    (M₂ := M) (f₁ := U.ι) (f₂ := U.ι) m d U'.ι U'.ι h h
  let e' := (frameSheafObjEquiv L.obj (Y.restrictFunctor.obj V') p').hom
  have restrict_frame : restrict (pullbackFrameHom i s hs e) = pullbackFrameHom i s' hs' e' :=
    (pullHom_pullbackFrameHom i s hs s' hs' d b.left h (Over.w b)
      ((i.map_resLE hU f.le).trans (i.resLE_map hU' j.le).symm) e).trans
      (congrArg (pullbackFrameHom i s' hs') (frameSheafObjEquiv_map_hom L.obj b p).symm)
  have restrict_pulled_frame : (frameSheafObjEquiv M (X.restrictFunctor.obj U')
      ((frameSheaf M _).obj.map a.op (pullbackFrameOnOpen i L hU p))).hom =
        restrict (pullbackFrameHom i s hs e) :=
    (frameSheafObjEquiv_map_hom M a (pullbackFrameOnOpen i L hU p)).trans
      (congrArg restrict (frameSheafObjEquiv_pullbackFrameOnOpen_hom i L hU p))
  exact restrict_pulled_frame.trans
    (restrict_frame.trans (frameSheafObjEquiv_pullbackFrameOnOpen_hom i L hU' p').symm)

/-- Pulling back a frame carries multiplication by a unit to multiplication by its pullback. -/
lemma pullbackFrameOnOpen_smul (L : InvertibleSheaf Y) {U : X.Opens} {V : Y.Opens}
    (hUV : U ≤ i ⁻¹ᵁ V) (r : Γ(V.toScheme, ⊤)ˣ)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op V)) :
    let rY : Y.restrictedZariskiUnits.obj.obj (op V) :=
      Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
        (Y.restrictFunctor.obj V) r
    let rX : X.restrictedZariskiUnits.obj.obj (op U) :=
      Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
        (X.restrictFunctor.obj U) (Units.map (i.resLE V U hUV).appTop.hom.toMonoidHom r)
    pullbackFrameOnOpen i L hUV (rY • p) = rX • pullbackFrameOnOpen i L hUV p := by
  dsimp only
  let M := ((InvertibleSheaf.pullback i).obj L).obj
  let A := Y.restrictFunctor.obj V
  let B := X.restrictFunctor.obj U
  let q := pullbackFrameOnOpen i L hUV p
  let r' := Units.map (i.resLE V U hUV).appTop.hom.toMonoidHom r
  let y : Y.restrictedZariskiUnits.obj.obj (op V) :=
    Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) A r
  let x : X.restrictedZariskiUnits.obj.obj (op U) :=
    Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) B r'
  refine (frameSheafObjEquiv M (X.restrictFunctor.obj U)).injective (Iso.ext ?_)
  -- Read both frames as maps from the pulled-back unit before applying the scalar law.
  change (frameSheafObjEquiv M B (pullbackFrameOnOpen i L hUV (y • p))).hom =
    (frameSheafObjEquiv M B (x • q)).hom
  let s := i.resLE V U hUV
  let h := i.resLE_comp_ι hUV
  let ρ := globalSectionsSmul ((pullback U.ι).obj (𝟙_ X.Modules)) (↑r'⁻¹)
  let e := (frameSheafObjEquiv L.obj A p).hom
  have scaled : pullbackFrameHom i s h (frameSheafObjEquiv L.obj A (y • p)).hom =
      ρ ≫ pullbackFrameHom i s h e :=
    (congrArg (pullbackFrameHom i s h)
      (frameSheafObjEquiv_GmGrpObjEquiv_smul_hom L.obj A r p)).trans
      (pullbackFrameHom_globalSectionsSmul_comp i s h (↑r⁻¹) e)
  exact (frameSheafObjEquiv_pullbackFrameOnOpen_hom i L hUV (y • p)).trans
    (scaled.trans ((congrArg (ρ ≫ ·)
      (frameSheafObjEquiv_pullbackFrameOnOpen_hom i L hUV p).symm).trans
      (frameSheafObjEquiv_GmGrpObjEquiv_smul_hom M B r' q).symm))

/-- The unit relating two pulled-back frames is the pullback of the unit relating the
original frames. -/
lemma pullbackFrameOnOpen_sdiv (L : InvertibleSheaf Y) {U : X.Opens} {V : Y.Opens}
    (hUV : U ≤ i ⁻¹ᵁ V) (p q : L.obj.smallFrameTorsor.sheaf.obj.obj (op V)) :
    let P := L.obj.smallFrameTorsor
    let Q := ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor
    let e := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
      (Y.restrictFunctor.obj V)
    let e' := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
      (X.restrictFunctor.obj U)
    Q.sdiv (pullbackFrameOnOpen i L hUV p) (pullbackFrameOnOpen i L hUV q) =
      e' (Units.map (i.resLE V U hUV).appTop.hom.toMonoidHom (e.symm (P.sdiv p q))) := by
  dsimp only
  let P := L.obj.smallFrameTorsor
  let Q := ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor
  let e := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
    (Y.restrictFunctor.obj V)
  let r := e.symm (P.sdiv p q)
  have hr : (e r : Y.restrictedZariskiUnits.obj.obj (op V)) = P.sdiv p q :=
    MulEquiv.apply_symm_apply e _
  let v : Y.restrictedZariskiUnits.obj.obj (op V) := e r
  have hp : v • q = p :=
    (congrArg (fun a : Y.restrictedZariskiUnits.obj.obj (op V) ↦ a • q) hr).trans
      (P.sdiv_smul p q)
  symm
  apply Q.eq_sdiv_of_smul_eq
  exact (pullbackFrameOnOpen_smul i L hUV r q).symm.trans
    (congrArg (pullbackFrameOnOpen i L hUV) hp)

end TauCeti.AlgebraicGeometry
