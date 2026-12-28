/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Torsor

/-!
# Frames under change of coefficients

When inverse image on opens is cocontinuous, a map out of the pushed-forward units sends local
frames to sections of the induced torsor. Their ratio is the image of the original unit.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TopologicalSpace Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X}
  [(Opens.map g.base).IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)]
  {G : Sheaf (Opens.grothendieckTopology X) GrpCat.{u}}
  (ψ : ((Opens.map g.base).sheafPushforwardContinuous GrpCat
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj
    ((abelianSheafToGrpSheaf (Opens.grothendieckTopology Y)).obj Y.regularUnitSheaf) ⟶ G)
  (L : InvertibleSheaf Y)

/-- Send frames on inverse-image opens to the restricted torsor with coefficients changed by `ψ`. -/
def mapRestrictedFrameHom : (Opens.map g.base).op ⋙ L.obj.smallFrameTorsor.sheaf.obj ⟶
    (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).map ψ).sheaf.obj :=
  Functor.whiskerLeft (Opens.map g.base).op
      (L.obj.smallFrameTorsor.toMap Y.restrictGmGrpIso.hom).hom ≫
    (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).toMap ψ).hom

/-- Evaluate the frame map by changing coefficients before and after restriction. -/
theorem mapRestrictedFrameHom_app (U : X.Opens)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    (mapRestrictedFrameHom ψ L).app (op U) p =
      (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
        (Opens.grothendieckTopology X) (Opens.map g.base)).toMap ψ).hom.app (op U)
        ((L.obj.smallFrameTorsor.toMap Y.restrictGmGrpIso.hom).hom.app (op (g ⁻¹ᵁ U)) p) :=
  (rfl)

/-- The map on frames commutes with restriction of sections. -/
theorem mapRestrictedFrameHom_naturality {U V : X.Opens} (f : V ⟶ U)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).map ψ).sheaf.obj.map f.op
        ((mapRestrictedFrameHom ψ L).app (op U) p) =
      (mapRestrictedFrameHom ψ L).app (op V)
        (L.obj.smallFrameTorsor.sheaf.obj.map ((Opens.map g.base).map f).op p) :=
  (NatTrans.naturality_apply (mapRestrictedFrameHom ψ L) f.op p).symm

/-- The ratio of two images is obtained by applying `ψ` to the unit relating the frames. -/
@[simp]
theorem sdiv_mapRestrictedFrameHom_app (U : X.Opens)
    (p q : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    dsimp% only [Torsor.restrict_sheaf, Scheme.Modules.frameTorsor_sheaf, sheafCompose_obj_obj,
      Functor.comp_obj, Functor.op_obj, Opposite.unop_op]
      ((((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
        (Opens.grothendieckTopology X) (Opens.map g.base)).map ψ).sdiv
          ((mapRestrictedFrameHom ψ L).app (op U) p) ((mapRestrictedFrameHom ψ L).app (op U) q)) =
      ψ.hom.app (op U) (abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf (op (g ⁻¹ᵁ U))
        (.ofAdd (.ofMul (Units.map (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom.toMonoidHom
          ((Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
            (Y.restrictFunctor.obj (g ⁻¹ᵁ U))).symm (L.obj.smallFrameTorsor.sdiv p q)))))) := by
  let P := L.obj.smallFrameTorsor
  let Q := P.map Y.restrictGmGrpIso.hom
  let Q' := Q.restrict (Opens.grothendieckTopology X) (Opens.map g.base)
  -- Sections of the restricted torsor over U are the original sections over the preimage.
  let p' : Q'.sheaf.obj.obj (op U) := (P.toMap Y.restrictGmGrpIso.hom).hom.app _ p
  let q' : Q'.sheaf.obj.obj (op U) := (P.toMap Y.restrictGmGrpIso.hom).hom.app _ q
  refine (congrArg₂ (Q'.map ψ).sdiv (mapRestrictedFrameHom_app ψ L U p)
    (mapRestrictedFrameHom_app ψ L U q)).trans ?_
  refine (Q'.toMap_sdiv ψ p' q').trans ?_
  rw [Torsor.restrict_sdiv]
  refine congrArg (ψ.hom.app (op U)) ((P.toMap_sdiv Y.restrictGmGrpIso.hom p q).trans ?_)
  let e := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
    (Y.restrictFunctor.obj (g ⁻¹ᵁ U))
  exact (congrArg (Y.restrictGmGrpIso.hom.hom.app (op (g ⁻¹ᵁ U)))
    (MulEquiv.apply_symm_apply e (P.sdiv p q))).symm.trans
      (Y.restrictGmGrpIso_hom_app (op (g ⁻¹ᵁ U)) (e.symm (P.sdiv p q)))

end TauCeti.AlgebraicGeometry
