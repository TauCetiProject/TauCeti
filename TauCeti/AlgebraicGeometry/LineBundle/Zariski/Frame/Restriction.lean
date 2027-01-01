/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Frame.Pushforward
public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Restriction of frames along a section

For a scheme morphism with a section and cocontinuous inverse image on opens, restricting
the coefficients of a frame torsor along the section gives the frame torsor class of the
pulled-back line bundle.
The comparison uses `pullbackFrameOnOpen` on each inverse-image open and the induced
formula for scalar division between local frames.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TopologicalSpace Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

variable {g : Y ⟶ X}
  [(Opens.map g.base).IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)]
  (hi : i ≫ g = 𝟙 X)

private lemma sdiv_mapRestrictedFrameHom_app_unitsSectionRestriction (L : InvertibleSheaf Y)
    (U : X.Opens) (p q : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    let Q := ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor
    let ψ := abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) (Opens.map g.base) (i.unitsSectionRestriction hi)
    (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).map ψ).sdiv
        ((mapRestrictedFrameHom ψ L).app (op U) p) ((mapRestrictedFrameHom ψ L).app (op U) q) =
      X.restrictGmGrpIso.hom.hom.app (op U)
        (Q.sdiv (pullbackFrameOnOpen i L (preimage_preimage_of_comp_eq_id g hi U).ge p)
          (pullbackFrameOnOpen i L (preimage_preimage_of_comp_eq_id g hi U).ge q)) := by
  dsimp only
  let ψ := abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base) (i.unitsSectionRestriction hi)
  let GY := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
    (Y.restrictFunctor.obj (g ⁻¹ᵁ U))
  let r : Γ((g ⁻¹ᵁ U).toScheme, ⊤)ˣ := GY.symm (L.obj.smallFrameTorsor.sdiv p q)
  let r' := Units.map
    (i.resLE (g ⁻¹ᵁ U) U (preimage_preimage_of_comp_eq_id g hi U).ge).appTop.hom.toMonoidHom r
  let v := Units.map (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom.toMonoidHom r
  let v' := Units.map (X.restrictFunctorΓ.hom.app (op U)).hom.toMonoidHom r'
  have hv : Units.map ((i.sectionRestriction hi).app (op U)).hom.toMonoidHom v = v' := by
    apply Units.ext
    exact (i.restrictFunctorΓ_hom_app_resLE_appTop hi U r.val).symm
  have h₂ := congrArg (X.restrictGmGrpIso.hom.hom.app (op U))
    (pullbackFrameOnOpen_sdiv i L (preimage_preimage_of_comp_eq_id g hi U).ge p q)
  refine (sdiv_mapRestrictedFrameHom_app ψ L U p q).trans ?_
  refine Eq.trans ((abelianSheafToGrpSheafPushforwardMap_app (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y) (Opens.map g.base) (i.unitsSectionRestriction hi)
    (op U) (.ofMul v)).trans ?_)
    (h₂.trans (X.restrictGmGrpIso_hom_app (op U) r')).symm
  refine (congrArg (fun w ↦ abelianSheafToGrpSheafObjEquiv X.regularUnitSheaf (op U) (.ofAdd w))
    (i.unitsSectionRestriction_app hi U (.ofMul v))).trans ?_
  exact congrArg (fun w : (X.presheaf.obj (op U))ˣ ↦
    abelianSheafToGrpSheafObjEquiv X.regularUnitSheaf (op U) (.ofAdd (.ofMul w))) hv

include hi in
/-- Restricting the coefficients of a frame torsor along a section gives the class of the
frame torsor of the pulled-back line bundle. -/
theorem map_unitsSectionRestriction_restrict_mk_smallFrameTorsor (L : InvertibleSheaf Y) :
    NonabelianH1.map (abelianSheafToGrpSheafPushforwardMap (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y) (Opens.map g.base) (i.unitsSectionRestriction hi))
      (NonabelianH1.restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)
        (NonabelianH1.mk (L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom))) =
      NonabelianH1.mk (((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor.map
        X.restrictGmGrpIso.hom) := by
  let J := Opens.grothendieckTopology X
  let F := Opens.map g.base
  let P := L.obj.smallFrameTorsor
  let Q := ((InvertibleSheaf.pullback i).obj L).obj.smallFrameTorsor
  let P' := (P.map Y.restrictGmGrpIso.hom).restrict J F
  let Q' := Q.map X.restrictGmGrpIso.hom
  let ψ := abelianSheafToGrpSheafPushforwardMap J (Opens.grothendieckTopology Y) F
    (i.unitsSectionRestriction hi)
  let s (U : X.Opens) (p : P.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :=
    (mapRestrictedFrameHom ψ L).app (op U) p
  let t (U : X.Opens) (p : P.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :=
    (Q.toMap X.restrictGmGrpIso.hom).hom.app (op U)
      (pullbackFrameOnOpen i L (preimage_preimage_of_comp_eq_id g hi U).ge p)
  have hdiv (U : X.Opens) (p q : P.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
      (P'.map ψ).sdiv (s U p) (s U q) = Q'.sdiv (t U p) (t U q) := by
    exact (sdiv_mapRestrictedFrameHom_app_unitsSectionRestriction i hi L U p q).trans
      (Q.toMap_sdiv X.restrictGmGrpIso.hom _ _).symm
  have hs {U V : X.Opens} (f : U ⟶ V) (p : P.sheaf.obj.obj (op (g ⁻¹ᵁ V))) :
      (P'.map ψ).sheaf.obj.map f.op (s V p) = s U (P.sheaf.obj.map (F.map f).op p) := by
    exact mapRestrictedFrameHom_naturality ψ L f p
  have ht {U V : X.Opens} (f : U ⟶ V) (p : P.sheaf.obj.obj (op (g ⁻¹ᵁ V))) :
      Q'.sheaf.obj.map f.op (t V p) = t U (P.sheaf.obj.map (F.map f).op p) := by
    dsimp only [t]
    refine (NatTrans.naturality_apply (Q.toMap X.restrictGmGrpIso.hom).hom f.op _).symm.trans ?_
    exact congrArg ((Q.toMap X.restrictGmGrpIso.hom).hom.app (op U))
      (pullbackFrameOnOpen_map i L f (F.map f)
        (preimage_preimage_of_comp_eq_id g hi U).ge (preimage_preimage_of_comp_eq_id g hi V).ge p)
  let I := {U : X.Opens // Nonempty ((P.restrict J F).sheaf.obj.obj (op U))}
  let p (U : I) : P.sheaf.obj.obj (op (g ⁻¹ᵁ U.val)) := U.property.some
  obtain ⟨a, -⟩ := (P'.map ψ).exists_hom_app_eq_of_sdiv_eq (Q := Q') Q'.sheaf.property
    (P.restrict J F).coversTop (fun U : I ↦ s U.val (p U)) (fun U : I ↦ t U.val (p U))
    (by
      intro U A B f f'
      exact (congrArg₂ ((P'.map ψ).sdiv (U := op U)) (hs f (p A)) (hs f' (p B))).trans
        ((hdiv _ _ _).trans (congrArg₂ (Q'.sdiv (U := op U)) (ht f (p A)) (ht f' (p B))).symm))
  rw [NonabelianH1.restrict_mk, NonabelianH1.map_mk]
  exact NonabelianH1.mk_eq_mk_of_hom a

end TauCeti.AlgebraicGeometry
