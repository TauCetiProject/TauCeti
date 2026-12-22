/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Evaluation
public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.UnitsSheaf
public import TauCeti.AlgebraicGeometry.Scheme.DualNumber.UniversalHomeomorphism
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Map
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Restrict

/-!
# First-order cohomology of line bundles

The additive component of the Picard class over the dual-number thickening
`Y = X ×_R R[ε]`
is the class of the frame torsor pushed along the projection of the split sheaf of
units onto the additive structure sheaf. This description also computes the
difference of two local frames in the pushed torsor.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits TopologicalSpace Opposite
  MonoidalCategory
open TrivSqZeroExt DualNumber

namespace TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} {g : Y ⟶ X}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))]
  (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R[ε]))))

/-- The frame torsor on a thickening pushed along the additive component of the unit splitting. -/
def infinitesimalFrameTorsor (L : InvertibleSheaf Y) :
    Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj
      X.additiveStructureSheaf) :=
  letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
  ((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
    (Opens.grothendieckTopology X) (Opens.map g.base)).map (infinitesimalUnitsProjection H)

/-- The infinitesimal frame torsor is obtained by restricting the unit frame torsor and
changing its structure group along the additive projection. -/
theorem infinitesimalFrameTorsor_def (L : InvertibleSheaf Y) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    infinitesimalFrameTorsor H L = ((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).map (infinitesimalUnitsProjection H) :=
  (rfl)

private def infinitesimalFrameHom (L : InvertibleSheaf Y) :
    (Opens.map g.base).op ⋙ L.obj.smallFrameTorsor.sheaf.obj ⟶
      (infinitesimalFrameTorsor H L).sheaf.obj :=
  letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
  Functor.whiskerLeft (Opens.map g.base).op
      (L.obj.smallFrameTorsor.toMap Y.restrictGmGrpIso.hom).hom ≫
    (((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
      (Opens.grothendieckTopology X) (Opens.map g.base)).toMap
      (infinitesimalUnitsProjection H)).hom

/-- A local frame induces a section of the infinitesimal frame torsor. -/
def infinitesimalFrame (L : InvertibleSheaf Y) (U : X.Opens)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    (infinitesimalFrameTorsor H L).sheaf.obj.obj (op U) :=
  (infinitesimalFrameHom H L).app (op U) p

/-- A frame is sent through the restriction and additive projection maps of torsors, with
the section type identified using `infinitesimalFrameTorsor_def`. -/
theorem infinitesimalFrame_def (L : InvertibleSheaf Y) (U : X.Opens)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    infinitesimalFrame H L U p =
      cast (congrArg (fun P ↦ P.sheaf.obj.obj (op U)) (infinitesimalFrameTorsor_def H L).symm)
        ((((L.obj.smallFrameTorsor.map Y.restrictGmGrpIso.hom).restrict
          (Opens.grothendieckTopology X) (Opens.map g.base)).toMap
          (infinitesimalUnitsProjection H)).hom.app (op U)
          ((L.obj.smallFrameTorsor.toMap Y.restrictGmGrpIso.hom).hom.app (op (g ⁻¹ᵁ U)) p)) :=
  (rfl)

/-- Passing from frames to the infinitesimal frame torsor commutes with restriction. -/
@[simp]
theorem infinitesimalFrame_map (L : InvertibleSheaf Y) {U V : X.Opens} (f : V ⟶ U)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    (infinitesimalFrameTorsor H L).sheaf.obj.map f.op (infinitesimalFrame H L U p) =
      infinitesimalFrame H L V
        (L.obj.smallFrameTorsor.sheaf.obj.map ((Opens.map g.base).map f).op p) :=
  (NatTrans.naturality_apply (infinitesimalFrameHom H L) f.op p).symm

/-- The difference of the projected frames is the additive projection of their ratio. -/
@[simp]
theorem infinitesimalFrame_sdiv (L : InvertibleSheaf Y)
    (U : X.Opens) (p q : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U))) :
    (infinitesimalFrameTorsor H L).sdiv (infinitesimalFrame H L U p)
      (infinitesimalFrame H L U q) =
        abelianSheafToGrpSheafObjEquiv X.additiveStructureSheaf (op U)
          (.ofAdd (((dualNumberUnitsSheafIso H).hom ≫ prod.snd).hom.app (op U)
            (Additive.ofMul (Units.map
              (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom.toMonoidHom
              ((Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
                (Y.restrictFunctor.obj (g ⁻¹ᵁ U))).symm
                (L.obj.smallFrameTorsor.sdiv p q)))))) := by
  let J := Opens.grothendieckTopology X
  let F := Opens.map g.base
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  let P := L.obj.smallFrameTorsor
  let Q := P.map Y.restrictGmGrpIso.hom
  let Q' := Q.restrict J F
  let ψ := infinitesimalUnitsProjection H
  -- Sections of the restricted torsor over U are the original sections over the preimage.
  let p' : Q'.sheaf.obj.obj (op U) := (P.toMap Y.restrictGmGrpIso.hom).hom.app _ p
  let q' : Q'.sheaf.obj.obj (op U) := (P.toMap Y.restrictGmGrpIso.hom).hom.app _ q
  -- The composite defining a projected frame is definitionally `toMap ψ` after the
  -- section map of `toMap restrictGmGrpIso.hom` on the preimage open.
  unfold infinitesimalFrame infinitesimalFrameHom
  refine (Q'.toMap_sdiv ψ p' q').trans ?_
  rw [Torsor.restrict_sdiv]
  have hPQ : Q.sdiv (U := op (g ⁻¹ᵁ U)) p' q' =
      Y.restrictGmGrpIso.hom.hom.app (op (g ⁻¹ᵁ U)) (P.sdiv p q) :=
    P.toMap_sdiv Y.restrictGmGrpIso.hom p q
  rw [hPQ]
  let e := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology)
    (Y.restrictFunctor.obj (g ⁻¹ᵁ U))
  let w := e.symm (P.sdiv p q)
  have hw : e w = P.sdiv p q :=
    MulEquiv.apply_symm_apply _ _
  let v := Units.map (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom.toMonoidHom w
  let a := Multiplicative.ofAdd (Additive.ofMul v)
  have hg := Y.restrictGmGrpIso_hom_app (op (g ⁻¹ᵁ U)) w
  have h₁ : Y.restrictGmGrpIso.hom.hom.app (op (g ⁻¹ᵁ U)) (P.sdiv p q) =
      abelianSheafToGrpSheafObjEquiv Y.regularUnitSheaf (F.op.obj (op U)) a :=
    (congrArg (Y.restrictGmGrpIso.hom.hom.app (op (g ⁻¹ᵁ U))) hw).symm.trans hg
  refine (congrArg (ψ.hom.app (op U)) h₁).trans ?_
  exact infinitesimalUnitsProjection_app H U (Additive.ofMul v)

open NonabelianH1

/-- Projecting the small Zariski frame class of a line bundle over the dual numbers
onto the additive component gives a homomorphism to first sheaf cohomology `H¹(X, 𝒪_X)`. -/
def LineBundleClass.infinitesimalH1 :
    LineBundleClass Y →* Multiplicative (X.additiveStructureSheaf.H 1) :=
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology Y
  let F := Opens.map g.base
  letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
  let ψ := infinitesimalUnitsProjection H
  let e := (LineBundleClass.unitsH1MulEquiv Y).trans (mulEquivSheafH Y.regularUnitSheaf).symm
  letI : ∀ U, IsMulCommutative
      (((abelianSheafToGrpSheaf K ⋙ F.sheafPushforwardContinuous GrpCat J K).obj
        Y.regularUnitSheaf).obj.obj U) := fun U ↦
    inferInstanceAs (IsMulCommutative
      (((F.sheafPushforwardContinuous GrpCat J K).obj
        ((abelianSheafToGrpSheaf K).obj Y.regularUnitSheaf)).obj.obj U))
  {
    toFun := fun q ↦ mulEquivSheafH X.additiveStructureSheaf (map ψ (restrict J F (e q)))
    map_one' := by rw [e.map_one, restrict_one, NonabelianH1.map_one, _root_.map_one]
    map_mul' := fun q q' ↦ by
      rw [e.map_mul, restrict_mul, NonabelianH1.map_mul, _root_.map_mul] }

/-- The additive class is restriction followed by the map on torsor classes induced by the
additive projection, under the native unit-sheaf and cohomology equivalences. -/
theorem LineBundleClass.infinitesimalH1_apply (q : LineBundleClass Y) :
    letI := isUniversalHomeomorphism_of_isPullback_dualNumber H
    infinitesimalH1 H q = mulEquivSheafH X.additiveStructureSheaf
      (map (infinitesimalUnitsProjection H) (restrict (Opens.grothendieckTopology X)
        (Opens.map g.base) (((LineBundleClass.unitsH1MulEquiv Y).trans
          (mulEquivSheafH Y.regularUnitSheaf).symm) q))) :=
  (rfl)

/-- The additive projection of the class of an invertible sheaf is the class of its
infinitesimal frame torsor. -/
@[simp]
theorem LineBundleClass.infinitesimalH1_mk (L : InvertibleSheaf Y) :
    infinitesimalH1 H (mk L) = Multiplicative.ofAdd
      (equivSheafH X.additiveStructureSheaf (NonabelianH1.mk (infinitesimalFrameTorsor H L))) := by
  let := isUniversalHomeomorphism_of_isPullback_dualNumber H
  rw [infinitesimalH1_apply, MulEquiv.trans_apply, unitsH1MulEquiv_mk,
    mulEquivSheafH_symm_apply]
  simp only [toAdd_ofAdd, Equiv.symm_apply_apply, restrict_mk, map_mk,
    mulEquivSheafH_apply, infinitesimalFrameTorsor_def]

open _root_.AlgebraicGeometry.Scheme.Modules

/-- For frames with equations `t - εa` and `s - εb` on a quasi-compact, quasi-separated open,
the additive coordinate of their transition satisfies the difference identity after clearing
denominators. The frame torsor uses the inverse multiplication action. -/
theorem infinitesimalFrame_sdiv_of_frameValue_eq
    (U : X.Opens) (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (L : InvertibleSheaf Y)
    (ι : L.obj ⟶ 𝟙_ Y.Modules) {a b s t : Γ(X, U)}
    (p q : L.obj.smallFrameTorsor.sheaf.obj.obj (op (g ⁻¹ᵁ U)))
    (hp : (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom
      (ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology)
        (Y.restrictFunctor.obj (g ⁻¹ᵁ U)) p) =
      (dualNumberSectionsEquiv H hU hU').symm
        (inl t - inr a))
    (hq : (Y.restrictFunctorΓ.hom.app (op (g ⁻¹ᵁ U))).hom
      (ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology)
        (Y.restrictFunctor.obj (g ⁻¹ᵁ U)) q) =
      (dualNumberSectionsEquiv H hU hU').symm
        (inl s - inr b)) :
    -- The additive structure sheaf has the same section type as the section ring.
    s * t * (show Γ(X, U) from
        ((abelianSheafToGrpSheafObjEquiv X.additiveStructureSheaf (op U)).symm
          ((infinitesimalFrameTorsor H L).sdiv (infinitesimalFrame H L U p)
            (infinitesimalFrame H L U q))).toAdd) = a * s - b * t := by
  rw [infinitesimalFrame_sdiv, MulEquiv.symm_apply_apply, toAdd_ofAdd]
  apply dualNumberUnitsSheafIso_hom_snd_app_of_mul_eq H U hU hU'
  let W := g ⁻¹ᵁ U
  let T := Y.restrictFunctor.obj W
  let r : Γ(T.left, ⊤) →+* Γ(Y, W) := (Y.restrictFunctorΓ.hom.app (op W)).hom
  let e := Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) T
  let P := L.obj.frameTorsor Scheme.zariskiTopology_le_fpqcTopology le_rfl
  have hs : L.obj.smallFrameTorsor.sdiv p q = P.sdiv (U := op T) p q :=
    Torsor.restrict_sdiv _ _ P p q
  let v := e.symm (P.sdiv (U := op T) p q)
  have hv : r (↑v * ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology) T p) =
      r (ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology) T q) :=
    congrArg r (ι.frameValue_sdiv_mul (hJ := Scheme.zariskiTopology_le_fpqcTopology) T le_rfl p q)
  rw [_root_.map_mul] at hv
  let w := e.symm (L.obj.smallFrameTorsor.sdiv p q)
  have hc : (Units.map r.toMonoidHom w : Γ(Y, W)) = r ↑v :=
    calc
      (Units.map r.toMonoidHom w : Γ(Y, W)) = r ↑w := Units.coe_map r.toMonoidHom w
      _ = r ↑v := congrArg (fun z : Γ(T.left, ⊤)ˣ ↦ r ↑z) (congrArg e.symm hs)
  let E := dualNumberSectionsEquiv H hU hU'
  calc
    (Units.map r.toMonoidHom w : Γ(Y, W)) * E.symm (inl t - inr a) =
        r ↑v * E.symm (inl t - inr a) := by rw [hc]
    _ = r ↑v * r (ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology) T p) :=
      congrArg (r ↑v * ·) hp.symm
    _ = r (ι.frameValue (hJ := Scheme.zariskiTopology_le_fpqcTopology) T q) := hv
    _ = E.symm (inl s - inr b) := hq

end TauCeti.AlgebraicGeometry
