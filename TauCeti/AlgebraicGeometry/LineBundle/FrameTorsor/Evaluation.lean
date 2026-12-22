/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor

/-!
# Evaluation of frames under a map to the structure sheaf

Evaluating a local frame at one and then mapping to the structure sheaf gives
its equation. The inverse multiplication action on the native frame torsor
relates the equations of any two frames by their ratio.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.LocallyDiscreteOpToCat

namespace AlgebraicGeometry.Scheme.Modules.Hom

universe u

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}
  {M : S.Modules} (ι : M ⟶ 𝟙_ S.Modules) (T : Over S)

section Quasicoherent

variable [M.IsQuasicoherent]

/-- A frame evaluated at one, then mapped to the structure sheaf. -/
def frameValue (p : (frameSheaf M hJ).obj.obj (op T)) : Γ(T.left, ⊤) :=
  (unit T.left).unitHomEquivTop ((pullbackObjUnitIso T.hom).inv ≫
    (frameSheafObjEquiv M T p).hom ≫ (pullback T.hom).map ι ≫
    (pullbackObjUnitIso T.hom).hom)

/-- Evaluation of a frame is the value at one of its composite with the pullback of the
given map to the structure sheaf. -/
theorem frameValue_def (p : (frameSheaf M hJ).obj.obj (op T)) :
    frameValue ι T p = ((pullbackObjUnitIso T.hom).inv ≫
      (frameSheafObjEquiv M T p).hom ≫ (pullback T.hom).map ι ≫
      (pullbackObjUnitIso T.hom).hom).app ⊤ (1 : Γ(T.left, ⊤)) :=
  unitHomEquivTop_apply (unit T.left) _

/-- If the composite of a frame with the pulled-back structure sheaf map is multiplication by
`r`, then the frame evaluates to `r`. -/
lemma frameValue_eq_of_globalSectionsSmul_eq (p : (frameSheaf M hJ).obj.obj (op T))
    (r : Γ(T.left, ⊤)) (hr : globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules)) r =
      (frameSheafObjEquiv M T p).hom ≫ (pullback T.hom).map ι) :
    frameValue ι T p = r := by
  have he : (pullbackObjUnitIso T.hom).inv ≫
      (frameSheafObjEquiv M T p).hom ≫ (pullback T.hom).map ι ≫
      (pullbackObjUnitIso T.hom).hom = globalSectionsSmul (𝟙_ T.left.Modules) r := by
    rw [← Category.assoc (frameSheafObjEquiv M T p).hom, ← hr,
      globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
  exact (congrArg (unit T.left).unitHomEquivTop he).trans
    (unitHomEquivTop_globalSectionsSmul_unit r)

/-- Evaluation of frames commutes with restriction to another scheme over the base. -/
@[simp]
lemma frameValue_map {T T' : Over S} (f : T ⟶ T')
    (p : (frameSheaf M hJ).obj.obj (op T')) :
    frameValue ι T ((frameSheaf M hJ).obj.map f.op p) = f.left.appTop (frameValue ι T' p) := by
  -- The composite from the pulled-back structure sheaf to itself is scalar multiplication.
  obtain ⟨r, hr, _⟩ := existsUnique_globalSectionsSmul_eq
    ((pullback T'.hom).obj (𝟙_ S.Modules))
    ((frameSheafObjEquiv M T' p).hom ≫ (pullback T'.hom).map ι)
  rw [frameValue_eq_of_globalSectionsSmul_eq ι T' p r hr]
  apply frameValue_eq_of_globalSectionsSmul_eq
  rw [frameSheafObjEquiv_map_hom]
  refine (pullHom_globalSectionsSmul T'.hom r f.left T.hom (Over.w f)).symm.trans ?_
  rw [hr]
  exact pullHom_comp_pullback_map (frameSheafObjEquiv M T' p).hom ι f.left T.hom T.hom
    (Over.w f) (Over.w f)

/-- Evaluation transforms by inverse multiplication under the unit action on frames. -/
@[simp]
lemma frameValue_smul (v : Γ(T.left, ⊤)ˣ) (p : (frameSheaf M hJ).obj.obj (op T)) :
    frameValue ι T (GmGrpObjEquiv (hJ := hJ) T v • p) =
      ↑v⁻¹ * frameValue ι T p := by
  let c : unit T.left ⟶ unit T.left := (pullbackObjUnitIso T.hom).inv ≫
    (frameSheafObjEquiv M T p).hom ≫ (pullback T.hom).map ι ≫ (pullbackObjUnitIso T.hom).hom
  have he : (pullbackObjUnitIso T.hom).inv ≫
      (frameSheafObjEquiv M T (GmGrpObjEquiv (hJ := hJ) T v • p)).hom ≫
      (pullback T.hom).map ι ≫ (pullbackObjUnitIso T.hom).hom =
      c ≫ globalSectionsSmul (unit T.left) (↑v⁻¹) := by
    rw [frameSheafObjEquiv_GmGrpObjEquiv_smul]
    simp only [Iso.trans_hom, asIso_hom, Category.assoc]
    rw [globalSectionsSmul_naturality ((frameSheafObjEquiv M T p).hom ≫
      (pullback T.hom).map ι ≫ (pullbackObjUnitIso T.hom).hom)]
    exact (Category.assoc _ _ _).symm
  refine (congrArg (unit T.left).unitHomEquivTop he).trans ?_
  refine (unitHomEquivTop_comp (unit T.left) c _).trans ?_
  -- The tensor unit's action on global sections is ring multiplication.
  exact globalSectionsSmul_app_top_apply (𝟙_ T.left.Modules) (↑v⁻¹) _

end Quasicoherent

variable [SheafOfModules.isInvertible S M] (hZ : zariskiTopology ≤ J)

local notation "P" => frameTorsor M hJ hZ

/-- The ratio of two frames multiplies the value of the first frame to give the value of
the second, since the action on frames is by inverse multiplication. -/
lemma frameValue_sdiv_mul (p q : (P).sheaf.obj.obj (op T)) :
    ((GmGrpObjEquiv T).symm ((P).sdiv p q) : Γ(T.left, ⊤)ˣ).val *
      frameValue (hJ := hJ) ι T p = frameValue (hJ := hJ) ι T q := by
  let v := (GmGrpObjEquiv T).symm ((P).sdiv p q)
  have h : GmGrpObjEquiv (hJ := hJ) T v • q = p := by
    dsimp only [v]
    rw [MulEquiv.apply_symm_apply, (P).sdiv_smul]
  calc
    _ = (v : Γ(T.left, ⊤)) * (↑v⁻¹ * frameValue (hJ := hJ) ι T q) :=
      congrArg ((v : Γ(T.left, ⊤)) * ·) ((congrArg (frameValue (hJ := hJ) ι T) h.symm).trans
        (frameValue_smul ι T v q))
    _ = _ := by simp [← mul_assoc]

end AlgebraicGeometry.Scheme.Modules.Hom
