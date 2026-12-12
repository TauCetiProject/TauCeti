/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.Descent
public import TauCeti.AlgebraicGeometry.LineBundle.Zariski.FrameTorsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Restrict.Injective
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.OfIso
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.AlgebraicGeometry.LineBundle.Frame.Tensor
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Pairing

/-!
# Line bundles and cohomology of the sheaf of units

Restricting the multiplicative group to the opens of a scheme identifies it with
the units of its structure sheaf. The map from line-bundle classes to small Zariski
cohomology takes the class of the restricted frame torsor. This map is bijective
and sends tensor product to addition.
-/

public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

private abbrev smallZariski := Opens.grothendieckTopology X
private abbrev smallUnits : Sheaf (smallZariski X) AddCommGrpCat.{u} :=
  (Sheaf.additiveUnitsFunctor (smallZariski X)).obj X.sheaf

private def restrictedUnitsClassEquiv :
    Sheaf.NonabelianH1 X.restrictedZariskiUnits ≃ (smallUnits X).H 1 :=
  (Sheaf.NonabelianH1.mapEquiv X.restrictGmGrpIso).trans
    (Sheaf.NonabelianH1.equivSheafH (smallUnits X))

private lemma restrictedUnitsClassEquiv_apply (x : Sheaf.NonabelianH1 X.restrictedZariskiUnits) :
    restrictedUnitsClassEquiv X x =
      Sheaf.NonabelianH1.equivSheafH (smallUnits X)
        (Sheaf.NonabelianH1.map X.restrictGmGrpIso.hom x) := by
  rw [restrictedUnitsClassEquiv, Equiv.trans_apply, Sheaf.NonabelianH1.mapEquiv_apply]

/-- A line bundle determines a class in the first cohomology of the units on the small
Zariski site by restricting its frame torsor. -/
def LineBundleClass.toUnitsH1 (L : LineBundleClass X) :
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf).H 1 :=
  restrictedUnitsClassEquiv X
    (Sheaf.NonabelianH1.restrict (smallZariski X) X.restrictFunctor
      (LineBundleClass.frameTorsorClass Scheme.zariskiTopology_le_fpqcTopology le_rfl L))

/-- The class of a line bundle is the class of its restricted frame torsor with coefficients
identified with the units of the small structure sheaf. -/
@[simp]
theorem LineBundleClass.toUnitsH1_mk (L : InvertibleSheaf X) :
    toUnitsH1 X (mk L) = Sheaf.NonabelianH1.equivSheafH
      ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf)
      (Sheaf.NonabelianH1.mk (L.obj.smallFrameTorsor.ofIso X.restrictGmGrpIso)) := by
  rw [toUnitsH1, restrictedUnitsClassEquiv_apply, frameTorsorClass_mk,
    Scheme.Modules.restrict_mk_frameTorsor,
    Sheaf.NonabelianH1.map_mk_ofIso]

/-- The trivial line bundle determines the zero class in the first cohomology of units. -/
@[simp]
theorem LineBundleClass.toUnitsH1_one : LineBundleClass.toUnitsH1 X 1 = 0 := by
  rw [toUnitsH1, frameTorsorClass_one, Sheaf.NonabelianH1.restrict_one,
    restrictedUnitsClassEquiv_apply, Sheaf.NonabelianH1.map_one, Sheaf.NonabelianH1.equivSheafH_one]

private def tensorRestrictedFrame (L K : InvertibleSheaf X) (U : X.Opensᵒᵖ)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj U) (q : K.obj.smallFrameTorsor.sheaf.obj.obj U) :
    (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsor.sheaf.obj.obj U :=
  ((InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv U).symm
    (Scheme.Modules.frameMapOfIso (InvertibleSheaf.tensorProductObjIso L K).symm
      (X.restrictFunctor.obj U.unop)
      (Scheme.Modules.frameTensor (X.restrictFunctor.obj U.unop)
        (L.obj.smallFrameTorsorObjEquiv U p) (K.obj.smallFrameTorsorObjEquiv U q)))

private lemma tensorRestrictedFrame_equiv (L K : InvertibleSheaf X) (U : X.Opensᵒᵖ)
    (p : L.obj.smallFrameTorsor.sheaf.obj.obj U)
    (q : K.obj.smallFrameTorsor.sheaf.obj.obj U) :
    (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv U
        (tensorRestrictedFrame X L K U p q) =
      Scheme.Modules.frameMapOfIso (InvertibleSheaf.tensorProductObjIso L K).symm
        (X.restrictFunctor.obj U.unop)
        (Scheme.Modules.frameTensor (X.restrictFunctor.obj U.unop)
          (L.obj.smallFrameTorsorObjEquiv U p) (K.obj.smallFrameTorsorObjEquiv U q)) :=
  Equiv.apply_symm_apply _ _

private def tensorRestrictedFrames (L K : InvertibleSheaf X) :
    FunctorToTypes.prod L.obj.smallFrameTorsor.sheaf.obj K.obj.smallFrameTorsor.sheaf.obj ⟶
      (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsor.sheaf.obj where
  app U := ↾fun p ↦ tensorRestrictedFrame X L K U p.1 p.2
  naturality U V f := by
    ext p
    -- Evaluate the product presheaf map at the two sections.
    change tensorRestrictedFrame X L K V
      (L.obj.smallFrameTorsor.sheaf.obj.map f p.1) (K.obj.smallFrameTorsor.sheaf.obj.map f p.2) =
      (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsor.sheaf.obj.map f
        (tensorRestrictedFrame X L K U p.1 p.2)
    apply ((InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv V).injective
    simp only [Scheme.Modules.smallFrameTorsorObjEquiv_map, tensorRestrictedFrame_equiv]
    let g := (X.restrictFunctor.map f.unop)
    let p' := L.obj.smallFrameTorsorObjEquiv U p.1
    let q' := K.obj.smallFrameTorsorObjEquiv U p.2
    have h := Scheme.Modules.frameSheaf_map_frameMapOfIso
      (hJ := Scheme.zariskiTopology_le_fpqcTopology)
      (InvertibleSheaf.tensorProductObjIso L K).symm g
      (Scheme.Modules.frameTensor (X.restrictFunctor.obj U.unop) p' q')
    have h' := Scheme.Modules.frameTensor_map (hJ := Scheme.zariskiTopology_le_fpqcTopology) g p' q'
    exact (h.trans (congrArg (Scheme.Modules.frameMapOfIso
      (InvertibleSheaf.tensorProductObjIso L K).symm (X.restrictFunctor.obj V.unop)) h')).symm

private abbrev unitFrames (L : InvertibleSheaf X) :=
  L.obj.smallFrameTorsor.ofIso X.restrictGmGrpIso

private def tensorUnitFrames (L K : InvertibleSheaf X) :
    FunctorToTypes.prod (unitFrames X L).sheaf.obj (unitFrames X K).sheaf.obj ⟶
      (unitFrames X (InvertibleSheaf.tensorProduct L K)).sheaf.obj :=
  FunctorToTypes.prod.lift
      (FunctorToTypes.prod.fst ≫
        (L.obj.smallFrameTorsor.ofIsoSheafIso X.restrictGmGrpIso).inv.hom)
      (FunctorToTypes.prod.snd ≫
        (K.obj.smallFrameTorsor.ofIsoSheafIso X.restrictGmGrpIso).inv.hom) ≫
    tensorRestrictedFrames X L K ≫
      ((InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsor.ofIsoSheafIso
        X.restrictGmGrpIso).hom.hom

private lemma tensorUnitFrames_smul (L K : InvertibleSheaf X) (U : X.Opensᵒᵖ)
    (a b : ((abelianSheafToGrpSheaf (smallZariski X)).obj (smallUnits X)).obj.obj U)
    (p : (unitFrames X L).sheaf.obj.obj U) (q : (unitFrames X K).sheaf.obj.obj U) :
    (tensorUnitFrames X L K).app U (a • p, b • q) =
      (a * b) • (tensorUnitFrames X L K).app U (p, q) := by
  let e := X.restrictGmGrpIso
  let V := X.restrictFunctor.obj U.unop
  let E : (X.presheaf.obj U)ˣ ≃*
      ((abelianSheafToGrpSheaf (smallZariski X)).obj (smallUnits X)).obj.obj U :=
    abelianSheafToGrpSheafObjEquiv (smallUnits X) U
  obtain ⟨r, rfl⟩ := E.surjective a
  obtain ⟨s, rfl⟩ := E.surjective b
  let M := (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsor
  let p' : (L.obj.frameSheaf Scheme.zariskiTopology_le_fpqcTopology).obj.obj (op V) :=
    L.obj.smallFrameTorsorObjEquiv U ((L.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U p)
  let q' : (K.obj.frameSheaf Scheme.zariskiTopology_le_fpqcTopology).obj.obj (op V) :=
    K.obj.smallFrameTorsorObjEquiv U ((K.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U q)
  have h (p₀ : (unitFrames X L).sheaf.obj.obj U) (q₀ : (unitFrames X K).sheaf.obj.obj U) :
      (tensorUnitFrames X L K).app U (p₀, q₀) =
       (M.ofIsoSheafIso e).hom.hom.app U
         ((tensorRestrictedFrames X L K).app U
           ((L.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U p₀,
            (K.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U q₀)) := (rfl)
  rw [h, h, Sheaf.Torsor.smul_ofIsoSheafIso_hom_app, Sheaf.Torsor.ofIsoSheafIso_inv_app_smul,
    Sheaf.Torsor.ofIsoSheafIso_inv_app_smul]
  apply congrArg ((M.ofIsoSheafIso e).hom.hom.app U)
  apply ((InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv U).injective
  let p₀ := (L.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U p
  let q₀ := (K.obj.smallFrameTorsor.ofIsoSheafIso e).inv.hom.app U q
  let e₀ := (InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv U
  -- Evaluate the tensor map and the change-of-coefficients action pointwise.
  change e₀ (tensorRestrictedFrame X L K U (e.inv.hom.app U (E r) • p₀)
      (e.inv.hom.app U (E s) • q₀)) =
    e₀ (e.inv.hom.app U (E r * E s) • tensorRestrictedFrame X L K U p₀ q₀)
  dsimp only [e₀]
  rw [(InvertibleSheaf.tensorProduct L K).obj.smallFrameTorsorObjEquiv_smul]
  simp only [tensorRestrictedFrame_equiv, Scheme.Modules.smallFrameTorsorObjEquiv_smul]
  let ϕ : _ →* X.restrictedZariskiUnits.obj.obj U := (e.inv.hom.app U).hom
  let F := X.restrictedZariskiUnitsObjEquiv U.unop
  let g : (X.presheaf.obj U)ˣ →* Γ(U.unop.toScheme, ⊤)ˣ :=
    Units.map (X.restrictFunctorΓ.inv.app U).hom.toMonoidHom
  have hInv (t : (X.presheaf.obj U)ˣ) : e.inv.hom.app U (E t) = F (g t) :=
    X.restrictGmGrpIso_inv_app U t
  have hm : e.inv.hom.app U (E r * E s) = F (g r * g s) := by
    exact (map_mul ϕ (E r) (E s)).trans
      ((congrArg₂ (· * ·) (hInv r) (hInv s)).trans (map_mul F (g r) (g s)).symm)
  rw [hm, hInv r, hInv s]
  simp only [F, Scheme.restrictedZariskiUnitsObjEquiv_apply]
  exact (congrArg (Scheme.Modules.frameMapOfIso (InvertibleSheaf.tensorProductObjIso L K).symm V)
    (Scheme.Modules.frameTensor_smul V (g r) (g s) p' q')).trans
    (Scheme.Modules.frameMapOfIso_smul (InvertibleSheaf.tensorProductObjIso L K).symm V
      (Scheme.GmGrpObjEquiv (hJ := Scheme.zariskiTopology_le_fpqcTopology) V (g r * g s))
      (Scheme.Modules.frameTensor V p' q'))

/-- Tensor product of line-bundle classes maps to addition in the cohomology of the units. -/
@[simp]
theorem LineBundleClass.toUnitsH1_mul (L K : LineBundleClass X) :
    LineBundleClass.toUnitsH1 X (L * K) =
      LineBundleClass.toUnitsH1 X L + LineBundleClass.toUnitsH1 X K := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective L
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective K
  rw [← LineBundleClass.mk_tensorProduct]
  simp only [LineBundleClass.toUnitsH1_mk]
  exact Sheaf.NonabelianH1.equivSheafH_mk_add_of_pairing (unitFrames X L) (unitFrames X K)
    (unitFrames X (InvertibleSheaf.tensorProduct L K)) (tensorUnitFrames X L K)
    (tensorUnitFrames_smul X L K)

/-- The small Zariski cohomology class of a line bundle determines its isomorphism class. -/
theorem LineBundleClass.toUnitsH1_injective : Function.Injective (toUnitsH1 X) := by
  intro L M h
  apply frameTorsorClass_injective Scheme.zariskiTopology_le_fpqcTopology le_rfl
  apply Sheaf.NonabelianH1.restrict_injective (J := smallZariski X) (F := X.restrictFunctor)
  exact (restrictedUnitsClassEquiv X).injective h

/-- Every class in the first small Zariski cohomology of the units is realized by a line bundle. -/
theorem LineBundleClass.toUnitsH1_surjective : Function.Surjective (toUnitsH1 X) := by
  intro x
  obtain ⟨y, rfl⟩ := (restrictedUnitsClassEquiv X).surjective x
  obtain ⟨T, rfl⟩ := Sheaf.NonabelianH1.mk_surjective y
  obtain ⟨L, ⟨e⟩⟩ := exists_frameTorsorIso_smallZariski T
  refine ⟨mk L, ?_⟩
  have he := Sheaf.NonabelianH1.mk_eq_mk_of_hom e.inv
  rw [toUnitsH1, frameTorsorClass_mk, Scheme.Modules.restrict_mk_frameTorsor]
  exact congrArg (restrictedUnitsClassEquiv X) he

/-- The Picard group is isomorphic to small Zariski cohomology of the units, with tensor
product corresponding to addition in cohomology. -/
def LineBundleClass.unitsH1MulEquiv : LineBundleClass X ≃* Multiplicative
    (((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf).H 1) where
  toEquiv :=
    (Equiv.ofBijective (toUnitsH1 X) ⟨toUnitsH1_injective X, toUnitsH1_surjective X⟩).trans
      Multiplicative.ofAdd
  map_mul' L M := by
    exact (congrArg Multiplicative.ofAdd (toUnitsH1_mul X L M)).trans (ofAdd_add _ _)

/-- The group isomorphism takes the cohomology class of the restricted frame torsor. -/
@[simp]
theorem LineBundleClass.unitsH1MulEquiv_apply (L : LineBundleClass X) :
    unitsH1MulEquiv X L = Multiplicative.ofAdd (toUnitsH1 X L) := by
  calc
    _ = (unitsH1MulEquiv X).toEquiv L := (congrFun (MulEquiv.coe_toEquiv _) L).symm
    _ = _ := (Equiv.trans_apply _ _ _).trans
      (congrArg Multiplicative.ofAdd (Equiv.ofBijective_apply _ _ _))

end

end TauCeti.AlgebraicGeometry
