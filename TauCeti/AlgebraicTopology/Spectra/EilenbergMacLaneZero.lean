/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.Spectra.Free
public import TauCeti.AlgebraicTopology.Spectra.EilenbergMacLane

/-!
# Level zero of the Eilenberg–Mac Lane spectrum

The zeroth level of the symmetric spectrum `HR` is the discrete simplicial set on `R`,
naturally in the coefficient ring. Its simplicial components are the elements of `R`.
The free-evaluation adjunction identifies strict maps from a suspension spectrum into
`HR` with functions from the components of its source space to `R` vanishing on the
base component, naturally in both variables. These are point-set computations,
before any stable fibrant replacement.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, Example 1.2.5.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace TauCeti

noncomputable section

namespace PointedSSet

variable (R : Type u) [Ring R]

/-- Every simplex of the reduced free module on the smash unit is determined
by its coefficient on the unique non-basepoint simplex. -/
def reducedFreeUnitEquiv (n : SimplexCategoryᵒᵖ) :
    ReducedFreeModule R ((𝟙_ PointedSSet.{u}).point n) ≃ₗ[R] R := by
  classical
  let F : ReducedFreeModule R ((𝟙_ PointedSSet.{u}).point n) →ₗ[R] R :=
    ReducedFreeModule.lift R ⟨fun x ↦ if x = tensorUnitSimplex n then 1 else 0, by
      change (if (𝟙_ PointedSSet.{u}).point n = tensorUnitSimplex n then (1 : R) else 0) = 0
      rw [ite_eq_right (tensorUnitSimplex_ne_point n).symm]⟩
  have he : F (ReducedFreeModule.mk R (tensorUnitSimplex n)) = 1 := by
    unfold F
    rw [ReducedFreeModule.lift_mk]
    exact ite_eq_left rfl
  refine LinearEquiv.ofLinearMap F
    (LinearMap.toSpanSingleton R _ (ReducedFreeModule.mk R (tensorUnitSimplex n))) ?_ ?_
  · ext
    simp [he]
  · apply ReducedFreeModule.linearMap_ext
    intro x
    rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl <;> simp [he]

/-- The non-basepoint basis element of the smash unit has coefficient one. -/
@[simp]
lemma reducedFreeUnitEquiv_mk (n : SimplexCategoryᵒᵖ) :
    reducedFreeUnitEquiv R n (ReducedFreeModule.mk R (tensorUnitSimplex n)) = 1 := by
  classical
  unfold reducedFreeUnitEquiv
  simp [ReducedFreeModule.lift_mk]

/-- The reduced free module on the smash unit has constant underlying simplicial set. -/
def reducedFreeUnitIso :
    ((reducedFree R).obj (𝟙_ PointedSSet)).right ≅ (Functor.const SimplexCategoryᵒᵖ).obj R :=
  NatIso.ofComponents (fun n ↦ (reducedFreeUnitEquiv R n).toEquiv.toIso) (by
    intro n m f
    ext v
    change reducedFreeUnitEquiv R m
      (ReducedFreeModule.map R _ (map_point (𝟙_ PointedSSet.{u}) f) v) =
        reducedFreeUnitEquiv R n v
    induction v using ReducedFreeModule.induction_on R with
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | smul_mk r x =>
      rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl <;> simp)

variable {R} {S : Type u} [Ring S]

/-- At the smash unit, change of coefficients is the original ring map. -/
@[reassoc]
lemma reducedFreeRingMap_reducedFreeUnitIso_hom (φ : R →+* S) :
    ((reducedFreeRingMap φ).app (𝟙_ PointedSSet)).right ≫ (reducedFreeUnitIso S).hom =
      (reducedFreeUnitIso R).hom ≫ (Functor.const _).map (↾φ) := by
  apply NatTrans.ext
  funext n
  simp only [reducedFreeUnitIso, NatTrans.comp_app, NatIso.ofComponents_hom_app]
  ext v
  change reducedFreeUnitEquiv S n (((reducedFreeRingMap φ).app
      (𝟙_ PointedSSet)).right.app n v) = φ (reducedFreeUnitEquiv R n v)
  rw [reducedFreeRingMap_app_right_app]
  induction v using ReducedFreeModule.induction_on R with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | smul_mk r x =>
    rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl <;> simp [map_smulₛₗ]

end PointedSSet

namespace SymmetricSpectrum

open PointedSSet

variable (R : Type) [CommRing R]

/-- Level zero of the Eilenberg–Mac Lane symmetric spectrum is discrete. -/
def eilenbergMacLaneZeroIso :
    ((eilenbergMacLane R).X.functor.obj (FiniteBijection.mk 0)).right ≅
      (Functor.const SimplexCategoryᵒᵖ).obj R :=
  (Under.forget _).mapIso ((reducedFree R).mapIso
    (smashPowUnitIso circle (Fin 0)).symm) ≪≫ reducedFreeUnitIso R

/-- The basepoint of each simplicial degree has coefficient zero. -/
lemma eilenbergMacLaneZeroIso_hom_app_point (n : SimplexCategoryᵒᵖ) :
    (eilenbergMacLaneZeroIso R).hom.app n
      (((eilenbergMacLane R).X.functor.obj (FiniteBijection.mk 0)).point n) = (0 : R) := by
  simp only [eilenbergMacLaneZeroIso, reducedFreeUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, smashPowUnitIso_inv, NatTrans.comp_app, types_comp_apply,
    NatIso.ofComponents_hom_app]
  change reducedFreeUnitEquiv R n
    ((((reducedFree R).map (smashPowToUnit circle (Fin 0))).right.app n)
      (((reducedFree R).obj (circle.smashPow (Fin 0))).point n)) = _
  rw [app_point, reducedFree_obj_point, map_zero]

variable {R} {S : Type} [CommRing S]

/-- The Eilenberg–Mac Lane ring spectrum map reads as `φ` at level zero. -/
@[reassoc]
lemma eilenbergMacLaneMap_eilenbergMacLaneZeroIso_hom (φ : R →+* S) :
    ((eilenbergMacLaneMap φ).hom.natTrans.app (FiniteBijection.mk 0)).right ≫
      (eilenbergMacLaneZeroIso S).hom =
    (eilenbergMacLaneZeroIso R).hom ≫ (Functor.const _).map (↾φ) := by
  rw [eilenbergMacLaneMap_hom, SymmetricSequence.eilenbergMacLaneMap_natTrans_app]
  simp only [eilenbergMacLaneZeroIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, smashPowUnitIso_inv]
  change ((reducedFreeRingMap φ).app (circle.smashPow (Fin 0))).right ≫
      ((reducedFree S).map (smashPowToUnit circle (Fin 0))).right ≫ (reducedFreeUnitIso S).hom =
    (((reducedFree R).map (smashPowToUnit circle (Fin 0))).right ≫ (reducedFreeUnitIso R).hom) ≫ _
  rw [Category.assoc, ← reducedFreeRingMap_reducedFreeUnitIso_hom, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (fun f ↦ (Under.forget _).map f ≫ (reducedFreeUnitIso S).hom)
    ((reducedFreeRingMap φ).naturality (smashPowToUnit circle (Fin 0))).symm

variable (R)

/-- The sphere unit has value one on the non-basepoint simplex of level zero. -/
lemma eilenbergMacLaneZeroIso_hom_app_one (n : SimplexCategoryᵒᵖ) :
    (eilenbergMacLaneZeroIso R).hom.app n
      (((MonObj.one : 𝟙_ SymmetricSpectrum ⟶ eilenbergMacLane R).hom.natTrans.app
        (FiniteBijection.mk 0)).right.app n
          ((smashPowUnitIso circle (Fin 0)).hom.right.app n (tensorUnitSimplex n))) = (1 : R) := by
  rw [eilenbergMacLane_one_hom, SymmetricSequence.sphereToEilenbergMacLane_natTrans_app]
  simp only [eilenbergMacLaneZeroIso, reducedFreeUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, smashPowUnitIso_inv, NatTrans.comp_app, types_comp_apply,
    NatIso.ofComponents_hom_app]
  change reducedFreeUnitEquiv R n
    ((((reducedFree R).map (smashPowToUnit circle (Fin 0))).right.app n)
      ((reducedFreeι R _).right.app n _)) = _
  rw [reducedFreeι_right_app, reducedFree_map_app, ReducedFreeModule.map_mk]
  rw [← comp_right_app_apply, smashPowUnitIso_hom_comp_smashPowToUnit]
  exact reducedFreeUnitEquiv_mk R n

/-- The simplicial components of level zero of the symmetric spectrum `HR`. -/
def eilenbergMacLaneZeroPiZero :
    SSet.π₀ ((eilenbergMacLane R).X.functor.obj (FiniteBijection.mk 0)).right ≃ R where
  toFun := SSet.homConstEquiv R _ (eilenbergMacLaneZeroIso R).hom
  invFun r := SSet.π₀.mk ((eilenbergMacLaneZeroIso R).inv.app (Opposite.op ⦋0⦌) r)
  left_inv := SSet.π₀.rec fun x ↦ by
    dsimp only
    rw [SSet.homConstEquiv_apply_mk, ← types_comp_apply, Iso.hom_inv_id_app]
    rfl
  right_inv r := by
    rw [SSet.homConstEquiv_apply_mk, ← types_comp_apply, Iso.inv_hom_id_app]
    rfl

@[simp]
lemma eilenbergMacLaneZeroPiZero_mk
    (x : ((eilenbergMacLane R).X.functor.obj (FiniteBijection.mk 0)).right _⦋0⦌) :
    eilenbergMacLaneZeroPiZero R (SSet.π₀.mk x) =
      (eilenbergMacLaneZeroIso R).hom.app (Opposite.op ⦋0⦌) x :=
  SSet.homConstEquiv_apply_mk R _ _

variable {R}

/-- The map on level-zero components induced by coefficient change. -/
lemma eilenbergMacLaneZeroPiZero_map (φ : R →+* S)
    (x : SSet.π₀ ((eilenbergMacLane R).X.functor.obj (FiniteBijection.mk 0)).right) :
    eilenbergMacLaneZeroPiZero S
      (SSet.mapπ₀ ((eilenbergMacLaneMap φ).hom.natTrans.app (FiniteBijection.mk 0)).right x) =
    φ (eilenbergMacLaneZeroPiZero R x) := by
  induction x using SSet.π₀.rec with
  | mk v =>
    rw [SSet.mapπ₀_mk, eilenbergMacLaneZeroPiZero_mk, eilenbergMacLaneZeroPiZero_mk]
    exact ConcreteCategory.congr_hom (congr_app
      (eilenbergMacLaneMap_eilenbergMacLaneZeroIso_hom φ) (Opposite.op ⦋0⦌)) v

variable (R)

/-- Maps to the zeroth level are classified by based functions on components. -/
def homEilenbergMacLaneZeroEquiv (X : PointedSSet.{0}) :
    (X ⟶ (evaluation 0).obj (eilenbergMacLane R)) ≃
      {g : SSet.π₀ X.right → R // g (SSet.π₀.mk (X.point (Opposite.op ⦋0⦌))) = 0} where
  toFun f := ⟨SSet.homConstEquiv R _ (f.right ≫ (eilenbergMacLaneZeroIso R).hom), by
    rw [SSet.homConstEquiv_apply_mk, NatTrans.comp_app, types_comp_apply, app_point]
    exact eilenbergMacLaneZeroIso_hom_app_point R _⟩
  invFun g := Under.homMk
    ((SSet.homConstEquiv R _).symm g.val ≫ (eilenbergMacLaneZeroIso R).inv) (by
      rw [← cancel_mono (eilenbergMacLaneZeroIso R).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, SSet.homConstEquiv_symm_apply]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro s
      simp only [NatTrans.comp_app, types_comp_apply, hom_app,
        eilenbergMacLaneZeroIso_hom_app_point]
      change g.val ((SSet.toπ₀ X.right).app n (X.point n)) = 0
      rw [SSet.toπ₀_app, map_point]
      exact g.property)
  left_inv f := by
    apply Under.UnderMorphism.ext
    dsimp only [Under.homMk_right]
    rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv g := by
    apply Subtype.ext
    dsimp only [Under.homMk_right]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]

/-- The strict maps from the suspension spectrum `F₀ X` into `HR` are exactly
the functions from components of `X` to `R` vanishing on the base component. -/
def suspensionHomEilenbergMacLaneEquiv (X : PointedSSet.{0}) :
    ((free 0).obj X ⟶ eilenbergMacLane R) ≃
      {g : SSet.π₀ X.right → R // g (SSet.π₀.mk (X.point (Opposite.op ⦋0⦌))) = 0} :=
  ((freeEvaluationAdjunction 0).homEquiv X _).trans (homEilenbergMacLaneZeroEquiv R X)

variable {R} {X Y : PointedSSet.{0}}

/-- Read off the value on a component using the adjoint map at the corresponding vertex. -/
lemma suspensionHomEilenbergMacLaneEquiv_mk
    (f : (free 0).obj X ⟶ eilenbergMacLane R) (x : X.right _⦋0⦌) :
    (suspensionHomEilenbergMacLaneEquiv R X f).val (SSet.π₀.mk x) =
      (eilenbergMacLaneZeroIso R).hom.app (Opposite.op ⦋0⦌)
        ((((freeEvaluationAdjunction 0).homEquiv X _ f).right.app (Opposite.op ⦋0⦌)) x) := by
  change SSet.homConstEquiv R _
    (((freeEvaluationAdjunction 0).homEquiv X _ f).right ≫ (eilenbergMacLaneZeroIso R).hom)
      (SSet.π₀.mk x) = _
  rw [SSet.homConstEquiv_apply_mk, NatTrans.comp_app, types_comp_apply]

/-- Pullback along a map of suspension spectra reads as pullback on components. -/
lemma suspensionHomEilenbergMacLaneEquiv_precomp (u : X ⟶ Y)
    (f : (free 0).obj Y ⟶ eilenbergMacLane R) (x : SSet.π₀ X.right) :
    (suspensionHomEilenbergMacLaneEquiv R X ((free 0).map u ≫ f)).val x =
      (suspensionHomEilenbergMacLaneEquiv R Y f).val (SSet.mapπ₀ u.right x) := by
  induction x using SSet.π₀.rec with
  | mk v =>
    rw [SSet.mapπ₀_mk, suspensionHomEilenbergMacLaneEquiv_mk, suspensionHomEilenbergMacLaneEquiv_mk,
      Adjunction.homEquiv_naturality_left, comp_right_app_apply]

/-- Postcomposition by the map of Eilenberg–Mac Lane spectra induced by `φ`
acts on each component by `φ`. -/
lemma suspensionHomEilenbergMacLaneEquiv_postcomp (φ : R →+* S)
    (f : (free 0).obj X ⟶ eilenbergMacLane R) (x : SSet.π₀ X.right) :
    (suspensionHomEilenbergMacLaneEquiv S X (f ≫ eilenbergMacLaneMap φ)).val x =
      φ ((suspensionHomEilenbergMacLaneEquiv R X f).val x) := by
  induction x using SSet.π₀.rec with
  | mk v =>
    rw [suspensionHomEilenbergMacLaneEquiv_mk, suspensionHomEilenbergMacLaneEquiv_mk,
      Adjunction.homEquiv_naturality_right, comp_right_app_apply]
    exact ConcreteCategory.congr_hom (congr_app
      (eilenbergMacLaneMap_eilenbergMacLaneZeroIso_hom φ) (Opposite.op ⦋0⦌)) _

end SymmetricSpectrum
end
end TauCeti
end
