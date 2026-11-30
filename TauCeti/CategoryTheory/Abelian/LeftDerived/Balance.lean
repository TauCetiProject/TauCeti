/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Augmentation
public import TauCeti.CategoryTheory.Abelian.LeftDerived

import Mathlib.Algebra.Homology.BifunctorFlip

/-!
# Balance for left derived functors of a bifunctor

For a biadditive functor, suppose that fixing a projective object in either argument gives an
exact functor in the other argument. Then the left derived functors taken in either argument
agree. Both are computed by the homology of the total complex of the bifunctor applied to
projective resolutions in both arguments.

The comparison uses the two augmentations of the total complex, as in C. A. Weibel,
*An Introduction to Homological Algebra*, Theorem 2.7.2 and the discussion of left balanced
functors in §2.7.
-/

public section

noncomputable section

open CategoryTheory Category HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

variable {A B D : Type*} [Category A] [Abelian A]
  [Category B] [Abelian B] [Category D] [Abelian D]
  (T : A ⥤ B ⥤ D) [T.Additive] [∀ X, (T.obj X).Additive]
  {X X' : A} {Y Y' : B} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ)

section DeriveSecond

variable (hT : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)

include hT in
private theorem quasiIso_augmentation :
    QuasiIso (mapBifunctorAugmentation T P.π Q.complex) := by
  apply quasiIso_mapBifunctorAugmentation
  intro q
  have : (T.flip.obj (Q.complex.X q)).Additive := by
    constructor
    intro U V f g
    simp [Functor.flip_obj_map]
  have := hT (Q.complex.X q) (Q.projective q)
  exact quasiIso_map_of_preservesHomology P.π (T.flip.obj (Q.complex.X q))

variable [HasProjectiveResolutions B]

/-- If fixing a projective second argument makes a bifunctor exact, the augmentation of the
first resolution identifies homology of the total complex with the functor derived in the
second argument. -/
def totalToLeftDerivedIso :
    (mapBifunctor P.complex Q.complex T (.down ℕ)).homology n ≅
      ((T.obj X).leftDerived n).obj Y :=
  have := quasiIso_augmentation T P Q hT
  isoOfQuasiIsoAt (mapBifunctorAugmentation T P.π Q.complex) n ≪≫
    (Q.isoLeftDerivedObj (T.obj X) n).symm

/-- After computing the derived functor on the second resolution, the comparison from the total
complex is induced by the first augmentation. -/
@[reassoc (attr := simp)]
theorem totalToLeftDerivedIso_hom_comp_isoLeftDerivedObj_hom :
    (totalToLeftDerivedIso T P Q n hT).hom ≫ (Q.isoLeftDerivedObj (T.obj X) n).hom =
      homologyMap (mapBifunctorAugmentation T P.π Q.complex) n := by
  simp [totalToLeftDerivedIso]

/-- The total-complex computation of the functor derived in the second argument is natural for
maps of the two projective resolutions lifting maps of the resolved objects. -/
@[reassoc]
theorem totalToLeftDerivedIso_hom_naturality
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (f : P.complex ⟶ P'.complex) (g : Q.complex ⟶ Q'.complex)
    (hf : f.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ a) (hg : g.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ b) :
    homologyMap (mapBifunctorMap f g T (.down ℕ)) n ≫ (totalToLeftDerivedIso T P' Q' n hT).hom =
      (totalToLeftDerivedIso T P Q n hT).hom ≫
        (NatTrans.leftDerived (T.map a) n).app Y ≫ ((T.obj X').leftDerived n).map b := by
  rw [← cancel_mono (Q'.isoLeftDerivedObj (T.obj X') n).hom, assoc,
    totalToLeftDerivedIso_hom_comp_isoLeftDerivedObj_hom, assoc, assoc,
    isoLeftDerivedObj_hom_naturality b Q Q' g hg (T.obj X') n,
    leftDerived_app_comp_isoLeftDerivedObj_hom_assoc,
    totalToLeftDerivedIso_hom_comp_isoLeftDerivedObj_hom_assoc]
  simpa only [homologyMap_comp, Functor.comp_map, homologyFunctor_map] using
    congrArg (fun m ↦ homologyMap m n)
      (mapBifunctorAugmentation_naturality T P.π Q.complex f g a hf)

end DeriveSecond

section Balance

variable [HasProjectiveResolutions A] [HasProjectiveResolutions B]
  [∀ Y, (T.flip.obj Y).Additive]
  (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
  (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology)

local instance : T.flip.Additive where
  map_add := by aesop_cat

/-- For a biadditive bifunctor exact in either argument when the other is projective, the two
partial left derived functors agree. This comparison uses any two projective resolutions. -/
def leftDerivedBalanceIso :
    ((T.obj X).leftDerived n).obj Y ≅ ((T.flip.obj Y).leftDerived n).obj X :=
  (totalToLeftDerivedIso T P Q n h₁).symm ≪≫
    homologyMapIso (mapBifunctorFlipIso P.complex Q.complex T (.down ℕ)).symm n ≪≫
    totalToLeftDerivedIso T.flip Q P n (fun X hX ↦ by simpa only [Functor.flip_flip] using h₂ X hX)

/-- The comparison of the two partial left derived functors commutes with the maps in both
arguments. In particular, using identity maps on the resolved objects gives independence of
the choice of resolutions. -/
@[reassoc]
theorem leftDerivedBalanceIso_hom_naturality
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y') (a : X ⟶ X') (b : Y ⟶ Y') :
    (NatTrans.leftDerived (T.map a) n).app Y ≫ ((T.obj X').leftDerived n).map b ≫
        (leftDerivedBalanceIso T P' Q' n h₁ h₂).hom =
      (leftDerivedBalanceIso T P Q n h₁ h₂).hom ≫
        (NatTrans.leftDerived (T.flip.map b) n).app X ≫ ((T.flip.obj Y').leftDerived n).map a := by
  let f := ProjectiveResolution.lift a P P'
  let g := ProjectiveResolution.lift b Q Q'
  have h₁' := totalToLeftDerivedIso_hom_naturality T P Q n h₁ P' Q' a b f g
    (lift_commutes_zero a P P') (lift_commutes_zero b Q Q')
  have h₂' := totalToLeftDerivedIso_hom_naturality T.flip Q P n
    (fun X hX ↦ by simpa only [Functor.flip_flip] using h₂ X hX) Q' P' b a g f
    (lift_commutes_zero b Q Q') (lift_commutes_zero a P P')
  have hflip := congrArg (fun m ↦ homologyMap m n)
    (mapBifunctorFlipIso_hom_naturality f g T (.down ℕ))
  rw [← cancel_epi (totalToLeftDerivedIso T P Q n h₁).hom]
  simp only [leftDerivedBalanceIso, Iso.trans_hom, Iso.symm_hom, assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h₁', Iso.hom_inv_id_assoc, ← h₂']
  simp only [homologyMapIso, Iso.symm_hom]
  simp only [homologyMap_comp] at hflip
  rw [← cancel_epi (homologyMapIso (mapBifunctorFlipIso P.complex Q.complex T (.down ℕ)) n).hom]
  simp only [homologyMapIso_hom]
  rw [← reassoc_of% hflip]
  have hcancel {U : A} {V : B} (R : ProjectiveResolution U) (S : ProjectiveResolution V) :
      homologyMap (mapBifunctorFlipIso R.complex S.complex T (.down ℕ)).hom n ≫
        homologyMap (mapBifunctorFlipIso R.complex S.complex T (.down ℕ)).inv n = 𝟙 _ :=
    (homologyMapIso (mapBifunctorFlipIso R.complex S.complex T (.down ℕ)) n).hom_inv_id
  simp only [reassoc_of% hcancel P Q, reassoc_of% hcancel P' Q']

end Balance

end CategoryTheory.ProjectiveResolution
