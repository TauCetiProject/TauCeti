/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorFlip
public import TauCeti.Algebra.Homology.Bifunctor.Augmentation
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory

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
  (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
  {X X' : A} {Y Y' : B} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ)

local instance : T.Additive := T.additive_of_flip_obj

section DeriveSecond

variable (hT : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)

include hT in
private theorem quasiIso_augmentation :
    QuasiIso (mapBifunctorAugmentation T P.π Q.complex) := by
  apply quasiIso_mapBifunctorAugmentation
  intro q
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
  rw [← cancel_mono (Q'.isoLeftDerivedObj (T.obj X') n).hom]
  simp [assoc, ← homologyMap_comp,
    isoLeftDerivedObj_hom_naturality b Q Q' g hg (T.obj X') n,
    leftDerived_app_comp_isoLeftDerivedObj_hom_assoc,
    mapBifunctorAugmentation_naturality T P.π Q.complex f g a hf]

end DeriveSecond

section Balance

variable [HasProjectiveResolutions A] [HasProjectiveResolutions B]
  (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
  (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology)

/-- For a biadditive bifunctor exact in either argument when the other is projective, the two
partial left derived functors agree. This comparison uses any two projective resolutions. -/
def leftDerivedBalanceIso :
    ((T.obj X).leftDerived n).obj Y ≅ ((T.flip.obj Y).leftDerived n).obj X :=
  (totalToLeftDerivedIso T P Q n h₁).symm ≪≫
    homologyMapIso (mapBifunctorFlipIso P.complex Q.complex T (.down ℕ)).symm n ≪≫
    totalToLeftDerivedIso T.flip Q P n (fun X hX ↦ by simpa only [Functor.flip_flip] using h₂ X hX)

/-- The balance comparison transports the total-complex computation along the signed flip. -/
@[reassoc (attr := simp)]
theorem totalToLeftDerivedIso_hom_comp_leftDerivedBalanceIso_hom :
    (totalToLeftDerivedIso T P Q n h₁).hom ≫ (leftDerivedBalanceIso T P Q n h₁ h₂).hom =
      homologyMap (mapBifunctorFlipIso P.complex Q.complex T (.down ℕ)).inv n ≫
        (totalToLeftDerivedIso T.flip Q P n
          (fun X hX ↦ by simpa only [Functor.flip_flip] using h₂ X hX)).hom := by
  simp [leftDerivedBalanceIso]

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
  have hflip : mapBifunctorMap f g T (.down ℕ) ≫
      (mapBifunctorFlipIso P'.complex Q'.complex T (.down ℕ)).inv =
    (mapBifunctorFlipIso P.complex Q.complex T (.down ℕ)).inv ≫
      mapBifunctorMap g f T.flip (.down ℕ) := by
    rw [Iso.eq_inv_comp, ← assoc, Iso.comp_inv_eq]
    exact (mapBifunctorFlipIso_hom_naturality f g T (.down ℕ)).symm
  have hflip' := congrArg (fun m ↦ homologyMap m n) hflip
  simp only [homologyMap_comp] at hflip'
  rw [← cancel_epi (totalToLeftDerivedIso T P Q n h₁).hom]
  simp [leftDerivedBalanceIso, ← reassoc_of% h₁', ← h₂', reassoc_of% hflip']

end Balance

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.Functor

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian B] [Abelian D]

section BifunctorBalance

variable [Abelian A]

/-- **Bifunctor balance for left derived functors.** For a biadditive bifunctor exact in either
argument when the other is projective, deriving in the second argument is naturally isomorphic to
deriving in the first argument. -/
def leftDerivedBalanceNatIso [HasProjectiveResolutions A] [HasProjectiveResolutions B]
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology) (n : ℕ) :
    T.leftDerivedLeft n ≅ (T.flip.leftDerivedLeft n).flip := by
  let e (X : A) (Y : B) :
      ((T.leftDerivedLeft n).obj X).obj Y ≅ ((T.flip.leftDerivedLeft n).obj Y).obj X :=
    ProjectiveResolution.leftDerivedBalanceIso T
      (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
  refine NatIso.ofComponents (fun X ↦ NatIso.ofComponents (e X) ?_) ?_
  · intro Y Y' g
    simpa only [Functor.flip_obj_map, NatTrans.leftDerived_id, NatTrans.id_app,
      Functor.map_id, id_comp, comp_id] using!
      ProjectiveResolution.leftDerivedBalanceIso_hom_naturality T
        (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
        (projectiveResolution X) (projectiveResolution Y') (𝟙 X) g
  · intro X X' f
    apply NatTrans.ext
    funext Y
    simpa only [NatTrans.comp_app, Functor.flip_map_app, NatTrans.leftDerived_id,
      NatTrans.id_app, Functor.map_id, id_comp, comp_id] using!
      ProjectiveResolution.leftDerivedBalanceIso_hom_naturality T
        (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
        (projectiveResolution X') (projectiveResolution Y) f (𝟙 Y)

/-- On each pair of objects, `leftDerivedBalanceNatIso` is `leftDerivedBalanceIso` on the chosen
projective resolutions. -/
@[simp]
theorem leftDerivedBalanceNatIso_app_app [HasProjectiveResolutions A] [HasProjectiveResolutions B]
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology) (n : ℕ) (X : A) (Y : B) :
    ((T.leftDerivedBalanceNatIso h₁ h₂ n).app X).app Y =
      eqToIso (congrArg (Functor.obj · Y) (T.leftDerivedLeft_obj n X)) ≪≫
        ProjectiveResolution.leftDerivedBalanceIso T
          (projectiveResolution X) (projectiveResolution Y) n h₁ h₂ ≪≫
        eqToIso (congrArg (Functor.obj · X) (T.flip.leftDerivedLeft_obj n Y)).symm := by
  ext
  -- Both `eqToHom`s are identities because `leftDerivedLeft_obj` holds definitionally.
  change (ProjectiveResolution.leftDerivedBalanceIso T
      (projectiveResolution X) (projectiveResolution Y) n h₁ h₂).hom =
    eqToHom rfl ≫ _ ≫ eqToHom rfl
  simp only [eqToHom_refl, id_comp, comp_id]

/-- Positive-degree `leftDerivedLeft` vanishes when the first argument is projective, via
bifunctor balance. -/
theorem isZero_leftDerivedLeft_succ_of_projective_right [HasProjectiveResolutions A]
    [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology)
    (X : A) (Y : B) [Projective X] (n : ℕ) :
    Limits.IsZero (((T.leftDerivedLeft (n + 1)).obj X).obj Y) :=
  Limits.IsZero.of_iso ((T.flip.obj Y).isZero_leftDerived_obj_projective_succ n X)
    (((T.leftDerivedBalanceNatIso h₁ h₂ (n + 1)).app X).app Y ≪≫
      eqToIso (congrArg (Functor.obj · X) (T.flip.leftDerivedLeft_obj (n + 1) Y)))

end BifunctorBalance

end CategoryTheory.Functor

namespace CategoryTheory.ProjectiveResolution

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D] [HasProjectiveResolutions A] [HasProjectiveResolutions B]

/-- Compute `T.leftDerivedLeft n` using any projective resolution `P` of the first argument. -/
def leftDerivedLeftIsoHomologyRight {X : A} (P : ProjectiveResolution X)
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology) (Y : B) (n : ℕ) :
    ((T.leftDerivedLeft n).obj X).obj Y ≅
      (((T.flip.obj Y).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n :=
  ((T.leftDerivedBalanceNatIso h₁ h₂ n).app X).app Y ≪≫ P.isoLeftDerivedObj (T.flip.obj Y) n

/-- `leftDerivedLeftIsoHomologyRight` first applies balance and then computes the derived functor
on `P`. -/
theorem leftDerivedLeftIsoHomologyRight_hom {X : A} (P : ProjectiveResolution X)
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology) (Y : B) (n : ℕ) :
    (P.leftDerivedLeftIsoHomologyRight T h₁ h₂ Y n).hom =
      ((T.leftDerivedBalanceNatIso h₁ h₂ n).hom.app X).app Y ≫
        eqToHom (congrArg (Functor.obj · X) (T.flip.leftDerivedLeft_obj n Y)) ≫
        (P.isoLeftDerivedObj (T.flip.obj Y) n).hom := by
  -- `T.flip.leftDerivedLeft_obj` holds definitionally, so the middle `eqToHom` is `𝟙`.
  let f : ((T.leftDerivedLeft n).obj X).obj Y ⟶ ((T.flip.obj Y).leftDerived n).obj X :=
    ((T.leftDerivedBalanceNatIso h₁ h₂ n).hom.app X).app Y
  change f ≫ (P.isoLeftDerivedObj (T.flip.obj Y) n).hom =
    f ≫ eqToHom rfl ≫ (P.isoLeftDerivedObj (T.flip.obj Y) n).hom
  rw [eqToHom_refl, id_comp]

/-- Naturality of `leftDerivedLeftIsoHomologyRight` in the second argument. -/
@[reassoc]
theorem leftDerivedLeftIsoHomologyRight_hom_naturality_left {X : A} (P : ProjectiveResolution X)
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology)
    {Y Y' : B} (f : Y ⟶ Y') (n : ℕ) :
    ((T.leftDerivedLeft n).obj X).map f ≫ (P.leftDerivedLeftIsoHomologyRight T h₁ h₂ Y' n).hom =
      (P.leftDerivedLeftIsoHomologyRight T h₁ h₂ Y n).hom ≫ homologyMap
        ((NatTrans.mapHomologicalComplex (T.flip.map f) (.down ℕ)).app P.complex) n := by
  let e := ((T.leftDerivedBalanceNatIso h₁ h₂ n).app X).hom
  let i := P.isoLeftDerivedObj (T.flip.obj Y) n
  let i' := P.isoLeftDerivedObj (T.flip.obj Y') n
  calc
    _ = ((T.leftDerivedLeft n).obj X).map f ≫ e.app Y' ≫ i'.hom := rfl
    _ = e.app Y ≫ ((T.flip.leftDerivedLeft n).flip.obj X).map f ≫ i'.hom :=
      e.naturality_assoc f i'.hom
    _ = e.app Y ≫ i.hom ≫ _ :=
      congrArg (e.app Y ≫ ·) (P.leftDerived_app_comp_isoLeftDerivedObj_hom (T.flip.map f) n)
    _ = _ := (assoc _ _ _).symm

/-- Naturality of `leftDerivedLeftIsoHomologyRight` in the first argument for any lift to a map of
projective resolutions. -/
@[reassoc]
theorem leftDerivedLeftIsoHomologyRight_hom_naturality_right {X X' : A} (g : X ⟶ X')
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g)
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ Y, (T.flip.obj Y).Additive]
    (h₁ : ∀ Y : B, Projective Y → (T.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X : A, Projective X → (T.obj X).PreservesHomology) (Y : B) (n : ℕ) :
    ((T.leftDerivedLeft n).map g).app Y ≫ (P'.leftDerivedLeftIsoHomologyRight T h₁ h₂ Y n).hom =
      (P.leftDerivedLeftIsoHomologyRight T h₁ h₂ Y n).hom ≫ homologyMap
        (((T.flip.obj Y).mapHomologicalComplex (.down ℕ)).map φ) n := by
  let e := (T.leftDerivedBalanceNatIso h₁ h₂ n).hom
  let i := P.isoLeftDerivedObj (T.flip.obj Y) n
  let i' := P'.isoLeftDerivedObj (T.flip.obj Y) n
  have h := NatTrans.congr_app (e.naturality g) Y
  simp only [NatTrans.comp_app] at h
  calc
    _ = ((T.leftDerivedLeft n).map g).app Y ≫ (e.app X').app Y ≫ i'.hom := rfl
    _ = (e.app X).app Y ≫ ((T.flip.leftDerivedLeft n).flip.map g).app Y ≫ i'.hom :=
      (reassoc_of% h) i'.hom
    _ = (e.app X).app Y ≫ i.hom ≫ _ :=
      congrArg ((e.app X).app Y ≫ ·)
        (isoLeftDerivedObj_hom_naturality g P P' φ hφ (T.flip.obj Y) n)
    _ = _ := (assoc _ _ _).symm

end CategoryTheory.ProjectiveResolution
