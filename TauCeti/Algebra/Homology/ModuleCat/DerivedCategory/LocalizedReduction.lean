/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Category.ModuleCat.Localization
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Localized derived reductions

Reduction modulo a scalar is represented by its cone. Exact localization commutes with
cohomology, so vanishing of the localized reduction is equivalent to invertibility of
the scalar after localization. We use the latter formulation to transport the test along
isomorphisms, shifts and distinguished triangles.
-/

public section

open CategoryTheory Limits Pretriangulated

universe w u v

namespace DerivedCategory

variable {A : Type u} [CommRing A] [Small.{v} A]
  [HasDerivedCategory.{w} (ModuleCat.{v} A)]
  {M N : DerivedCategory (ModuleCat.{v} A)} {S : Submonoid A} {a : A}

private noncomputable abbrev localize (S : Submonoid A) : ModuleCat.{v} A ⥤ ModuleCat.{v} A :=
  ModuleCat.localizedModuleFunctor S ⋙
    ModuleCat.restrictScalars (algebraMap A (Localization S))

/-- The derived reduction of `M` modulo `a` vanishes after localization at `S`,
meaning that multiplication by `a` becomes invertible. -/
def HasZeroLocalizedReduction (M : DerivedCategory (ModuleCat.{v} A)) (S : Submonoid A)
    (a : A) : Prop :=
  IsIso ((localize S).mapDerivedCategory.map (a • 𝟙 M))

/-- The localized test says that the localization functor inverts multiplication by `a`. -/
theorem hasZeroLocalizedReduction_iff_isIso :
    HasZeroLocalizedReduction M S a ↔ IsIso ((ModuleCat.localizedModuleFunctor S ⋙
      ModuleCat.restrictScalars (algebraMap A (Localization S))).mapDerivedCategory.map
        (a • 𝟙 M)) := Iff.rfl

/-- An invertible scalar action passes the test at every submonoid. -/
theorem hasZeroLocalizedReduction_of_isIso (_ : IsIso (a • 𝟙 M)) :
    HasZeroLocalizedReduction M S a :=
  (localize S).mapDerivedCategory.map_isIso (a • 𝟙 M)

/-- Reduction modulo one always vanishes. -/
@[simp]
theorem hasZeroLocalizedReduction_one : HasZeroLocalizedReduction M S 1 :=
  hasZeroLocalizedReduction_of_isIso (by rw [one_smul]; infer_instance)

/-- Every denominator acts invertibly after localization, as seen on cohomology. -/
theorem hasZeroLocalizedReduction_of_mem (ha : a ∈ S) : HasZeroLocalizedReduction M S a := by
  let F := localize S
  refine (DerivedCategory.isIso_iff _ _).mpr fun i ↦ ?_
  rw [← Functor.comp_map, NatIso.isIso_map_iff (F.mapDerivedCategoryCompHomologyFunctorIso i)]
  simp only [F, localize, Functor.comp_map, Functor.map_smul, (homologyFunctor _ i).map_id,
    ModuleCat.localizedModuleFunctor_map]
  apply +allowSynthFailures CategoryTheory.Functor.map_isIso
  exact ModuleCat.isIso_localizedModuleMap_smul_id _ ha

/-- A product acts invertibly after localization exactly when both factors do. -/
theorem hasZeroLocalizedReduction_mul_iff {b : A} :
    HasZeroLocalizedReduction M S (a * b) ↔
      HasZeroLocalizedReduction M S a ∧ HasZeroLocalizedReduction M S b := by
  let f := (localize S).mapDerivedCategory.mapEnd (X := M)
  have h (x : A) : IsUnit (f (algebraMap A (End M) x)) ↔ HasZeroLocalizedReduction M S x := by
    simp only [isUnit_iff_isIso, f, Functor.mapEnd_apply_asHom, End.algebraMap_asHom,
      hasZeroLocalizedReduction_iff_isIso]
  rw [← h, ← h, ← h, map_mul, map_mul]
  exact ((Algebra.commute_algebraMap_left _ _).map f).isUnit_mul_iff

/-- The test can be computed on the cohomology of any distinguished cone of `a`. -/
theorem hasZeroLocalizedReduction_iff {Z : DerivedCategory (ModuleCat.{v} A)}
    {g : M ⟶ Z} {k : Z ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (a • 𝟙 M) g k ∈ distTriang _) :
    HasZeroLocalizedReduction M S a ↔ ∀ i : ℤ, Subsingleton
      (LocalizedModule S ((homologyFunctor (ModuleCat.{v} A) i).obj Z)) := by
  let F := localize S
  have ht := F.mapDerivedCategory.map_distinguished _ hT
  refine (Triangle.isZero₃_iff_isIso₁ _ ht).symm.trans ?_
  simp only [Functor.mapTriangle_obj, Triangle.mk_obj₃]
  have e (i : ℤ) := (F.mapDerivedCategoryCompHomologyFunctorIso i).app Z
  have hziff (N : ModuleCat.{v} A) :
      IsZero (F.obj N) ↔ Subsingleton (LocalizedModule S N) := by
    simp [F, localize]
  constructor
  · intro h i
    have hz := ((homologyFunctor _ i).map_isZero h).of_iso (e i).symm
    exact (hziff _).mp hz
  · intro h
    refine isZero_of_isZero_homology fun i ↦ IsZero.of_iso ?_ (e i)
    exact (hziff _).mpr (h i)

/-- Enlarging the submonoid preserves vanishing of the localized reduction. -/
theorem hasZeroLocalizedReduction_of_le {T : Submonoid A} (hST : S ≤ T)
    (h : HasZeroLocalizedReduction M S a) : HasZeroLocalizedReduction M T a := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle (a • 𝟙 M)
  refine (hasZeroLocalizedReduction_iff hT).mpr fun i ↦ LocalizedModule.subsingleton_iff.mpr ?_
  intro x
  obtain ⟨s, hs, hx⟩ := LocalizedModule.subsingleton_iff.mp
    ((hasZeroLocalizedReduction_iff hT).mp h i) x
  exact ⟨s, hST hs, hx⟩

/-- The test is invariant under isomorphism of the object being reduced. -/
theorem _root_.CategoryTheory.Iso.hasZeroLocalizedReduction_iff_of_iso (e : M ≅ N) :
    HasZeroLocalizedReduction M S a ↔ HasZeroLocalizedReduction N S a := by
  let F := (localize S).mapDerivedCategory
  let d : Arrow.mk (a • 𝟙 M) ≅ Arrow.mk (a • 𝟙 N) :=
    Arrow.isoMk e e (by simp)
  exact Arrow.isIso_hom_iff_isIso_hom_of_isIso (F.mapArrow.mapIso d).hom

/-- Shifting an object does not change the localized reduction test. -/
@[simp]
theorem hasZeroLocalizedReduction_shift_iff (n : ℤ) :
    HasZeroLocalizedReduction (M⟦n⟧) S a ↔ HasZeroLocalizedReduction M S a := by
  let F := (localize S).mapDerivedCategory
  have h := (NatIso.isIso_map_iff (F.commShiftIso n) (a • 𝟙 M)).trans
    (isIso_iff_of_reflects_iso _ (shiftFunctor _ n))
  rw [Functor.comp_map, Functor.map_smul, (shiftFunctor _ n).map_id] at h
  exact h

/-- Vanishing on the last two terms of a distinguished triangle implies it on the first. -/
theorem _root_.CategoryTheory.Pretriangulated.Triangle.hasZeroLocalizedReduction_of_distTriang₁
    (T : Triangle (DerivedCategory (ModuleCat.{v} A))) (hT : T ∈ distTriang _)
    (h₂ : HasZeroLocalizedReduction T.obj₂ S a) (h₃ : HasZeroLocalizedReduction T.obj₃ S a) :
    HasZeroLocalizedReduction T.obj₁ S a := by
  let F := (localize S).mapDerivedCategory
  have ht := F.map_distinguished _ hT
  exact isIso₁_of_isIso₂₃ (F.mapTriangle.map (a • 𝟙 T)) ht ht h₂ h₃

/-- Vanishing on the outer terms of a distinguished triangle implies it on the middle. -/
theorem _root_.CategoryTheory.Pretriangulated.Triangle.hasZeroLocalizedReduction_of_distTriang₂
    (T : Triangle (DerivedCategory (ModuleCat.{v} A))) (hT : T ∈ distTriang _)
    (h₁ : HasZeroLocalizedReduction T.obj₁ S a) (h₃ : HasZeroLocalizedReduction T.obj₃ S a) :
    HasZeroLocalizedReduction T.obj₂ S a := by
  let F := (localize S).mapDerivedCategory
  have ht := F.map_distinguished _ hT
  exact isIso₂_of_isIso₁₃ (F.mapTriangle.map (a • 𝟙 T)) ht ht h₁ h₃

/-- Vanishing on the first two terms of a distinguished triangle implies it on the third. -/
theorem _root_.CategoryTheory.Pretriangulated.Triangle.hasZeroLocalizedReduction_of_distTriang₃
    (T : Triangle (DerivedCategory (ModuleCat.{v} A))) (hT : T ∈ distTriang _)
    (h₁ : HasZeroLocalizedReduction T.obj₁ S a) (h₂ : HasZeroLocalizedReduction T.obj₂ S a) :
    HasZeroLocalizedReduction T.obj₃ S a := by
  let F := (localize S).mapDerivedCategory
  have ht := F.map_distinguished _ hT
  exact isIso₃_of_isIso₁₂ (F.mapTriangle.map (a • 𝟙 T)) ht ht h₁ h₂

/-- If all denominators act invertibly, vanishing after localization already implies
invertibility of the scalar before localization. -/
theorem isIso_smul_id_of_hasZeroLocalizedReduction
    (hs : ∀ s ∈ S, IsIso (s • 𝟙 M)) (h : HasZeroLocalizedReduction M S a) :
    IsIso (a • 𝟙 M) := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle (a • 𝟙 M)
  have hZ := (hasZeroLocalizedReduction_iff hT).mp h
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).mp (isZero_of_isZero_homology fun i ↦ ?_)
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ?_
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨s, hm, hx⟩ := LocalizedModule.subsingleton_iff.mp (hZ i) x
  have : IsIso (s • 𝟙 Z) := isIso₃_of_isIso₁₂ (s • 𝟙 _) hT hT (hs s hm) (hs s hm)
  let F := homologyFunctor (ModuleCat.{v} A) i
  have := F.isIso_smul_id_obj s Z
  apply (ModuleCat.mono_iff_injective (s • 𝟙 (F.obj Z))).mp inferInstance
  -- Applying the scalar multiple of the identity in ModuleCat gives scalar multiplication.
  simpa [F] using hx

/-- Localizing at the trivial submonoid leaves the scalar test unchanged. -/
@[simp]
theorem hasZeroLocalizedReduction_bot_iff :
    HasZeroLocalizedReduction M ⊥ a ↔ IsIso (a • 𝟙 M) := by
  refine ⟨isIso_smul_id_of_hasZeroLocalizedReduction ?_, hasZeroLocalizedReduction_of_isIso⟩
  intro s hs
  rw [Submonoid.mem_bot.mp hs, one_smul]
  infer_instance

end DerivedCategory
