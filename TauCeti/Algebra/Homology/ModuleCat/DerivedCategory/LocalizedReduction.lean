/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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

universe w u

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {M N : DerivedCategory (ModuleCat.{u} A)} {S : Submonoid A} {a : A}

private noncomputable abbrev localize (S : Submonoid A) : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  ModuleCat.localizedModuleFunctor S ⋙
    ModuleCat.restrictScalars (algebraMap A (Localization S))

/-- The derived reduction of `M` modulo `a` vanishes after localization at `S`,
meaning that multiplication by `a` becomes invertible. -/
def HasZeroLocalizedReduction (M : DerivedCategory (ModuleCat.{u} A)) (S : Submonoid A)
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

omit [HasDerivedCategory (ModuleCat.{u} A)] in
private theorem isZero_localize_obj_iff (N : ModuleCat.{u} A) :
    IsZero ((localize S).obj N) ↔ Subsingleton (LocalizedModule S N) := by
  -- Restriction of scalars leaves the carrier unchanged.
  rw [← ModuleCat.isZero_localizedModuleFunctor_obj_iff, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  rfl

/-- The test can be computed on the cohomology of any distinguished cone of `a`. -/
theorem hasZeroLocalizedReduction_iff {Z : DerivedCategory (ModuleCat.{u} A)}
    {g : M ⟶ Z} {k : Z ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (a • 𝟙 M) g k ∈ distTriang _) :
    HasZeroLocalizedReduction M S a ↔ ∀ i : ℤ, Subsingleton
      (LocalizedModule S ((homologyFunctor (ModuleCat.{u} A) i).obj Z)) := by
  let F := localize S
  have ht := F.mapDerivedCategory.map_distinguished _ hT
  refine (Triangle.isZero₃_iff_isIso₁ _ ht).symm.trans ?_
  simp only [Functor.mapTriangle_obj, Triangle.mk_obj₃]
  have e (i : ℤ) := (F.mapDerivedCategoryCompHomologyFunctorIso i).app Z
  constructor
  · intro h i
    have hz := ((homologyFunctor _ i).map_isZero h).of_iso (e i).symm
    exact (isZero_localize_obj_iff _).mp hz
  · intro h
    refine isZero_of_isZero_homology fun i ↦ IsZero.of_iso ?_ (e i)
    exact (isZero_localize_obj_iff _).mpr (h i)

/-- The test is invariant under isomorphism of the object being reduced. -/
theorem hasZeroLocalizedReduction_iff_of_iso (e : M ≅ N) :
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

/-- Vanishing on the first two terms of a distinguished triangle implies it on the third. -/
theorem hasZeroLocalizedReduction_of_distTriang₃
    (T : Triangle (DerivedCategory (ModuleCat.{u} A))) (hT : T ∈ distTriang _)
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
  let F := homologyFunctor (ModuleCat.{u} A) i
  have := F.isIso_smul_id_obj s Z
  apply (ModuleCat.mono_iff_injective (s • 𝟙 (F.obj Z))).mp inferInstance
  -- Applying the scalar multiple of the identity in ModuleCat gives scalar multiplication.
  simpa [F] using hx

end DerivedCategory
