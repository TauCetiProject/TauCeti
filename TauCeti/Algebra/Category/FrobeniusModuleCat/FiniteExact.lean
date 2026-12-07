/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Exact sequences of finite linearized Frobenius modules

When scalar extension along the endomorphism preserves finite limits, finite projective
linearized modules inherit an exact structure from all linearized modules. Its conflations
are the horizontal sequences whose underlying module sequences are short exact. These
underlying sequences split because their right-hand terms are projective.

Over a Noetherian ring, finitely generated linearized modules also inherit the abelian
structure, with kernels and cokernels computed on the underlying modules. In particular
an automorphism `e` of a field gives an abelian category `(isFG e.toRingHom).FullSubcategory`
of finite-dimensional difference modules. Finite generation is closed under extensions in the
ambient category, so an extension with finite-dimensional end terms has a finite-dimensional
middle term.

We use Mathlib's `ObjectProperty` abelian subcategory construction and the induced
`ExactStructure.fullSubcategory` construction.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FrobeniusModuleCat

universe u

variable {R : Type u} [CommRing R] (σ : R →+* R)

noncomputable section

/-- Finitely generated linearized modules contain the zero object. -/
instance : (isFG σ).ContainsZero := by
  rw [isFG_eq_inverseImage]
  infer_instance

/-- Finitely generated linearized modules are closed under quotients. -/
instance : (isFG σ).IsClosedUnderQuotients := by
  rw [isFG_eq_inverseImage]
  infer_instance

/-- Finitely generated linearized modules are closed under finite products. -/
instance : (isFG σ).IsClosedUnderFiniteProducts := by
  rw [isFG_eq_inverseImage]
  infer_instance

/-- The forgetful functor on finitely generated linearized modules preserves finite colimits. -/
instance : PreservesFiniteColimits (forgetFG σ) :=
  have : PreservesFiniteColimits (forgetFG σ ⋙ (ModuleCat.isFG R).ι) :=
    inferInstanceAs (PreservesFiniteColimits ((isFG σ).ι ⋙ forget σ))
  preservesFiniteColimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

/-- Finite projective linearized modules contain the zero object. -/
instance : (isFiniteProjective σ).ContainsZero := by
  rw [isFiniteProjective_eq_inverseImage]
  infer_instance

/-- Binary products of finite projective linearized modules have finite projective underlying
modules. -/
instance : (isFiniteProjective σ).IsClosedUnderBinaryProducts := by
  rw [isFiniteProjective_eq_inverseImage, ObjectProperty.IsClosedUnderBinaryProducts]
  infer_instance

variable [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)]

/-- Finite generation of the underlying module is closed under extensions. -/
instance : (isFG σ).IsClosedUnderExtensions := by
  rw [isFG_eq_inverseImage]
  infer_instance

/-- Over a Noetherian ring, subobjects of finitely generated linearized modules are finitely
generated. -/
instance [IsNoetherianRing R] : (isFG σ).IsClosedUnderSubobjects := by
  rw [isFG_eq_inverseImage]
  infer_instance

/-- The forgetful functor on finitely generated linearized modules over a Noetherian ring
preserves finite limits. -/
instance [IsNoetherianRing R] : PreservesFiniteLimits (forgetFG σ) :=
  have : PreservesFiniteLimits (forgetFG σ ⋙ (ModuleCat.isFG R).ι) :=
    inferInstanceAs (PreservesFiniteLimits ((isFG σ).ι ⋙ forget σ))
  preservesFiniteLimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

/-- Finite projectivity of the underlying module is closed under extensions. -/
instance : (isFiniteProjective σ).IsClosedUnderExtensions := by
  rw [isFiniteProjective_eq_inverseImage]
  have : (finiteProjectiveModules R).IsClosedUnderExtensions :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mp
      (ExactStructure.isExtensionClosed_of_le_isProjective
        (finiteProjectiveModules_le_isProjective R))
  infer_instance

/-- The exact structure on finite projective linearized modules induced from the abelian
category of all linearized modules. -/
def finiteProjectiveExactStructure : ExactStructure (isFiniteProjective σ).FullSubcategory :=
  (ExactStructure.abelian (FrobeniusModuleCat σ)).fullSubcategory _
    ((ExactStructure.isExtensionClosed_abelian_iff _).mpr inferInstance)

/-- A horizontal sequence of finite projective linearized modules is a conflation precisely
when its sequence of underlying modules is short exact. -/
@[simp]
theorem finiteProjectiveExactStructure_conflation_iff
    (S : ShortComplex (isFiniteProjective σ).FullSubcategory) :
    (finiteProjectiveExactStructure σ).Conflation S ↔
      (S.map ((isFiniteProjective σ).ι ⋙ forget σ)).ShortExact := by
  rw [finiteProjectiveExactStructure, ExactStructure.fullSubcategory_conflation_iff,
    ExactStructure.abelian_conflation, ShortComplex.map_comp]
  exact (ShortExact.shortExact_map_iff (forget σ)).symm

/-- A horizontal sequence of finite projective linearized modules is a conflation precisely
when its underlying module sequence admits a splitting. -/
theorem finiteProjectiveExactStructure_conflation_iff_nonempty_splitting
    (S : ShortComplex (isFiniteProjective σ).FullSubcategory) :
    (finiteProjectiveExactStructure σ).Conflation S ↔
      Nonempty (S.map ((isFiniteProjective σ).ι ⋙ forget σ)).Splitting := by
  rw [finiteProjectiveExactStructure_conflation_iff]
  have : Module.Projective R ((S.map ((isFiniteProjective σ).ι ⋙ forget σ)).X₃) :=
    (isFiniteProjective_iff.mp S.X₃.property).2
  exact ⟨fun h ↦ ⟨h.splittingOfProjective⟩, fun ⟨s⟩ ↦ s.shortExact⟩

end

end TauCeti.FrobeniusModuleCat
