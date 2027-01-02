/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.Derived.Basic
public import TauCeti.CategoryTheory.DG.Functor.Zero
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# Zero objects in the derived category of right DG modules

Derived evaluations jointly detect zero objects, as do their cohomology functors in all degrees.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped ZeroObject

namespace TauCeti

universe v w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

namespace DGModule

namespace DerivedCategory

instance : HasZeroObject (DerivedCategory R C) :=
  (Localization.isZero_obj (Q R C) (quasiIso R C) (isZero_zero _)).hasZeroObject

section Evaluation

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- A derived right DG module is zero precisely when all its derived evaluations are zero. -/
theorem isZero_iff_forall_isZero_evaluation_obj (M : DerivedCategory R C) :
    IsZero M ↔ ∀ X : C, IsZero ((evaluation R X).obj M) := by
  obtain ⟨N, rfl⟩ := exists_Q_obj_of_eq R M
  let f : DGHomotopyCategory.of R N ⟶ (0 : HomotopyCategory R C) := 0
  have hz := Localization.isZero_obj (Q R C) (quasiIso R C) (isZero_zero _)
  have he (X : C) : IsZero ((evaluation R X).obj ((Q R C).obj 0)) := by
    rw [← Functor.comp_obj, Q_comp_evaluation]
    exact (DGFunctor.homotopyEvaluation R (op X) ⋙ _root_.DerivedCategory.Qh).map_isZero
      (isZero_zero _)
  refine ⟨fun h X ↦ ?_, fun h ↦ ?_⟩
  · exact (he X).of_iso ((evaluation R X).mapIso (h.iso hz))
  · have hi : IsIso ((Q R C).map f) := by
      rw [isIso_Q_map_iff_mem_quasiIso, mem_quasiIso_iff]
      intro X
      apply (_root_.DerivedCategory.isIso_Qh_map_iff _).1
      exact (NatIso.isIso_map_iff (eqToIso (Q_comp_evaluation R X)) f).1
        ((h X).isIso (he X) _)
    exact hz.of_iso (asIso ((Q R C).map f))

/-- The cohomology of evaluations in all degrees detects zero objects. -/
theorem isZero_iff_forall_isZero_evaluation_homology (M : DerivedCategory R C) :
    IsZero M ↔ ∀ (X : C) (n : ℤ), IsZero
      ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        ((evaluation R X).obj M)) := by
  simp only [isZero_iff_forall_isZero_evaluation_obj R M,
    _root_.DerivedCategory.isZero_iff_forall_isZero_homologyFunctor_obj]

end Evaluation

end DerivedCategory

end DGModule

end TauCeti
