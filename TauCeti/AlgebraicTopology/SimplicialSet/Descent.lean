/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Types.Epimorphisms

/-!
# Descent of simplicial fibrations along epimorphisms

Any map from a standard simplex lifts along a degreewise surjection. Thus lifting
against maps into a simplex can be tested after such a base change. This applies
both to horn inclusions and to boundary inclusions.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace SSet

variable {E X B Y : SSet.{u}} {q : E ⟶ X} {π : E ⟶ B} {p : X ⟶ Y} {r : B ⟶ Y}
  (sq : IsPullback q π p r) [Epi p]

include sq

/-- A lifting property against a map into a simplex can be tested after pullback
along a degreewise surjection. -/
theorem hasLiftingProperty_iff_of_isPullback_of_epi {A : SSet.{u}} {n : ℕ} (i : A ⟶ Δ[n]) :
    HasLiftingProperty i q ↔ HasLiftingProperty i r := by
  refine ⟨fun h ↦ ?_, fun _ ↦ sq.flip.hasLiftingProperty _⟩
  refine ⟨fun {a b} comm ↦ ?_⟩
  obtain ⟨x, hx⟩ := (epi_iff_surjective (p.app _)).mp inferInstance (yonedaEquiv b)
  let s : Δ[n] ⟶ X := yonedaEquiv.symm x
  have hs : s ≫ p = b := by
    unfold s
    rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
  have w : (i ≫ s) ≫ p = a ≫ r := by rw [Category.assoc, hs, comm.w]
  have lifted : CommSq (sq.lift _ _ w) i q s := ⟨sq.lift_fst _ _ _⟩
  exact ⟨⟨{ l := lifted.lift ≫ π
            fac_left := by rw [← Category.assoc, lifted.fac_left, IsPullback.lift_snd]
            fac_right := by rw [Category.assoc, ← sq.w, ← Category.assoc, lifted.fac_right, hs]
          }⟩⟩

/-- Kan fibrations descend along degreewise surjections. -/
theorem fibration_iff_of_isPullback_of_epi : Fibration q ↔ Fibration r := by
  rw [modelCategoryQuillen.fibration_iff, modelCategoryQuillen.fibration_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ modelCategoryQuillen.J.rlp.of_isPullback sq.flip h⟩
  intro A B' i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  exact (hasLiftingProperty_iff_of_isPullback_of_epi sq Λ[n + 1, j].ι).mp
    (h _ (modelCategoryQuillen.horn_ι_mem_J _ _))

/-- Trivial fibrations descend along degreewise surjections. -/
theorem rlp_monomorphisms_iff_of_isPullback_of_epi :
    (monomorphisms SSet).rlp q ↔ (monomorphisms SSet).rlp r := by
  rw [rlp_monomorphisms]
  refine ⟨fun h ↦ ?_, fun h ↦ modelCategoryQuillen.I.rlp.of_isPullback sq.flip h⟩
  rintro _ _ _ ⟨n⟩
  exact (hasLiftingProperty_iff_of_isPullback_of_epi sq ∂Δ[n].ι).mp
    (h _ (modelCategoryQuillen.boundary_ι_mem_I _))

end SSet
