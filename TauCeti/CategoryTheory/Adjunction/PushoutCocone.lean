/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Pushout squares under a left adjoint

For an adjunction `L ⊣ R`, the image under `L` of a commuting square is a pushout exactly when
compatible morphisms from the square into objects `R.obj Y` factor uniquely through its
bottom-right vertex. This is how a pushout "relative to the image of `R`" (for instance, a
completed pushout, tested only against complete objects) becomes an `IsColimit` statement.

## Main results

* `CategoryTheory.Adjunction.nonempty_isColimit_pushoutCocone_map_iff`: the characterisation.
-/

public section

namespace CategoryTheory.Adjunction

open Limits

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
  {X₀ X₁ X₂ X₃ : C} {f : X₀ ⟶ X₁} {g : X₀ ⟶ X₂} {i : X₁ ⟶ X₃} {j : X₂ ⟶ X₃}

/-- **A left adjoint's image of a commuting square is a pushout** exactly when compatible
morphisms from the square into objects in the image of the right adjoint factor uniquely through
its bottom-right vertex. -/
theorem nonempty_isColimit_pushoutCocone_map_iff (adj : L ⊣ R) (w : f ≫ i = g ≫ j) :
    Nonempty (IsColimit (PushoutCocone.mk (f := L.map f) (g := L.map g) (L.map i) (L.map j)
        (by rw [← L.map_comp, w, L.map_comp]))) ↔
      ∀ (Y : D) (a : X₁ ⟶ R.obj Y) (b : X₂ ⟶ R.obj Y), f ≫ a = g ≫ b →
        ∃! h : X₃ ⟶ R.obj Y, i ≫ h = a ∧ j ≫ h = b := by
  refine ⟨fun ⟨hc⟩ Y a b hab ↦ ?_, fun H ↦ ?_⟩
  · have hab' : L.map f ≫ (adj.homEquiv _ _).symm a = L.map g ≫ (adj.homEquiv _ _).symm b := by
      rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_left_symm, hab]
    have hl := PushoutCocone.IsColimit.inl_desc hc _ _ hab'
    have hr := PushoutCocone.IsColimit.inr_desc hc _ _ hab'
    simp only [PushoutCocone.mk_inl, PushoutCocone.mk_inr] at hl hr
    refine ⟨adj.homEquiv _ _ (PushoutCocone.IsColimit.desc hc _ _ hab'),
      ⟨?_, ?_⟩, fun k ⟨hk₁, hk₂⟩ ↦ ?_⟩
    · rw [← adj.homEquiv_naturality_left, hl, Equiv.apply_symm_apply]
    · rw [← adj.homEquiv_naturality_left, hr, Equiv.apply_symm_apply]
    rw [← (adj.homEquiv _ _).apply_symm_apply k]
    refine congrArg _ (PushoutCocone.IsColimit.hom_ext hc ?_ ?_)
    · simp only [PushoutCocone.mk_inl]
      rw [hl, ← adj.homEquiv_naturality_left_symm, hk₁]
    · simp only [PushoutCocone.mk_inr]
      rw [hr, ← adj.homEquiv_naturality_left_symm, hk₂]
  have H' (s : PushoutCocone (L.map f) (L.map g)) :=
    H s.pt (adj.homEquiv _ _ s.inl) (adj.homEquiv _ _ s.inr) (by
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, s.condition])
  refine ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ (adj.homEquiv _ _).symm (H' s).choose)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hl hr ↦ ?_)⟩
  · rw [← adj.homEquiv_naturality_left_symm, (H' s).choose_spec.1.1, Equiv.symm_apply_apply]
  · rw [← adj.homEquiv_naturality_left_symm, (H' s).choose_spec.1.2, Equiv.symm_apply_apply]
  rw [← (adj.homEquiv _ _).symm_apply_apply m]
  refine congrArg _ ((H' s).choose_spec.2 _ ⟨?_, ?_⟩)
  · rw [← adj.homEquiv_naturality_left, hl]
  · rw [← adj.homEquiv_naturality_left, hr]

end CategoryTheory.Adjunction
