/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Cancelling pullback faces of a cube

A cube is the union of two triangular prisms sharing their diagonal square.
When the two far faces are pullbacks, each of the two near faces is Cartesian
exactly when the diagonal square is. Applied to a Cartesian natural transformation
this transfers preservation of pullbacks from one functor to the other.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {C A : SSet.{u}} [Quasicategory C]

namespace cube

variable (p : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)

/-- The face on which the first coordinate is fixed. -/
noncomputable def faceFst (i : Fin 2) : Δ[1] ⊗ Δ[1] ⟶ C :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ▷ Δ[1] ≫ p

/-- The face on which the second coordinate is fixed. -/
noncomputable def faceSnd (i : Fin 2) : Δ[1] ⊗ Δ[1] ⟶ C :=
  lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ p

open prodStdSimplex₁ rectangle in
/-- In a coherent cube with both far faces Cartesian, the two near faces are
Cartesian simultaneously. -/
theorem isPullbackSquare_face_iff
    (h₁ : IsPullbackSquare (faceFst p 1)) (h₂ : IsPullbackSquare (faceSnd p 1)) :
    IsPullbackSquare (faceFst p 0) ↔ IsPullbackSquare (faceSnd p 0) := by
  have h (i : Fin 2) (j : Fin 3) :
      face j ≫ ι i ▷ Δ[1] ≫ p = (stdSimplex.δ j ≫ ι i) ▷ Δ[1] ≫ p := by
    rw [face_def, tensorHom_id, comp_whiskerRight, Category.assoc]
  have e (i : Fin 2) : stdSimplex.σ 0 ≫ stdSimplex.δ i.rev =
      const (stdSimplex.obj₀Equiv.symm i) := by
    rw [stdSimplex.obj₀Equiv_symm_apply, ← stdSimplex.const_const_eq_δ_rev, comp_const]
  have H₁ : IsPullbackSquare (face 0 ≫ ι 1 ▷ Δ[1] ≫ p) := by
    rw [h, δ_zero_ι_one_eq_lift, show (0 : Fin 2) = (1 : Fin 2).rev from rfl, e]
    exact h₁
  have H₂ : IsPullbackSquare (face 0 ≫ ι 0 ▷ Δ[1] ≫ p) := by
    rw [h, δ_zero_ι_zero_eq_lift, show (0 : Fin 2) = (1 : Fin 2).rev from rfl, e]
    exact h₂
  have H := (isPullbackSquare_paste_horiz_iff _ H₂).trans
    (by rw [h, δ_one_ι_zero, ← h]; exact (isPullbackSquare_paste_horiz_iff _ H₁).symm :
      _ ↔ IsPullbackSquare (face 2 ≫ ι 1 ▷ Δ[1] ≫ p))
  rw [h, h, δ_two_ι_zero_eq_lift, δ_two_ι_one_eq_lift,
    show (1 : Fin 2) = (0 : Fin 2).rev from rfl, e] at H
  exact H

end cube

namespace Homotopy

variable {F G : A ⟶ C}

/-- A natural transformation is Cartesian if every naturality square is a pullback. -/
def IsCartesian (H : Homotopy F G) : Prop :=
  ∀ e : Δ[1] ⟶ A, IsPullbackSquare (e ▷ Δ[1] ≫ H.h)

/-- If `F ⟶ G` is Cartesian, then any square sent to a pullback by `G` is also
sent to a pullback by `F`. -/
lemma IsCartesian.isPullbackSquare {H : Homotopy F G} (h : H.IsCartesian)
    {s : Δ[1] ⊗ Δ[1] ⟶ A} (hs : IsPullbackSquare (s ≫ G)) : IsPullbackSquare (s ≫ F) := by
  let p : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := lift
    (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ s) (fst _ _ ≫ snd _ _) ≫ H.h
  have hf (i : Fin 2) : IsPullbackSquare (cube.faceFst p i) := by
    let e : Δ[1] ⟶ A := lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ s
    exact (square.isPullbackSquare_flip_iff _).mpr (h e)
  have e₀ : cube.faceSnd p 0 = (β_ _ _).hom ≫ s ≫ F := by
    rw [← H.h₀]
    rfl
  have e₁ : cube.faceSnd p 1 = (β_ _ _).hom ≫ s ≫ G := by
    rw [← H.h₁]
    rfl
  have h₁ : IsPullbackSquare (cube.faceSnd p 1) := by
    rw [e₁, square.isPullbackSquare_flip_iff]
    exact hs
  have h₀ := (cube.isPullbackSquare_face_iff p (hf 1) h₁).mp (hf 0)
  rwa [e₀, square.isPullbackSquare_flip_iff] at h₀

end Homotopy

end SSet
