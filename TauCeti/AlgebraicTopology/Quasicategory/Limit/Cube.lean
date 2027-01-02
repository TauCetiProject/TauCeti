/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Pullback squares in a cube

Let `H : Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C` be a cube in a quasicategory. If the two faces on which the
first coordinate is constant are pullback squares, and the face on which the last coordinate is `1`
is a pullback square, then the face on which the last coordinate is `0` is a pullback square
(`SSet.cube.isPullbackSquare_faceLast_zero`). Indeed the diagonal square `(i, j) ↦ H (i, j, i)` is
obtained by pasting in two ways.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet.cube

variable {C : SSet.{u}} (H : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ C)

/-- The face of a cube on which the first coordinate is `a`. -/
noncomputable def faceFirst (a : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C :=
  lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ H

/-- The face of a cube on which the last coordinate is `b`. -/
noncomputable def faceLast (b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C :=
  lift (fst _ _) (lift (snd _ _) (const (stdSimplex.const 1 b _))) ≫ H

private lemma hom_ext_cube {X : SSet.{u}} {f g : X ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1])}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (i : Fin (n.unop.len + 1)),
      (f.app n x).1.down.toOrderHom i = (g.app n x).1.down.toOrderHom i ∧
      (f.app n x).2.1.down.toOrderHom i = (g.app n x).2.1.down.toOrderHom i ∧
      (f.app n x).2.2.down.toOrderHom i = (g.app n x).2.2.down.toOrderHom i) : f = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  exacts [(h n x i).1, (h n x i).2.1, (h n x i).2.2]

/-- The rectangle with vertices `H (0, -, 0)`, `H (0, -, 1)` and `H (1, -, 1)`. -/
private noncomputable def upper : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
  lift (fst _ _ ≫ stdSimplex.σ 0) (lift (snd _ _) (fst _ _ ≫ stdSimplex.σ 1))

/-- The rectangle with vertices `H (0, -, 0)`, `H (1, -, 0)` and `H (1, -, 1)`. -/
private noncomputable def lower : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) :=
  lift (fst _ _ ≫ stdSimplex.σ 1) (lift (snd _ _) (fst _ _ ≫ stdSimplex.σ 0))

private lemma face_two_upper : rectangle.face 2 ≫ upper.{u} =
    (β_ _ _).hom ≫ lift (const (stdSimplex.const 1 0 _)) (𝟙 _) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 2).toOrderHom
      (x.1.down.toOrderHom i)) = 0
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 2).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

private lemma face_zero_upper : rectangle.face 0 ≫ upper.{u} =
    lift (fst _ _) (lift (snd _ _) (const (stdSimplex.const 1 1 _))) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 0).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 0).toOrderHom
      (x.1.down.toOrderHom i)) = 1
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

private lemma face_one_upper : rectangle.face 1 ≫ upper.{u} =
    lift (fst _ _) (lift (snd _ _) (fst _ _)) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 1).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 1).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

private lemma face_two_lower : rectangle.face 2 ≫ lower.{u} =
    lift (fst _ _) (lift (snd _ _) (const (stdSimplex.const 1 0 _))) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 2).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 2).toOrderHom
      (x.1.down.toOrderHom i)) = 0
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

private lemma face_zero_lower : rectangle.face 0 ≫ lower.{u} =
    (β_ _ _).hom ≫ lift (const (stdSimplex.const 1 1 _)) (𝟙 _) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 0).toOrderHom
      (x.1.down.toOrderHom i)) = 1
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 0).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

private lemma face_one_lower : rectangle.face 1 ≫ lower.{u} =
    lift (fst _ _) (lift (snd _ _) (fst _ _)) := by
  rw [rectangle.face_def]
  refine hom_ext_cube fun n x i ↦ ⟨?_, rfl, ?_⟩
  · change (SimplexCategory.σ (n := 1) 1).toOrderHom ((SimplexCategory.δ (n := 1) 1).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide
  · change (SimplexCategory.σ (n := 1) 0).toOrderHom ((SimplexCategory.δ (n := 1) 1).toOrderHom
      (x.1.down.toOrderHom i)) = x.1.down.toOrderHom i
    generalize x.1.down.toOrderHom i = a
    revert a
    decide

/-- **Pullback squares in a cube.** If the faces of a cube on which the first coordinate is constant
are pullback squares, and so is the face on which the last coordinate is `1`, then the face on which
the last coordinate is `0` is a pullback square. -/
theorem isPullbackSquare_faceLast_zero [Quasicategory C]
    (h : ∀ a, IsPullbackSquare (faceFirst H a)) (h' : IsPullbackSquare (faceLast H 1)) :
    IsPullbackSquare (faceLast H 0) := by
  have h₁ := rectangle.isPullbackSquare_paste_horiz_iff (upper ≫ H)
    (by rw [reassoc_of% face_zero_upper.{u}]; exact h')
  have h₂ := rectangle.isPullbackSquare_paste_horiz_iff (lower ≫ H) (by
    rw [reassoc_of% face_zero_lower.{u}]
    exact (square.isPullbackSquare_flip_iff _).2 (h 1))
  rw [reassoc_of% face_one_upper.{u}, reassoc_of% face_two_upper.{u}] at h₁
  rw [reassoc_of% face_one_lower.{u}, reassoc_of% face_two_lower.{u}] at h₂
  exact h₂.2 (h₁.1 ((square.isPullbackSquare_flip_iff _).2 (h 0)))

end SSet.cube
