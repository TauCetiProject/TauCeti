/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Telescope
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Comparing sequential homotopy colimits

For a triangulated functor preserving the coproduct of the stages,
`CategoryTheory.Functor.exists_telescopeIso` compares a chosen sequential homotopy
colimit with one for the image sequence. Only the coproduct of that image sequence
is required in the target. The isomorphism respects all stage maps.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.4.4.1 and its proof, p. 154.
* Mathlib, `CategoryTheory.Pretriangulated.isoTriangleOfIso₁₂`.
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) (X : ℕ ⥤ C) [HasCoproduct X.obj] [hX : HasCoproduct (X ⋙ F).obj]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]
  [PreservesColimit (Discrete.functor X.obj) F]

/-- The image of a sequential homotopy colimit is isomorphic to any chosen
homotopy colimit of the image sequence, compatibly with all stage maps. -/
theorem exists_telescopeIso {H : C} {p : ∐ X.obj ⟶ H} {δ : H ⟶ (∐ X.obj)⟦(1 : ℤ)⟧}
    {K : D} {q : ∐ (X ⋙ F).obj ⟶ K} {ε : K ⟶ (∐ (X ⋙ F).obj)⟦(1 : ℤ)⟧}
    (h : Triangle.mk X.telescopeMap p δ ∈ distTriang C)
    (k : Triangle.mk (X ⋙ F).telescopeMap q ε ∈ distTriang D) :
    ∃ e : K ≅ F.obj H, ∀ n, Sigma.ι (X ⋙ F).obj n ≫ q ≫ e.hom =
      F.map (Sigma.ι X.obj n ≫ p) := by
  let _ : HasCoproduct (fun n ↦ F.obj (X.obj n)) := hX
  have hF := F.map_distinguished _ h
  let c := asIso (sigmaComparison F X.obj)
  let t := isoTriangleOfIso₁₂ _ _ k hF c c (telescopeMap_sigmaComparison F X)
  refine ⟨Triangle.π₃.mapIso t, fun n ↦ ?_⟩
  have hc : q ≫ t.hom.hom₃ = sigmaComparison F X.obj ≫ F.map p := by
    simpa only [t, c, isoTriangleOfIso₁₂_hom_hom₂, asIso_hom, mapTriangle_obj,
      Triangle.mk] using t.hom.comm₂
  dsimp only [mapIso_hom, Triangle.π₃_map]
  rw [hc]
  dsimp only [Functor.comp]
  simp

end CategoryTheory.Functor
