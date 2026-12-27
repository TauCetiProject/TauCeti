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

* `CategoryTheory.Functor.telescopeMap_sigmaComparison` compares the two maps
  `1 − shift` for an additive functor when the source coproduct exists and the target
  has countable coproducts.
* `CategoryTheory.Functor.exists_telescopeIso` compares any two chosen distinguished
  telescope triangles for a triangulated functor preserving the coproduct of the
  stages. The isomorphism respects each structural map.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.4.4.1 and its proof, p. 154.
* Mathlib, `CategoryTheory.Pretriangulated.isoTriangleOfIso₁₂`.
-/

public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (X : ℕ ⥤ C) [HasCoproduct X.obj] [HasColimitsOfShape (Discrete ℕ) D]

/-- The coproduct comparison commutes with the telescope maps. -/
theorem telescopeMap_sigmaComparison :
    (X ⋙ F).telescopeMap ≫ sigmaComparison F X.obj =
      sigmaComparison F X.obj ≫ F.map X.telescopeMap := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ι_telescopeMap, Preadditive.sub_comp, Category.assoc]
  change Sigma.ι (fun i ↦ F.obj (X.obj i)) n ≫ sigmaComparison F X.obj -
    F.map (X.map (homOfLE (n.le_add_right 1))) ≫ Sigma.ι (fun i ↦ F.obj (X.obj i)) (n + 1) ≫
      sigmaComparison F X.obj = Sigma.ι (fun i ↦ F.obj (X.obj i)) n ≫ sigmaComparison F X.obj ≫
        F.map X.telescopeMap
  simp only [ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc]
  rw [← F.map_comp (Sigma.ι X.obj n) X.telescopeMap, ι_telescopeMap, F.map_sub, F.map_comp]

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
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
  have hF := F.map_distinguished _ h
  let c := asIso (sigmaComparison F X.obj)
  let t := isoTriangleOfIso₁₂ _ _ k hF c c (telescopeMap_sigmaComparison F X)
  have := isIso₃_of_isIso₁₂ t.hom k hF
    (show IsIso c.hom from inferInstance) (show IsIso c.hom from inferInstance)
  refine ⟨asIso t.hom.hom₃, fun n ↦ ?_⟩
  change Sigma.ι (X ⋙ F).obj n ≫ q ≫ t.hom.hom₃ = _
  have hc : q ≫ t.hom.hom₃ = sigmaComparison F X.obj ≫ F.map p := t.hom.comm₂
  rw [hc]
  change Sigma.ι (fun i ↦ F.obj (X.obj i)) n ≫ sigmaComparison F X.obj ≫ F.map p = _
  simp

end CategoryTheory.Functor

