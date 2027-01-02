/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Edges

/-!
# The canonical triangle of a restricted edge

Every edge of the restricted diagonal is the long side of a canonical triangle.
The short sides come from the ordinary diagonal: they are obtained by repeating
the horizontal and vertical edges of the corresponding pair.
-/

open CategoryTheory Opposite Simplicial CategoryTheory.Prod SimplexCategory

universe u

namespace TauCeti.restrictedDiagonal

open compactificationBisimplex

private def chain : Fin 3 →o {x : Fin 2 × Fin 2 // x.1 ≤ x.2} where
  toFun i := ⟨((σ (n := 1) 0).toOrderHom i, (σ (n := 1) 1).toOrderHom i), by
    fin_cases i <;> decide⟩
  monotone' _ _ h := ⟨(σ 0).toOrderHom.monotone h, (σ 1).toOrderHom.monotone h⟩

private def triangleMap :
    compactificationBisimplex.{u}.obj ⦋2⦌ ⟶ compactificationBisimplex.obj ⦋1⦌ :=
  (homEquiv 2 1).symm chain

private lemma triangleMap_app {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj ⦋2⦌).obj pq) :
    (objEquiv (triangleMap.app pq x)).val =
      ((objEquiv x).val.1 ≫ σ 0, (objEquiv x).val.2 ≫ σ 1) :=
  objEquiv_homEquiv_symm_app_coe chain x

variable {X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u}
  (e : compactificationBisimplex.obj ⦋1⦌ ⟶ X)

/-- The two-simplex represented by the chain `(0,0) ≤ (0,1) ≤ (1,1)` in `Cpt₁`. -/
public def triangle : (restrictedDiagonal X) _⦋2⦌ := triangleMap ≫ e

/-- The long side of the canonical triangle recovers the given edge. -/
@[simp]
public lemma δ_one_triangle : (restrictedDiagonal X).δ 1 (triangle e) = e := by
  change compactificationBisimplex.map (δ 1) ≫ triangleMap ≫ e = e
  have h : compactificationBisimplex.{u}.map (δ 1) ≫ triangleMap = 𝟙 _ := by
    ext pq x
    apply objEquiv.injective
    apply Subtype.ext
    rw [NatTrans.comp_app, TypeCat.Fun.toFun_apply, types_comp_apply,
      triangleMap_app, objEquiv_map_app_coe]
    have h₀ : (δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 0 = 𝟙 _ := δ_comp_σ_succ' rfl
    have h₁ : (δ 1 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 1 = 𝟙 _ := δ_comp_σ_self' rfl
    simp [h₀, h₁]
  rw [← Category.assoc, h, Category.id_comp]

/-- The first edge is the restriction of the square obtained by repeating the top row. -/
public lemma δ_two_triangle :
    (restrictedDiagonal X).δ 2 (triangle e) =
      (restrictedDiagonalMap X).app (op ⦋1⦌) ((bisimplexHomEquiv X ⦋1⦌).symm
        (X.map ((σ 0).op ×ₘ 𝟙 _) (edgeEquiv X e).val.1)) := by
  rw [edgeEquiv_apply_coe X e, restrictedDiagonalMap_app_apply]
  change compactificationBisimplex.map (δ 2) ≫ triangleMap ≫ e = _
  ext pq x
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, types_comp_apply,
    bisimplexHomEquiv_symm_apply_app,
    bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]
  rw [← Functor.map_comp_apply]
  refine Eq.trans ?_ (e.naturality_apply (((σ 0).op ×ₘ 𝟙 (op ⦋1⦌)) ≫
    ((objEquiv x).val.1.op ×ₘ (objEquiv x).val.2.op)) (piece 1 0))
  apply congrArg (e.app _)
  apply objEquiv.injective
  apply Subtype.ext
  rw [triangleMap_app, objEquiv_map_app_coe, objEquiv_map_coe, piece_zero]
  have h₀ : (δ 2 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 0 = σ 0 ≫ δ 1 :=
    δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := 0) (by decide)
  have h₁ : (δ 2 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 1 = 𝟙 _ := δ_comp_σ_succ' rfl
  simp [h₀, h₁]

/-- The second edge is the restriction of the square obtained by repeating the right column. -/
public lemma δ_zero_triangle :
    (restrictedDiagonal X).δ 0 (triangle e) =
      (restrictedDiagonalMap X).app (op ⦋1⦌) ((bisimplexHomEquiv X ⦋1⦌).symm
        (X.map (𝟙 _ ×ₘ (σ 0).op) (edgeEquiv X e).val.2)) := by
  rw [edgeEquiv_apply_coe X e, restrictedDiagonalMap_app_apply]
  change compactificationBisimplex.map (δ 0) ≫ triangleMap ≫ e = _
  ext pq x
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, types_comp_apply,
    bisimplexHomEquiv_symm_apply_app,
    bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]
  rw [← Functor.map_comp_apply]
  refine Eq.trans ?_ (e.naturality_apply ((𝟙 (op ⦋1⦌) ×ₘ (σ 0).op) ≫
    ((objEquiv x).val.1.op ×ₘ (objEquiv x).val.2.op)) (piece 1 1))
  apply congrArg (e.app _)
  apply objEquiv.injective
  apply Subtype.ext
  rw [triangleMap_app, objEquiv_map_app_coe, objEquiv_map_coe, piece_one]
  have h₀ : (δ 0 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 0 = 𝟙 _ := δ_comp_σ_self' rfl
  have h₁ : (δ 0 : ⦋1⦌ ⟶ ⦋2⦌) ≫ σ 1 = σ 0 ≫ δ 0 :=
    δ_comp_σ_of_le (i := (0 : Fin 2)) (j := 0) (by decide)
  simp [h₀, h₁]

end TauCeti.restrictedDiagonal
