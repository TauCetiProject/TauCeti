/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RationalHomotopy.PolynomialSimplex.Pullback
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The simplicial algebra of polynomial coordinates

Polynomial coordinates and vertex pullbacks form a simplicial commutative algebra.
This packages the degree-zero part of Hess, Definition 1.19; no differential is supplied here.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.PolynomialSimplex

variable (K : Type*) [CommRing K]

/-- Polynomial coordinate algebras with their contravariant simplex maps. -/
@[expose]
noncomputable def simplicialAlgebra : SimplexCategoryᵒᵖ ⥤ CommAlgCat K where
  obj n := CommAlgCat.of K (MvPolynomial (Fin n.unop.len) K)
  map f := CommAlgCat.ofHom (pullback K f.unop.toOrderHom)
  map_id n := by
    apply CommAlgCat.hom_ext
    change pullback K (id : Fin (n.unop.len + 1) → Fin (n.unop.len + 1)) = AlgHom.id K _
    exact pullback_id K
  map_comp f g := by
    apply CommAlgCat.hom_ext
    change pullback K ((f.unop.toOrderHom : _) ∘ g.unop.toOrderHom) =
      (pullback K g.unop.toOrderHom).comp (pullback K f.unop.toOrderHom)
    exact (pullback_comp K g.unop.toOrderHom f.unop.toOrderHom).symm

/-- The algebra at a simplex is its polynomial coordinate algebra. -/
theorem simplicialAlgebra_obj (n : SimplexCategoryᵒᵖ) :
    (simplicialAlgebra K).obj n = CommAlgCat.of K (MvPolynomial (Fin n.unop.len) K) := rfl

/-- The underlying map is the vertex pullback. -/
@[simp]
theorem simplicialAlgebra_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((simplicialAlgebra K).map f).hom = pullback K f.unop.toOrderHom := rfl

/-- The simplicial map has the vertex-fiber formula on barycentric coordinates. -/
@[simp]
theorem simplicialAlgebra_map_coordinate {m n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (i : Fin (m.unop.len + 1)) :
    ((simplicialAlgebra K).map f).hom (coordinate K m.unop.len i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ f.unop.toOrderHom j = i),
        coordinate K n.unop.len j :=
  pullback_coordinate K f.unop.toOrderHom i

end TauCeti.PolynomialSimplex
