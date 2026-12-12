/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Prod
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite

/-!
# Classifying spaces of products: the cylinder and the square

The cylinder `B(C × [1]) ≃ₜ BC × I` on the classifying space of a category `C`, for the arrow
category `[1] = Fin 2`, sends the objects `(X, 0)` and `(X, 1)` of `C × [1]` to the two ends of the
segment over the vertex of `X` (`TauCeti.Examples.prodFinTwoHomeomorph_vertex_zero`,
`TauCeti.Examples.prodFinTwoHomeomorph_vertex_one`).

For `C = [1]` the cylinder is the square `B([1] × [1]) ≃ₜ I × I`
(`TauCeti.Examples.finTwoProdFinTwoHomeomorph`), with the four objects of `[1] × [1]` at the four
corners (`TauCeti.Examples.finTwoProdFinTwoHomeomorph_vertex`). More generally, the classifying
space of `[m] × [n]` is the product `Δ^m × Δ^n` of two topological simplices
(`TauCeti.Examples.finProdFinHomeomorph`), with the object `(i, j)` at the pair of vertices
`(i, j)` (`TauCeti.Examples.finProdFinHomeomorph_vertex`). For `m, n ≥ 1` the poset `[m] × [n]` is
not a linear order, and `Δ^m × Δ^n` is not a simplex.

No finiteness is needed for the comparison map `B(C × D) → BC × BD` to be a bijection: it is one
for the poset `ℕ`, whose nerve has nondegenerate simplices in every dimension
(`TauCeti.Examples.prodMap_nat_bijective`).
-/

public section

open CategoryTheory Convexity TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace
  unitInterval

universe v u

namespace TauCeti.Examples

variable {C : Type u} [Category.{v} C]

/-- The cylinder `B(C × [1]) ≃ₜ BC × I` sends the object `(X, 0)` to the bottom end of the segment
over the vertex of `X`. -/
theorem prodFinTwoHomeomorph_vertex_zero (X : C) :
    prodFinTwoHomeomorph C (vertex (X, (0 : Fin 2))) = (vertex X, 0) := by
  simp

/-- The cylinder `B(C × [1]) ≃ₜ BC × I` sends the object `(X, 1)` to the top end of the segment
over the vertex of `X`. -/
theorem prodFinTwoHomeomorph_vertex_one (X : C) :
    prodFinTwoHomeomorph C (vertex (X, (1 : Fin 2))) = (vertex X, 1) := by
  simp

/-- The square: the classifying space of `[1] × [1]` is homeomorphic to `I × I`. -/
noncomputable def finTwoProdFinTwoHomeomorph : classifyingSpace (Fin 2 × Fin 2) ≃ₜ I × I :=
  (prodFinTwoHomeomorph (Fin 2)).trans (finTwoHomeomorphI.prodCongr (Homeomorph.refl I))

/-- The object `(i, j)` of `[1] × [1]` sits at the corner `(i, j)` of the square. -/
theorem finTwoProdFinTwoHomeomorph_vertex (i j : Fin 2) :
    finTwoProdFinTwoHomeomorph (vertex (i, j)) =
      (finTwoHomeomorphI (vertex i), finTwoHomeomorphI (vertex j)) := by
  simp [finTwoProdFinTwoHomeomorph]

-- The object `(1, 0)` sits at the corner `(1, 0)` of the square.
example : finTwoProdFinTwoHomeomorph (vertex ((1 : Fin 2), (0 : Fin 2))) = (1, 0) := by
  simp [finTwoProdFinTwoHomeomorph]

/-- The prism: the classifying space of `[m] × [n]` is homeomorphic to the product `Δ^m × Δ^n` of
the topological simplices. -/
noncomputable def finProdFinHomeomorph (m n : ℕ) :
    classifyingSpace (Fin (m + 1) × Fin (n + 1)) ≃ₜ
      StdSimplex ℝ (Fin (m + 1)) × StdSimplex ℝ (Fin (n + 1)) :=
  (isHomeomorph_prodMap_of_finite _ _ (.inl inferInstance)).homeomorph.trans
    ((preorderHomeomorphStdSimplex (OrderIso.refl _)).prodCongr
      (preorderHomeomorphStdSimplex (OrderIso.refl _)))

/-- The object `(i, j)` of `[m] × [n]` sits at the pair of vertices `(i, j)` of `Δ^m × Δ^n`. -/
theorem finProdFinHomeomorph_vertex {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    finProdFinHomeomorph m n (vertex (i, j)) = (StdSimplex.single i, StdSimplex.single j) := by
  simp [finProdFinHomeomorph]

/-- The comparison map `B(ℕ × ℕ) → Bℕ × Bℕ` is a bijection, although neither nerve is finite. -/
theorem prodMap_nat_bijective : Function.Bijective (prodMap ℕ ℕ) :=
  prodMap_bijective ℕ ℕ

-- The cylinder also applies to large categories such as `Type u`, whose objects and morphisms
-- live in universes different from those of `[1]`.
example : Nonempty (classifyingSpace (Type u × Fin 2) ≃ₜ classifyingSpace (Type u) × I) :=
  ⟨prodFinTwoHomeomorph (Type u)⟩

end TauCeti.Examples
