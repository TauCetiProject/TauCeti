/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Composition-products of points of standard simplices

Points of the standard simplex on a type are finitely supported families of nonnegative weights with
sum `1`. Given weights `t` on `I` and, for each `i : I`, weights `r i` on `A`, their
*composition-product* `t.compProd r` is the family of weights `t i * r i a` on `I × A`: the weight
of each `i` is shared among the pairs `(i, a)` according to `r i`. It is the finitely supported
analogue of the composition-product of a measure with a Markov kernel. The same weights on the
lexicographic product of `I` and `A` are `t.lexWeights r`.

## Main declarations

* `Convexity.StdSimplex.compProd`: the composition-product.
* `Convexity.StdSimplex.weights_compProd_apply`: its weights.
* `Convexity.StdSimplex.map_compProd`, `Convexity.StdSimplex.compProd_map`: its behaviour under
  reindexing of either factor.
* `Convexity.StdSimplex.lexWeights`: the composition-product as weights on the lexicographic
  product.
-/

public noncomputable section

namespace Convexity.StdSimplex

variable {R I J A B : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- The weights `t i * r i a` on `I × A`, for weights `t` on `I` and a family `r i` of weights
on `A`. -/
def compProd (t : StdSimplex R I) (r : I → StdSimplex R A) : StdSimplex R (I × A) :=
  t.iConvexComb fun i ↦ (r i).map (Prod.mk i)

/-- The composition-product is the convex combination, with weights `t`, of the weights `r i` placed
on `{i} × A`. -/
theorem compProd_def (t : StdSimplex R I) (r : I → StdSimplex R A) :
    t.compProd r = t.iConvexComb fun i ↦ (r i).map (Prod.mk i) := (rfl)

@[simp]
theorem weights_compProd_apply (t : StdSimplex R I) (r : I → StdSimplex R A) (p : I × A) :
    (t.compProd r).weights p = t.weights p.1 * (r p.1).weights p.2 := by
  classical
  obtain ⟨i, a⟩ := p
  have hsum : (t.compProd r).weights =
      t.weights.sum fun j c ↦ c • ((r j).map (Prod.mk j)).weights := by
    simp [compProd_def, iConvexComb, Finsupp.sum_mapDomain_index, add_smul]
  rw [hsum, Finsupp.sum_apply, Finsupp.sum_eq_single i]
  · exact congrArg (t.weights i * ·)
      (weights_map_apply_of_injective (Prod.mk_right_injective i) _ a)
  · intro j _ hj
    rw [smul_apply, weights_map, Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨b, hb⟩
    exact hj (Prod.ext_iff.1 hb).1
  · simp

/-- Reindexing the first factor pulls back the family of weights on the second one. -/
theorem map_compProd (t : StdSimplex R I) (g : I → J) (r : J → StdSimplex R A) :
    (t.map g).compProd r = (t.compProd (r ∘ g)).map (Prod.map g id) := by
  simp only [compProd_def, iConvexComb_map, map_iConvexComb, Function.comp_def, map_map,
    Prod.map_apply, id_eq]

/-- Reindexing the second factor. -/
theorem compProd_map (t : StdSimplex R I) (r : I → StdSimplex R A) (g : A → B) :
    t.compProd (fun i ↦ (r i).map g) = (t.compProd r).map (Prod.map id g) := by
  simp only [compProd_def, map_iConvexComb, Function.comp_def, map_map, Prod.map_apply, id_eq]

/-- Sharing the weight of each `i` with a single pair `(i, f i)` is reindexing along the graph
of `f`. -/
@[simp]
theorem compProd_single (t : StdSimplex R I) (f : I → A) :
    t.compProd (fun i ↦ single (f i)) = t.map fun i ↦ (i, f i) := by
  simp only [compProd_def, map_single]
  rw [← iConvexComb_map t (fun i ↦ (i, f i)) single, iConvexComb_single]

/-- The weights `t i * r i a` on the lexicographic product `I ×ₗ A`, for weights `t` on `I` and a
family `r i` of weights on `A`. -/
def lexWeights (t : StdSimplex R I) (r : I → StdSimplex R A) : StdSimplex R (Lex (I × A)) :=
  (t.compProd r).map toLex

/-- The weights on the lexicographic product are the composition-product, read along `toLex`. -/
theorem lexWeights_def (t : StdSimplex R I) (r : I → StdSimplex R A) :
    t.lexWeights r = (t.compProd r).map toLex := (rfl)

@[simp]
theorem weights_lexWeights_apply (t : StdSimplex R I) (r : I → StdSimplex R A)
    (p : Lex (I × A)) :
    (t.lexWeights r).weights p = t.weights (ofLex p).1 * (r (ofLex p).1).weights (ofLex p).2 := by
  obtain ⟨p, rfl⟩ := toLex.surjective p
  rw [lexWeights_def, weights_map_apply_of_injective toLex.injective, weights_compProd_apply,
    ofLex_toLex]

/-- Reindexing the first factor pulls back the family of weights on the second one. -/
theorem map_lexWeights (t : StdSimplex R I) (g : I → J) (r : J → StdSimplex R A) :
    (t.map g).lexWeights r =
      (t.lexWeights (r ∘ g)).map fun p ↦ toLex (g (ofLex p).1, (ofLex p).2) := by
  simp only [lexWeights_def, map_compProd, map_map, Function.comp_def, Prod.map, id_eq,
    ofLex_toLex]

/-- Reindexing the second factor. -/
theorem lexWeights_map (t : StdSimplex R I) (r : I → StdSimplex R A) (g : A → B) :
    t.lexWeights (fun i ↦ (r i).map g) =
      (t.lexWeights r).map fun p ↦ toLex ((ofLex p).1, g (ofLex p).2) := by
  simp only [lexWeights_def, compProd_map, map_map, Prod.map, id_eq, ofLex_toLex]

/-- Sharing the weight of each `i` with a single pair `(i, f i)` is reindexing along the graph
of `f`. -/
@[simp]
theorem lexWeights_single (t : StdSimplex R I) (f : I → A) :
    t.lexWeights (fun i ↦ single (f i)) = t.map fun i ↦ toLex (i, f i) := by
  simp only [lexWeights_def, compProd_single, map_map]

end Convexity.StdSimplex
