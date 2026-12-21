/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic

/-!
# Points of the geometric realization of `Δ[p] ⊗ Δ[q]`

A point `SSet.toTopObjMk x w` of `|Δ[p] ⊗ Δ[q]|`, with barycentric coordinates `w` in a simplex `x`,
is determined by the distribution of `w` on the vertices `Fin (p + 1) × Fin (q + 1)`
(`SSet.prodStdSimplex.toTopObjMk_eq_of_map_eq`). Indeed every point lies in the interior of the
realization of a nondegenerate simplex, a chain of vertices which the distribution determines.

## Main results

* `SSet.prodStdSimplex.toTopObjMk_eq_of_map_eq`: points of `|Δ[p] ⊗ Δ[q]|` are determined by their
  coordinates on the vertices.

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. 65 (1957),
  357–362.
-/

public section

open CategoryTheory MonoidalCategory Simplicial Convexity

universe u

namespace SSet

namespace prodStdSimplex

variable {p q : ℕ}

/-- Every point of the realization of a simplex of `Δ[p] ⊗ Δ[q]` is the point, with nowhere
vanishing coordinates, of a simplex with injective vertex map, with the same distribution of
coordinates on the vertices. -/
private lemma exists_injective_toTopObjMk_eq {n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (r : ℕ) (y : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌) (w' : StdSimplex ℝ (Fin (r + 1))),
      Function.Injective (objEquiv y) ∧ (∀ j, w'.weights j ≠ 0) ∧
      toTopObjMk x w = toTopObjMk y w' ∧
      StdSimplex.map (objEquiv x) w = StdSimplex.map (objEquiv y) w' := by
  -- First strip zero weights via `SimplexCategory.exists_mono_stdSimplex_map_eq` to land in a face
  -- with interior weights, then factor the resulting simplex into a nondegenerate one via
  -- `SSet.exists_nonDegenerate`.
  obtain ⟨k, θ, _, w₀, hw₀, hw⟩ := SimplexCategory.exists_mono_stdSimplex_map_eq w
  rw [hw]
  obtain ⟨r, π, hπ, ⟨y, hy⟩, hxy⟩ :=
    SSet.exists_nonDegenerate (Δ[p] ⊗ Δ[q] : SSet.{u}) ((Δ[p] ⊗ Δ[q] : SSet.{u}).map θ.op x)
  refine ⟨r, y, w₀.map π.toOrderHom, (nonDegenerate_iff_injective_objEquiv y).1 hy,
    StdSimplex.weights_map_ne_zero_of_surjective
      ((SimplexCategory.epi_iff_surjective (f := π)).1 hπ) hw₀, ?_, ?_⟩
  · dsimp only at hxy
    exact (toTopObjMk_map θ x w₀).symm.trans <|
      (congrArg (toTopObjMk · w₀) hxy).trans (toTopObjMk_map π y w₀)
  · rw [StdSimplex.map_map, StdSimplex.map_map]
    refine congrArg (fun g ↦ w₀.map g) (funext fun j ↦ ?_)
    have h1 := objEquiv_map_apply x θ j
    have h2 := objEquiv_map_apply y π j
    -- `ConcreteCategory.hom` on `SimplexCategory` is `SimplexCategory.Hom.toOrderHom`.
    dsimp only [Function.comp_apply, ConcreteCategory.hom]
    rw [← h1, hxy, h2]

/-- Two points of the realizations of simplices of `Δ[p] ⊗ Δ[q]` with injective vertex maps and
nowhere vanishing coordinates agree if their coordinates have the same distribution on the
vertices. -/
private lemma toTopObjMk_eq_of_injective {r r' : ℕ} {y : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌}
    {y' : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r'⦌} {w : StdSimplex ℝ (Fin (r + 1))}
    {w' : StdSimplex ℝ (Fin (r' + 1))} (hy : Function.Injective (objEquiv y))
    (hy' : Function.Injective (objEquiv y')) (hw : ∀ j, w.weights j ≠ 0)
    (hw' : ∀ j, w'.weights j ≠ 0)
    (h : StdSimplex.map (objEquiv y) w = StdSimplex.map (objEquiv y') w') :
    toTopObjMk y w = toTopObjMk y' w' := by
  obtain rfl : r = r' := StdSimplex.eq_of_injective_map_eq_fin hy hw hy' hw' h
  have hmono {y : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌} (hy : Function.Injective (objEquiv y)) :
      StrictMono (toLex ∘ objEquiv y) :=
    (Prod.Lex.toLex_mono.comp (objEquiv y).monotone).strictMono_of_injective
      (toLex.injective.comp hy)
  have hlex : w.map (toLex ∘ objEquiv y) = w'.map (toLex ∘ objEquiv y') := by
    rw [StdSimplex.map_comp, StdSimplex.map_comp, h]
  obtain ⟨hfn, rfl⟩ := StdSimplex.eq_of_strictMono_map_eq (hmono hy) (hmono hy') hw hw' hlex
  obtain rfl : y = y' := objEquiv.injective <|
    OrderHom.ext _ _ (funext fun k ↦ toLex.injective (congrFun hfn k))
  rfl

/-- A point of the geometric realization of `Δ[p] ⊗ Δ[q]` is determined by the distribution of its
barycentric coordinates on the vertices `Fin (p + 1) × Fin (q + 1)`: the points of two simplices
agree when their coordinates push forward to the same coordinates on the vertices. -/
theorem toTopObjMk_eq_of_map_eq {n n' : ℕ} {x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌}
    {x' : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n'⦌} {w : StdSimplex ℝ (Fin (n + 1))}
    {w' : StdSimplex ℝ (Fin (n' + 1))}
    (h : StdSimplex.map (objEquiv x) w = StdSimplex.map (objEquiv x') w') :
    toTopObjMk x w = toTopObjMk x' w' := by
  obtain ⟨r, y, v, hy, hv, h₁, h₂⟩ := exists_injective_toTopObjMk_eq x w
  obtain ⟨r', y', v', hy', hv', h₁', h₂'⟩ := exists_injective_toTopObjMk_eq x' w'
  rw [h₁, h₁']
  exact toTopObjMk_eq_of_injective hy hy' hv hv' (h₂.symm.trans (h.trans h₂'))

end prodStdSimplex

end SSet
