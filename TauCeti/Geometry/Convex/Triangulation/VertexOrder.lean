/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Weights
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordering the vertices of a refinement along the canonical cells

The canonical triangulation of the dilate `N • conv {v 0, …, v k}` of an ordered simplex consists of
the images of the staircase cells (`TauCeti.TopologicalCombinatorics.kuhnCells`) under
`x ↦ ∑ j, x j • v j`. Consecutive vertices of a cell differ by the steps `v j - v (j + 1)`, each
taken once. To repeat a construction that depends on an order of the vertices, such as the canonical
refinement of a triangulation, on a triangulation containing canonical cells, one needs a single
order of all its vertices that is compatible with the staircases of all these cells.

For a simplicial complex `K` whose vertices are among the points `w 0, …, w (n - 1)`, take the
function on the dilate `N • |K|` that is linear in the barycentric weights and has the value `i` in
the direction of `w i`. It strictly decreases along every staircase, so sorting by its values gives
such an order.

## Main statements

* `Geometry.SimplicialComplex.exists_range_eq_forall_kuhnVertex_lt`: a list of a finite set of
  points in which the vertices of every canonical cell appear in the reverse order of the staircase.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, proof of
  Theorem 4.19 and Lemma 4.24.
-/

public section

open Finset TauCeti.TopologicalCombinatorics

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- A combination of points `g (e j)` is the combination of the points `g i` whose weight at `i` is
the sum of the weights at the `j` with `e j = i`. -/
private theorem sum_sum_fiber_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : κ → ι) (z : κ → 𝕜) (g : ι → E) :
    ∑ i, (∑ j with e j = i, z j) • g i = ∑ j, z j • g (e j) := by
  rw [← sum_fiberwise univ e fun j ↦ z j • g (e j)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_smul]
  exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]

/-- **Listing the vertices of a refinement along the canonical cells.** Let `w 0, …, w (n - 1)` be
distinct points, and let `A` be a finite set of points, for instance the vertices of a refinement of
the dilate `N • K`. There is a list `u` of the points of `A`, without repetition, with the following
property. Let `w (e 0), …, w (e k)`, for increasing `e`, be points of a face of `K`. In every
canonical cell of the `N`-th dilate of their convex hull, the vertices that lie in `A` appear in `u`
in the reverse order of the staircase. -/
theorem exists_range_eq_forall_kuhnVertex_lt (K : SimplicialComplex 𝕜 E) {n : ℕ} {w : Fin n → E}
    (hw : w.Injective) (N : ℕ) {A : Set E} (hA : A.Finite) :
    ∃ (m : ℕ) (u : Fin m → E), u.Injective ∧ Set.range u = A ∧
      ∀ s ∈ K.faces, ∀ (k : ℕ) (e : Fin (k + 1) → Fin n), StrictMono e → (∀ j, w (e j) ∈ s) →
        ∀ c ∈ kuhnCells k N, ∀ t t' : Fin (k + 1), t < t' → ∀ a b : Fin m,
          u a = ∑ j, kuhnVertex c.1 c.2 t j • w (e j) →
          u b = ∑ j, kuhnVertex c.1 c.2 t' j • w (e j) → b < a := by
  classical
  -- Sort `A` by the function that is linear in the weights and takes the value `i` at `w i`.
  let φ (x : Fin n → 𝕜) : E := ∑ i, x i • w i
  let ψ (x : Fin n → 𝕜) : 𝕜 := ∑ i, x i • ((i : ℕ) : 𝕜)
  let ω : E → 𝕜 := ψ ∘ Function.invFunOn φ (K.barycentricWeights w N)
  have hω {x : Fin n → 𝕜} (hx : x ∈ K.barycentricWeights w N) : ω (φ x) = ψ x :=
    congrArg ψ ((K.injOn_sum_smul_barycentricWeights hw N).leftInvOn_invFunOn hx)
  have := hA.fintype
  let u₀ : Fin (Fintype.card A) → E := fun a ↦ (Fintype.equivFin A).symm a
  have hu₀ : u₀.Injective := Subtype.val_injective.comp (Fintype.equivFin A).symm.injective
  refine ⟨_, u₀ ∘ Tuple.sort (ω ∘ u₀), hu₀.comp (Equiv.injective _), ?_, ?_⟩
  · rw [(Tuple.sort (ω ∘ u₀)).surjective.range_comp]
    exact ((Fintype.equivFin A).symm.surjective.range_comp _).trans Subtype.range_coe
  intro s hs k e he hes c hc t t' htt' a b ha hb
  have hωt (t : Fin (k + 1)) : ω (∑ j, kuhnVertex c.1 c.2 t j • w (e j)) =
      ∑ j, kuhnVertex c.1 c.2 t j • ((e j : ℕ) : 𝕜) := by
    obtain ⟨hnonneg, hsum⟩ := mem_simplexGrid.1 (mem_kuhnCells_iff_forall_mem.1 hc t)
    -- The weights of the point with respect to the whole family `w`.
    let x (i : Fin n) : 𝕜 := ∑ j with e j = i, (kuhnVertex c.1 c.2 t j : 𝕜)
    have hmem : x ∈ K.barycentricWeights w N := by
      refine mem_barycentricWeights.2 ⟨fun i ↦ sum_nonneg fun j _ ↦ Int.cast_nonneg (hnonneg j),
        ?_, s, hs, fun i hi ↦ ?_⟩
      · rw [sum_fiberwise]
        exact_mod_cast hsum
      · obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero hi
        exact (mem_filter.1 hj).2 ▸ hes j
    simpa only [φ, ψ, x, sum_sum_fiber_smul, Int.cast_smul_eq_zsmul] using hω hmem
  have hlt := strictAnti_sum_kuhnVertex_smul (p := fun j ↦ ((e j : ℕ) : 𝕜))
    (fun i j hij ↦ Nat.cast_lt.2 (he hij)) c.1 c.2 htt'
  simp only [← hωt, ← ha, ← hb] at hlt
  exact (Tuple.monotone_sort (ω ∘ u₀)).reflect_lt hlt

end Geometry.SimplicialComplex
