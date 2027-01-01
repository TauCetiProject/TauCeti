/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Weights
public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import TauCeti.Data.Fintype.Sort
import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Ordering the vertices of a refinement along the canonical cells

For `0 < N`, the canonical triangulation of the dilate `N • conv {v 0, …, v k}` of an ordered
simplex consists of the images of the staircase cells (`TauCeti.TopologicalCombinatorics.kuhnCells`)
under `x ↦ ∑ j, x j • v j`. Consecutive vertices of a cell differ by the steps `v j - v (j + 1)`,
each taken once. To repeat a construction that depends on an order of the vertices, such as the
canonical refinement of a triangulation, on a triangulation containing canonical cells, one needs a
single order of all its vertices that is compatible with the staircases of all these cells.

For a simplicial complex `K` whose vertices are among distinct points `w 0, …, w (n - 1)`, take the
function on the dilate `N • |K|` that takes the value `∑ i, x i • (i : 𝕜)` at the point
`∑ i, x i • w i` with barycentric weights `x` of total `N`. At a dilated vertex `N • w i` its value
is `N * i`. It strictly decreases along every staircase, so sorting by its values gives such an
order.

## Main statements

* `Geometry.SimplicialComplex.exists_range_eq_forall_kuhnVertex_lt`: a list of a finite set of
  points in which, for every canonical cell, the vertices that lie in the given finite set appear in
  the reverse order of the staircase.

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

/-- **Listing the vertices of a refinement along the canonical cells.** Let `w 0, …, w (n - 1)` be
points such that those that are vertices of `K` are distinct, and let `A` be a finite set of points,
for instance the vertices of a refinement of the dilate `N • K`. There is a list `u` of the points
of `A`, without repetition, with the following property. Let `w (e 0), …, w (e k)`, for increasing
`e`, be points of a face of `K`. In every canonical cell of the `N`-th dilate of their convex hull,
the vertices that lie in `A` appear in `u` in the reverse order of the staircase. -/
theorem exists_range_eq_forall_kuhnVertex_lt (K : SimplicialComplex 𝕜 E) {n : ℕ} {w : Fin n → E}
    (hw : Set.InjOn w (w ⁻¹' K.vertices)) (N : ℕ) {A : Set E} (hA : A.Finite) :
    ∃ (m : ℕ) (u : Fin m → E), u.Injective ∧ Set.range u = A ∧
      ∀ s ∈ K.faces, ∀ (k : ℕ) (e : Fin (k + 1) → Fin n), StrictMono e → (∀ j, w (e j) ∈ s) →
        ∀ c ∈ kuhnCells k N, ∀ t t' : Fin (k + 1), t < t' → ∀ a b : Fin m,
          u a = ∑ j, kuhnVertex c.1 c.2 t j • w (e j) →
          u b = ∑ j, kuhnVertex c.1 c.2 t' j • w (e j) → b < a := by
  classical
  -- Sort `A` by the function `ω` with value `ψ x = ∑ i, x i • (i : 𝕜)` at the point with weights
  -- `x` of total `N`. Its value at a dilated vertex `N • w i` is `N * i`.
  let φ (x : Fin n → 𝕜) : E := ∑ i, x i • w i
  let ψ (x : Fin n → 𝕜) : 𝕜 := ∑ i, x i • ((i : ℕ) : 𝕜)
  let ω : E → 𝕜 := ψ ∘ Function.invFunOn φ (K.barycentricWeights w N)
  have hω {x : Fin n → 𝕜} (hx : x ∈ K.barycentricWeights w N) : ω (φ x) = ψ x :=
    congrArg ψ ((K.injOn_sum_smul_barycentricWeights hw N).leftInvOn_invFunOn hx)
  have := hA.fintype
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_monotone_comp_symm fun a : A ↦ ω a
  refine ⟨_, Subtype.val ∘ σ.symm, Subtype.val_injective.comp σ.symm.injective,
    by rw [σ.symm.surjective.range_comp, Subtype.range_coe], ?_⟩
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
    have hx := hω hmem
    simp only [φ, ψ, x, ← Fintype.linearCombination_apply 𝕜] at hx
    simp only [← Fintype.linearCombination_comp_eq_sum_fiber] at hx
    simpa only [Fintype.linearCombination_apply, Function.comp_apply, Int.cast_smul_eq_zsmul]
      using hx
  -- The reversed staircase is A-equivalent to the simplex, so the values increase along it.
  have hlt := ((TauCeti.aEquivalent_kuhnVertex (fun j ↦ ((e j : ℕ) : 𝕜)) c.1 c.2).strictMono
    fun i j hij ↦ Nat.cast_lt.2 (he hij)).comp_strictAnti Fin.rev_strictAnti htt'
  simp only [Function.comp_apply, Fin.rev_rev, ← hωt, ← ha, ← hb] at hlt
  exact hσ.reflect_lt hlt

end Geometry.SimplicialComplex
