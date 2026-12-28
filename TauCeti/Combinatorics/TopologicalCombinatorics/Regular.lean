/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
import TauCeti.Analysis.Convex.SimplicialComplex.Basic

/-!
# The Kuhn triangulation is regular

The Kuhn triangulation `kuhnComplex 𝕜 n N` of the scaled simplex `{x | 0 ≤ x, ∑ i, x i = N}` is
regular: for some heights of its vertices all its faces are lower faces.

With the partial sums `zⱼ = x₀ + ⋯ + xⱼ` for `j < n`, the heights are
`∑ j, zⱼ ^ 2 + ∑ i, ∑ j, (zᵢ - zⱼ) ^ 2`. Up to an affine function on the hyperplane
`∑ i, x i = N`, this is a positive combination of the squares of the sums of consecutive
coordinates. The simplex of a cell is cut out by slabs `m ≤ zⱼ ≤ m + 1` and
`m ≤ zᵢ - zⱼ ≤ m + 1` with integers `m`, and at grid points the functions `zⱼ` and `zᵢ - zⱼ` have
integer values, so `Set.isLowerFace_sum_sq` applies.

## Main results

* `TauCeti.TopologicalCombinatorics.isRegular_kuhnComplex`: the Kuhn triangulation is regular.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorem 2.4
  for the heights and Lemma 4.10 for the hyperplanes.
-/

public section

open Finset Geometry

namespace TauCeti.TopologicalCombinatorics

variable {𝕜 : Type*} [Field 𝕜] {n N : ℕ}

variable (𝕜) in
/-- The partial sums `zⱼ` and their differences `zᵢ - zⱼ`, as affine functions. -/
private def partialSumFunction :
    Fin n ⊕ Fin n × Fin n → (Fin (n + 1) → 𝕜) →ᵃ[𝕜] 𝕜 :=
  let z (j : Fin n) : (Fin (n + 1) → 𝕜) →ₗ[𝕜] 𝕜 :=
    IsLinearMap.mk' (prefixSum (j.val + 1)) ⟨prefixSum_add _, prefixSum_smul _⟩
  Sum.elim (fun j ↦ (z j).toAffineMap) fun p ↦ (z p.1 - z p.2).toAffineMap

private lemma partialSumFunction_inl (j : Fin n) (x : Fin (n + 1) → 𝕜) :
    partialSumFunction 𝕜 (.inl j) x = prefixSum (j.val + 1) x := rfl

private lemma partialSumFunction_inr (i j : Fin n) (x : Fin (n + 1) → 𝕜) :
    partialSumFunction 𝕜 (.inr (i, j)) x = prefixSum (i.val + 1) x - prefixSum (j.val + 1) x := rfl

/-- The lower ends of the slabs that cut out the simplex with base `v` and step order `σ`. -/
private def slabStart (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    Fin n ⊕ Fin n × Fin n → ℤ :=
  Sum.elim (fun j ↦ prefixSum (j.val + 1) v) fun p ↦
    prefixSum (p.1.val + 1) v - prefixSum (p.2.val + 1) v -
      if σ.symm p.1 ≤ σ.symm p.2 then 0 else 1

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A staircase simplex is the part of the hyperplane of its coordinate sum in finitely many
slabs. -/
private lemma mem_convexHull_kuhnSimplex_iff_forall_mem_Icc {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} {x : Fin (n + 1) → 𝕜} :
    x ∈ convexHull 𝕜 (kuhnSimplex 𝕜 (v, σ) : Set (Fin (n + 1) → 𝕜)) ↔
      ∑ i, x i = ∑ i, (v i : 𝕜) ∧
        ∀ a, partialSumFunction 𝕜 a x ∈ Set.Icc (slabStart v σ a : 𝕜) (slabStart v σ a + 1) := by
  rw [mem_convexHull_kuhnSimplex_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Sum.forall, Prod.forall, partialSumFunction_inl, partialSumFunction_inr, slabStart,
    Sum.elim_inl, Sum.elim_inr, Set.mem_Icc, Int.cast_sub]
  refine and_congr_right fun hb ↦ ⟨fun h i j ↦ ?_, fun h k l hkl ↦ ?_⟩
  · have hi := hb i
    have hj := hb j
    split_ifs with hij
    · have := h hij
      simp only [Equiv.apply_symm_apply, Int.cast_zero] at this ⊢
      constructor <;> linarith
    · have := h (not_le.1 hij).le
      simp only [Equiv.apply_symm_apply, Int.cast_one] at this ⊢
      constructor <;> linarith
  · have := (h (σ k) (σ l)).1
    simp only [Equiv.symm_apply_apply, hkl, ite_true, Int.cast_zero] at this
    linarith

/-- The simplex of a cell is a lower face of the vertex set, for heights that do not depend on the
cell. -/
private lemma isLowerFace_kuhnSimplex {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    (hc : c ∈ kuhnCells n N) :
    (kuhnComplex 𝕜 n N).vertices.IsLowerFace (fun x ↦ ∑ a, partialSumFunction 𝕜 a x ^ 2)
      (kuhnSimplex 𝕜 c) := by
  obtain ⟨v, σ⟩ := c
  have hface : kuhnSimplex 𝕜 (v, σ) ∈ (kuhnComplex 𝕜 n N).faces :=
    mem_kuhnComplex_faces.2 ⟨card_pos.1 (by simp), _, hc, subset_rfl⟩
  have hint {x : Fin (n + 1) → 𝕜} (hx : x ∈ (kuhnComplex 𝕜 n N).vertices) :
      ∃ y : Fin (n + 1) → ℤ, Int.cast ∘ y = x := by
    obtain ⟨-, d, -, hd⟩ := mem_kuhnComplex_faces.1 (SimplicialComplex.mem_vertices.1 hx)
    obtain ⟨y, -, hy⟩ := mem_kuhnSimplex.1 (singleton_subset_iff.1 hd)
    exact ⟨y, hy⟩
  refine Set.isLowerFace_sum_sq (m := fun a ↦ (slabStart v σ a : 𝕜))
    (fun x hx ↦ SimplicialComplex.mem_vertices_of_mem_faces hface hx) (fun x hx a ↦ ?_)
    fun x hx ↦ ?_
  · -- the functions have integer values at the vertices
    obtain ⟨y, rfl⟩ := hint hx
    obtain ⟨m, hm⟩ : ∃ m : ℤ, partialSumFunction 𝕜 a (Int.cast ∘ y : Fin (n + 1) → 𝕜) = m := by
      obtain j | ⟨i, j⟩ := a
      · exact ⟨prefixSum (j.val + 1) y, by simp [partialSumFunction_inl, Function.comp_def]⟩
      · exact ⟨prefixSum (i.val + 1) y - prefixSum (j.val + 1) y, by
          simp [partialSumFunction_inr, Function.comp_def]⟩
    have hcases : m ≤ slabStart v σ a ∨ slabStart v σ a + 1 ≤ m := by omega
    rw [hm]
    exact_mod_cast hcases
  · have hsum : ∑ i, x i = ∑ i, (v i : 𝕜) := by
      rw [sum_eq_of_mem_space_kuhnComplex (SimplicialComplex.vertices_subset_space hx)]
      exact_mod_cast (mem_kuhnCells.1 hc).2.symm
    obtain ⟨y, rfl⟩ := hint hx
    rw [intCast_comp_mem_kuhnSimplex_iff, ← intCast_comp_mem_convexHull_kuhnSimplex_iff (𝕜 := 𝕜),
      mem_convexHull_kuhnSimplex_iff_forall_mem_Icc, and_iff_right hsum]

variable (𝕜 n N) in
/-- **The Kuhn triangulation is regular.** -/
theorem isRegular_kuhnComplex : (kuhnComplex 𝕜 n N).IsRegular := by
  refine SimplicialComplex.isRegular_iff.2
    ⟨fun x ↦ ∑ a, partialSumFunction 𝕜 a x ^ 2, fun s hs ↦ ?_⟩
  obtain ⟨-, c, hc, hsc⟩ := mem_kuhnComplex_faces.1 hs
  exact (isLowerFace_kuhnSimplex hc).of_subset
    (SimplicialComplex.finite_vertices finite_faces_kuhnComplex)
    (affineIndependent_kuhnSimplex c) hsc

end TauCeti.TopologicalCombinatorics
