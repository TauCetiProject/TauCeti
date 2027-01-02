/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.PartialSum.Comparison
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Combinatorics.TopologicalCombinatorics.KuhnHeight

/-!
# The Kuhn triangulation is regular

The Kuhn triangulation `kuhnComplex 𝕜 n N` of the scaled simplex `{x | 0 ≤ x, ∑ i, x i = N}` is
regular: for some heights of its vertices all its faces are lower faces.

With the partial sums `zⱼ = x₀ + ⋯ + xⱼ` for `j < n`, the heights are
`∑ j, a j * zⱼ ^ 2 + ∑ i, ∑ j, b i j * (zᵢ - zⱼ) ^ 2`, for any weights with `a j > 0` and
`b i j + b j i > 0` for `i ≠ j`. In particular `b` may be supported on the pairs `i < j`. Up to
an affine function on the hyperplane `∑ i, x i = N`, this is a positive combination of the squares
of the sums of consecutive coordinates. The vertices of a cell are a maximal set of grid points such
that, for any two of them, all partial sums of one exceed those of the other by `0` or `1`, so
`Set.isLowerFace_sum_mul_sq_prefixSumAffineMap_of_forall_mem_iff` applies.

## Main results

* `TauCeti.TopologicalCombinatorics.isLowerFace_of_mem_faces_kuhnComplex`: the faces of the Kuhn
  triangulation are lower faces of its vertices for these heights.
* `TauCeti.TopologicalCombinatorics.isRegular_kuhnComplex`: the Kuhn triangulation is regular.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorem 2.4
  for the heights and Lemma 4.10 for the hyperplanes.
-/

public section

open Finset Geometry

namespace TauCeti.TopologicalCombinatorics

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {n N : ℕ}

/-- The simplex of a cell is a lower face of the vertex set, for heights that do not depend on the
cell. -/
private lemma isLowerFace_kuhnSimplex {w : Fin n ⊕ Fin n × Fin n → 𝕜} (hw : ∀ a, 0 < w a)
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} (hc : c ∈ kuhnCells n N) :
    (kuhnComplex 𝕜 n N).vertices.IsLowerFace (fun x ↦ ∑ a, w a * prefixSumAffineMap 𝕜 a x ^ 2)
      (kuhnSimplex 𝕜 c) := by
  have hface : kuhnSimplex 𝕜 c ∈ (kuhnComplex 𝕜 n N).faces :=
    mem_kuhnComplex_faces.2 ⟨card_pos.1 (by simp), _, hc, subset_rfl⟩
  have hint {x : Fin (n + 1) → 𝕜} (hx : x ∈ (kuhnComplex 𝕜 n N).vertices) :
      ∃ y : Fin (n + 1) → ℤ, ∑ i, y i = N ∧ Int.cast ∘ y = x := by
    obtain ⟨-, d, -, hd⟩ := mem_kuhnComplex_faces.1 (SimplicialComplex.mem_vertices.1 hx)
    obtain ⟨y, -, rfl⟩ := mem_kuhnSimplex.1 (singleton_subset_iff.1 hd)
    have hy := sum_eq_of_mem_space_kuhnComplex (SimplicialComplex.vertices_subset_space hx)
    simp only [Function.comp_apply] at hy
    exact ⟨y, by exact_mod_cast hy, rfl⟩
  have hvert {x : Fin (n + 1) → 𝕜} (hx : x ∈ kuhnSimplex 𝕜 c) :=
    SimplicialComplex.mem_vertices_of_mem_faces hface hx
  refine Set.isLowerFace_sum_mul_sq_prefixSumAffineMap_of_forall_mem_iff hw (fun _ ↦ hvert)
    (fun x hx y hy ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨x, -, rfl⟩ := hint hx
    obtain ⟨y, -, rfl⟩ := hint hy
    exact ⟨x - y, by ext; simp⟩
  · obtain ⟨x, hxN, rfl⟩ := hint hx
    -- The coordinate sums agree, so it is enough to compare the first `n` partial sums.
    have hchain {x y : Fin (n + 1) → ℤ} (h : ∑ i, x i = ∑ i, y i) :
        (∀ k, prefixSum k x = prefixSum k y ∨ prefixSum k x = prefixSum k y + 1) ↔
          ∀ j : Fin n, prefixSum (j.val + 1) x = prefixSum (j.val + 1) y ∨
            prefixSum (j.val + 1) x = prefixSum (j.val + 1) y + 1 := by
      rw [forall_prefixSum_iff (r := fun a b ↦ a = b ∨ a = b + 1) (.inl rfl), Fin.forall_fin_succ']
      simp [prefixSum_of_le, h]
    rw [intCast_comp_mem_kuhnSimplex_iff,
      mem_kuhnCellVertices_iff_forall_prefixSum (hxN.trans (mem_kuhnCells.1 hc).2.symm)]
    simp only [mem_kuhnSimplex, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun y hy ↦ ?_
    have hyN : ∑ i, y i = N := by
      obtain ⟨t, rfl⟩ := mem_kuhnCellVertices.1 hy
      rw [sum_kuhnVertex, (mem_kuhnCells.1 hc).2]
    rw [hchain (hxN.trans hyN.symm), hchain (hyN.trans hxN.symm)]
    simp only [Function.comp_def, ← Int.cast_prefixSum]
    norm_cast

/-- **Heights for the Kuhn triangulation.** Every face of the Kuhn triangulation is a lower face of
its vertices for the heights `∑ j, a j * zⱼ ^ 2 + ∑ i, ∑ j, b i j * (zᵢ - zⱼ) ^ 2` in the partial
sums `zⱼ = x₀ + ⋯ + xⱼ`, for any weights `a` and `b` with `a j > 0`, and `b i j + b j i > 0` for
`i ≠ j`. So `b` may count each pair once, with `b i j = 0` for `j ≤ i`. -/
theorem isLowerFace_of_mem_faces_kuhnComplex {a : Fin n → 𝕜} {b : Fin n → Fin n → 𝕜}
    (ha : ∀ j, 0 < a j) (hb : ∀ i j, i ≠ j → 0 < b i j + b j i)
    {s : Finset (Fin (n + 1) → 𝕜)} (hs : s ∈ (kuhnComplex 𝕜 n N).faces) :
    (kuhnComplex 𝕜 n N).vertices.IsLowerFace
      (fun x ↦ ∑ j, a j * prefixSum (j.val + 1) x ^ 2 +
        ∑ i, ∑ j, b i j * (prefixSum (i.val + 1) x - prefixSum (j.val + 1) x) ^ 2) s := by
  obtain ⟨-, c, hc, hsc⟩ := mem_kuhnComplex_faces.1 hs
  -- The squares are symmetric in `i` and `j` and vanish for `i = j`, so the weights `b` can be
  -- replaced by positive ones.
  let b' (i j : Fin n) : 𝕜 := if i = j then 1 else (b i j + b j i) / 2
  have hb' (i j : Fin n) : 0 < b' i j := by
    by_cases hij : i = j
    · simp [b', hij]
    · simpa [b', hij] using hb i j hij
  have hsymm (z : Fin n → 𝕜) :
      ∑ i, ∑ j, b' i j * (z i - z j) ^ 2 = ∑ i, ∑ j, b i j * (z i - z j) ^ 2 := by
    have hterm (i j : Fin n) : b' i j * (z i - z j) ^ 2 =
        b i j * (z i - z j) ^ 2 / 2 + b j i * (z j - z i) ^ 2 / 2 := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [b', hij, ite_false]
        ring
    simp only [hterm, sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ b j i * (z j - z i) ^ 2 / 2)]
    simp only [← sum_div, add_halves]
  have h := (isLowerFace_kuhnSimplex (𝕜 := 𝕜) (w := Sum.elim a fun p ↦ b' p.1 p.2)
    (Sum.forall.2 ⟨ha, fun p ↦ hb' p.1 p.2⟩) hc).of_subset
      (SimplicialComplex.finite_vertices finite_faces_kuhnComplex)
      (affineIndependent_kuhnSimplex c) hsc
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    prefixSumAffineMap_inl_apply, prefixSumAffineMap_inr_apply, hsymm] using h

variable (𝕜 n N) in
/-- **The Kuhn triangulation is regular.** -/
theorem isRegular_kuhnComplex : (kuhnComplex 𝕜 n N).IsRegular :=
  SimplicialComplex.isRegular_iff.2 ⟨_, fun _ hs ↦ isLowerFace_of_mem_faces_kuhnComplex
    (a := fun _ ↦ 1) (b := fun _ _ ↦ 1) (fun _ ↦ one_pos)
    (fun _ _ _ ↦ add_pos one_pos one_pos) hs⟩

end TauCeti.TopologicalCombinatorics
