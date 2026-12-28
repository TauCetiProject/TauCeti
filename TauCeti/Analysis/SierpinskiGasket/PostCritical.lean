/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.PostCritical

import TauCeti.Analysis.SierpinskiGasket.CellSeparation

/-!
# The Sierpiński gasket is post-critically finite

Let `π : (ℕ → Fin 3) → Plane` be the coding map of the Sierpiński system, whose range is the gasket
`K`; an *address* of a point of `K` is a sequence which `π` sends to it. Two first-level cells
`Fᵢ(K)` and `Fⱼ(K)` meet only at the junction point `Fᵢ pⱼ = Fⱼ pᵢ`, and this point has exactly the
two addresses `i j j j …` and `j i i i …` (`codingMap_eq_wordMap_cellMap_corner_iff`). So the
critical set consists of the six sequences `i j j j …` with `i ≠ j` (`mem_criticalSet_iff`), and the
post-critical set consists of the three constant sequences (`postCriticalSet_eq_range`). The gasket
is therefore post-critically finite (`finite_postCriticalSet`), and the boundary `π(P)` of Kigami's
theory is the set `V₀` of the three corners (`image_postCriticalSet`). The vertices of level `m` are
the images of the boundary under the words of length `m`
(`coe_vertices_eq_iUnion_image_postCriticalSet`).

Post-critical finiteness is the standing hypothesis on the self-similar set in Kigami's harmonic
calculus, and `V₀ = π(P)` is the boundary on which it prescribes the values of harmonic functions
and of the solutions of Poisson's equation. As consequences,

* two cells of any levels meet only at common corners, unless the word of one is a prefix of the
  word of the other (`wordMap_image_inter_wordMap_image`);
* the coding map is two-to-one over the vertices other than the corners and one-to-one over the rest
  of the gasket (`ncard_preimage_singleton_eq_two`, `ncard_preimage_singleton_eq_one`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definitions 1.6 and 1.12 and Example 8.2.
-/

public section

open Function PiNat Set

namespace TauCeti.SierpinskiGasket

variable {π : (ℕ → Fin 3) → Plane} {K : Set Plane}

/-! ### Addresses of corners and of junction points -/

/-- Every point of the range of the coding map lies in the solid triangle. -/
private theorem apply_mem_convexHull (hπ : sierpinskiIFS.IsCodingMap π) (ω : ℕ → Fin 3) :
    π ω ∈ convexHull ℝ (range corner) :=
  subset_convexHull_of_isAttractor sierpinskiIFS.isAttractor_attractor
    (hπ.apply_mem sierpinskiIFS.isAttractor_attractor ω)

/-- The coding map sends the constant sequence `i` to the corner `pᵢ`. -/
theorem codingMap_const (hπ : sierpinskiIFS.IsCodingMap π) (i : Fin 3) :
    π (fun _ ↦ i) = corner i :=
  (sierpinskiIFS.contractingWith i).fixedPoint_unique' (hπ.isFixedPt_apply_const i)
    (by rw [sierpinskiIFS_apply]; exact isFixedPt_cellMap i)

/-- The only address of the corner `pᵢ` is the constant sequence `i`. -/
theorem codingMap_eq_corner_iff (hπ : sierpinskiIFS.IsCodingMap π) {ω : ℕ → Fin 3} {i : Fin 3} :
    π ω = corner i ↔ ω = fun _ ↦ i := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ codingMap_const hπ i⟩
  have hw := corner_mem_wordMap_image_convexHull_iff.1
    ⟨_, apply_mem_convexHull hπ _, (hπ.apply_eq_wordMap ω (n + 1)).symm.trans h⟩
  have hn : ω n ∈ List.ofFn fun k : Fin (n + 1) ↦ ω k := List.mem_ofFn.2 ⟨Fin.last n, rfl⟩
  rw [hw] at hn
  exact List.eq_of_mem_replicate hn

/-- If two sequences have the same image and different first terms `i` and `j`, then the first of
them is `i j j j …`. -/
private theorem eq_prependWord_const_of_ne (hπ : sierpinskiIFS.IsCodingMap π) {ω ω' : ℕ → Fin 3}
    (h0 : ω 0 ≠ ω' 0) (h : π ω = π ω') : ω = prependWord [ω 0] fun _ ↦ ω' 0 := by
  rw [hπ.apply_eq ω, hπ.apply_eq ω', sierpinskiIFS_apply, sierpinskiIFS_apply,
    cellMap_eq_cellMap_iff h0 (apply_mem_convexHull hπ _) (apply_mem_convexHull hπ _),
    codingMap_eq_corner_iff hπ] at h
  ext n
  cases n with
  | zero => simp
  | succ n => simpa using congrArg Fin.val (congrFun h.1 n)

/-- The coding map sends the sequence `w` followed by `i j j j …` to `F_w (Fᵢ pⱼ)`. -/
theorem codingMap_prependWord_const (hπ : sierpinskiIFS.IsCodingMap π) (w : List (Fin 3))
    (i j : Fin 3) :
    π (prependWord w (prependWord [i] fun _ ↦ j)) =
      sierpinskiIFS.wordMap w (cellMap i (corner j)) := by
  simp [hπ.apply_prependWord, codingMap_const hπ]

/-! ### The critical and the post-critical set -/

/-- The critical set of the gasket consists of the six sequences `i j j j …` with `i ≠ j`. -/
theorem mem_criticalSet_iff (hπ : sierpinskiIFS.IsCodingMap π) {ω : ℕ → Fin 3} :
    ω ∈ sierpinskiIFS.criticalSet π ↔
      ∃ i j : Fin 3, i ≠ j ∧ ω = prependWord [i] fun _ ↦ j := by
  rw [hπ.mem_criticalSet_iff]
  constructor
  · rintro ⟨ω', h0, h⟩
    exact ⟨ω 0, ω' 0, h0.symm, eq_prependWord_const_of_ne hπ h0.symm h.symm⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨prependWord [j] fun _ ↦ i, by simpa using hij.symm, ?_⟩
    simpa [hπ.apply_prependWord, codingMap_const hπ] using midpoint_comm (corner j) (corner i)

/-- The post-critical set of the gasket consists of the three constant sequences. -/
theorem postCriticalSet_eq_range (hπ : sierpinskiIFS.IsCodingMap π) :
    sierpinskiIFS.postCriticalSet π = range fun (i : Fin 3) (_ : ℕ) ↦ i := by
  ext τ
  rw [IFS.mem_postCriticalSet]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨i, j, -, h⟩ := (mem_criticalSet_iff hπ).1 h
    obtain ⟨k, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    refine ⟨j, funext fun n ↦ ?_⟩
    simpa using (congrFun h (w.length + n + 1)).symm
  · rintro ⟨i, rfl⟩
    exact ⟨[i + 1], by simp, (mem_criticalSet_iff hπ).2 ⟨i + 1, i, by simp, rfl⟩⟩

/-- **The Sierpiński gasket is post-critically finite.** -/
theorem finite_postCriticalSet (hπ : sierpinskiIFS.IsCodingMap π) :
    (sierpinskiIFS.postCriticalSet π).Finite :=
  postCriticalSet_eq_range hπ ▸ finite_range _

/-- **The boundary of the gasket.** The image of the post-critical set under the coding map is the
set `V₀` of the three corners. -/
theorem image_postCriticalSet (hπ : sierpinskiIFS.IsCodingMap π) :
    π '' sierpinskiIFS.postCriticalSet π = vertices 0 := by
  rw [postCriticalSet_eq_range hπ, ← range_comp, coe_vertices_zero]
  exact congrArg range (funext (codingMap_const hπ))

/-- The vertices of level `m` are the images of the boundary of the gasket under the words of
length `m`. -/
theorem coe_vertices_eq_iUnion_image_postCriticalSet (hπ : sierpinskiIFS.IsCodingMap π) (m : ℕ) :
    (vertices m : Set Plane) = ⋃ w : Fin m → Fin 3,
      sierpinskiIFS.wordMap (List.ofFn w) '' (π '' sierpinskiIFS.postCriticalSet π) := by
  ext x
  simp [image_postCriticalSet hπ, mem_vertices]

/-- **Two cells of the gasket meet only at common corners.** If neither of the words `v`, `w` is a
prefix of the other, then every common point of the cells `F_v(K)` and `F_w(K)` is a corner of both.
The words may have different lengths. -/
theorem wordMap_image_inter_wordMap_image (hK : sierpinskiIFS.IsAttractor K) {v w : List (Fin 3)}
    (hvw : ¬v <+: w) (hwv : ¬w <+: v) :
    sierpinskiIFS.wordMap v '' K ∩ sierpinskiIFS.wordMap w '' K =
      sierpinskiIFS.wordMap v '' vertices 0 ∩ sierpinskiIFS.wordMap w '' vertices 0 := by
  obtain ⟨π, hπ⟩ := hK.exists_isCodingMap
  rw [← hπ.range_eq hK, ← image_postCriticalSet hπ]
  exact hπ.wordMap_image_inter_wordMap_image
    (fun i ↦ by rw [sierpinskiIFS_apply]; exact (cellMap_injective i).injOn) hvw hwv

/-! ### The fibres of the coding map -/

/-- The junction point `F_w (Fᵢ pⱼ)`, for `i ≠ j`, is not one of the three corners. -/
private theorem wordMap_cellMap_corner_ne_corner (w : List (Fin 3)) {i j : Fin 3} (hij : i ≠ j)
    (k : Fin 3) : sierpinskiIFS.wordMap w (cellMap i (corner j)) ≠ corner k := by
  intro h
  have hπ := sierpinskiIFS.isCodingMap_codingMap
  rw [← codingMap_prependWord_const hπ, codingMap_eq_corner_iff hπ] at h
  have h0 := congrFun h w.length
  have h1 := congrFun h (w.length + 1)
  simp only [prependWord_apply_length_add, prependWord_apply_length, prependWord_cons_apply_zero,
    prependWord_cons_apply_succ, prependWord_nil] at h0 h1
  exact hij (h0.trans h1.symm)

/-- **The two addresses of a junction point.** For `i ≠ j`, the addresses of
`F_w (Fᵢ pⱼ) = F_w (Fⱼ pᵢ)` are `w` followed by `i j j j …` and `w` followed by `j i i i …`. -/
theorem codingMap_eq_wordMap_cellMap_corner_iff (hπ : sierpinskiIFS.IsCodingMap π) {ω : ℕ → Fin 3}
    {w : List (Fin 3)} {i j : Fin 3} (hij : i ≠ j) :
    π ω = sierpinskiIFS.wordMap w (cellMap i (corner j)) ↔
      ω = prependWord w (prependWord [i] fun _ ↦ j) ∨
        ω = prependWord w (prependWord [j] fun _ ↦ i) := by
  constructor
  · intro h
    have hc (k : Fin 3) : corner k ∈ convexHull ℝ (range corner) :=
      subset_convexHull ℝ _ (mem_range_self k)
    -- The address starts with `w`, since the junction point is not a corner of the cell of `w`.
    obtain ⟨u, α, hu, rfl⟩ : ∃ (u : List (Fin 3)) (α : ℕ → Fin 3),
        u.length = w.length ∧ ω = prependWord u α :=
      ⟨List.ofFn fun k : Fin w.length ↦ ω k, fun n ↦ ω (w.length + n), by simp, by
        simpa using (prependWord_eq_self (w := List.ofFn fun k : Fin w.length ↦ ω k) (y := ω)
          fun k hk ↦ by rw [List.getElem_ofFn]).symm⟩
    rw [hπ.apply_prependWord] at h
    obtain rfl | hne := eq_or_ne u w
    · simp only [prependWord_inj]
      have hi := wordMap_injective u h
      have hj := hi.trans (cellMap_corner_comm i j)
      by_cases h0 : α 0 = i
      · left
        have := eq_prependWord_const_of_ne hπ (ω := α) (ω' := prependWord [j] fun _ ↦ i)
          (by simpa [h0] using hij) (by simpa [hπ.apply_prependWord, codingMap_const hπ] using hj)
        simpa [h0] using this
      · right
        have h1 := eq_prependWord_const_of_ne hπ (ω := α) (ω' := prependWord [i] fun _ ↦ j)
          (by simpa using h0) (by simpa [hπ.apply_prependWord, codingMap_const hπ] using hi)
        have h2 := eq_prependWord_const_of_ne hπ (ω := prependWord [i] fun _ ↦ j) (ω' := α)
          (by simpa using Ne.symm h0)
          (by simpa [hπ.apply_prependWord, codingMap_const hπ] using hi.symm)
        have h3 : j = α 0 := by simpa using congrFun h2 1
        simpa [← h3] using h1
    · obtain ⟨-, b, -, hb⟩ := exists_common_corner_of_mem_inter hu hne
        ⟨⟨_, apply_mem_convexHull hπ α, h⟩,
          ⟨_, mapsTo_sierpinskiIFS_convexHull i (hc j), by rw [sierpinskiIFS_apply]⟩⟩
      exact absurd (wordMap_injective w hb) (wordMap_cellMap_corner_ne_corner [] hij b ∘ by simp)
  · rintro (rfl | rfl)
    · exact codingMap_prependWord_const hπ w i j
    · rw [codingMap_prependWord_const hπ, cellMap_corner_comm]

/-- Every vertex other than the three corners is a junction point. -/
private theorem exists_wordMap_cellMap_corner_eq {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) :
    ∃ (w : List (Fin 3)) (i j : Fin 3),
      i ≠ j ∧ sierpinskiIFS.wordMap w (cellMap i (corner j)) = x := by
  induction m generalizing x with
  | zero => exact absurd hx hx₀
  | succ m ih =>
    obtain ⟨k, y, hy, rfl⟩ := mem_vertices_succ.1 hx
    by_cases hy₀ : y ∈ vertices 0
    · obtain ⟨j, rfl⟩ := mem_vertices_zero.1 hy₀
      refine ⟨[], k, j, ?_, by simp⟩
      rintro rfl
      exact hx₀ (mem_vertices_zero.2 ⟨k, (isFixedPt_cellMap k).symm⟩)
    · obtain ⟨w, i, j, hij, rfl⟩ := ih hy hy₀
      exact ⟨k :: w, i, j, hij, by simp⟩

/-- The vertices of the gasket other than the three corners are the junction points
`F_w (Fᵢ pⱼ) = F_w (Fⱼ pᵢ)` with `i ≠ j`. -/
theorem mem_vertexSet_sdiff_vertices_zero_iff {x : Plane} :
    x ∈ vertexSet \ vertices 0 ↔ ∃ (w : List (Fin 3)) (i j : Fin 3),
      i ≠ j ∧ sierpinskiIFS.wordMap w (cellMap i (corner j)) = x := by
  constructor
  · rintro ⟨hx, hx₀⟩
    obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
    exact exists_wordMap_cellMap_corner_eq hm hx₀
  · rintro ⟨w, i, j, hij, rfl⟩
    refine ⟨by simpa [IFS.wordMap_append] using wordMap_corner_mem_vertexSet (w ++ [i]) j,
      fun h ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_vertices_zero.1 h
    exact wordMap_cellMap_corner_ne_corner w hij k hk.symm

/-- A vertex of the gasket other than the three corners has exactly two addresses. -/
theorem ncard_preimage_singleton_eq_two (hπ : sierpinskiIFS.IsCodingMap π) {x : Plane}
    (hx : x ∈ vertexSet \ vertices 0) : (π ⁻¹' {x}).ncard = 2 := by
  obtain ⟨w, i, j, hij, rfl⟩ := mem_vertexSet_sdiff_vertices_zero_iff.1 hx
  have h : π ⁻¹' {sierpinskiIFS.wordMap w (cellMap i (corner j))} =
      {prependWord w (prependWord [i] fun _ ↦ j), prependWord w (prependWord [j] fun _ ↦ i)} :=
    ext fun _ ↦ codingMap_eq_wordMap_cellMap_corner_iff hπ hij
  rw [h, ncard_pair]
  exact fun h ↦ hij (by simpa using congrFun (prependWord_injective w h) 0)

/-- Every point of the gasket other than a non-corner vertex has exactly one address. -/
theorem ncard_preimage_singleton_eq_one (hK : sierpinskiIFS.IsAttractor K)
    (hπ : sierpinskiIFS.IsCodingMap π) {x : Plane} (hxK : x ∈ K)
    (hx : x ∉ vertexSet \ vertices 0) : (π ⁻¹' {x}).ncard = 1 := by
  rw [← hπ.range_eq hK] at hxK
  obtain ⟨ω, rfl⟩ := hxK
  refine ncard_eq_one.2 ⟨ω, Subset.antisymm (fun ω' h ↦ ?_) (singleton_subset_iff.2 rfl)⟩
  obtain h | ⟨w, α, β, h0, hαβ, rfl, rfl⟩ := (hπ.apply_eq_apply_iff
    fun i ↦ by rw [sierpinskiIFS_apply]; exact (cellMap_injective i).injOn).1 h
  · exact h
  · -- Two addresses split into critical sequences, so the point is a junction point.
    refine absurd (mem_vertexSet_sdiff_vertices_zero_iff.2 ⟨w, β 0, α 0, h0.symm, ?_⟩) hx
    rw [← codingMap_prependWord_const hπ,
      ← eq_prependWord_const_of_ne hπ h0.symm hαβ.symm]

end TauCeti.SierpinskiGasket
