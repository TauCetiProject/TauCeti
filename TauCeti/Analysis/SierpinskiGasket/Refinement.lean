/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.CellIntersection
public import TauCeti.LinearAlgebra.AffineSpace.Midpoint

/-!
# Refinement of the Sierpiński graphs

Passing to the next level adds exactly the midpoints of the current edges. Each midpoint
belongs to just one edge because different cells share only corners. Thus one can assign a
value independently to each new vertex by specifying a value at the midpoint of each edge.
-/

public section

open Set
open scoped BigOperators

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- Cell maps preserve midpoints. -/
theorem wordMap_midpoint {m : ℕ} (w : Fin m → Fin 3) (x y : Plane) :
    wordMap w (midpoint ℝ x y) = midpoint ℝ (wordMap w x) (wordMap w y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Fin.cons_self_tail w, wordMap_cons]
    simp only [Function.comp_apply, ih, cellMap_apply]
    conv_lhs => rw [← midpoint_self ℝ (corner (w 0)), midpoint_midpoint_midpoint_comm]

private theorem cellMap_corner_mem_wordMap_image {m : ℕ} (w : Fin m → Fin 3) (i j : Fin 3) :
    wordMap w (cellMap i (corner j)) ∈ wordMap w '' solidTriangle :=
  mem_image_of_mem _ (mapsTo_cellMap_solidTriangle i (corner_mem_solidTriangle j))

private theorem wordMap_cellMap_corner_notMem_vertices {m : ℕ} (w : Fin m → Fin 3)
    {i j : Fin 3} (hij : i ≠ j) : wordMap w (cellMap i (corner j)) ∉ vertices m := by
  intro h
  obtain ⟨v, k, hk⟩ := mem_vertices.mp h
  by_cases hw : w = v
  · subst v
    exact cellMap_corner_ne_corner hij k (wordMap_injective w hk.symm)
  · have hs := cellMap_corner_mem_wordMap_image w i j
    have ht := hk ▸ mem_image_of_mem (wordMap v) (corner_mem_solidTriangle k)
    obtain ⟨⟨l, _, hl, _⟩, _⟩ := wordMap_image_solidTriangle_inter_eq_singleton hw hs ht
    exact cellMap_corner_ne_corner hij l (wordMap_injective w hl.symm)

private theorem cellMap_cyclic_corner_injective :
    Function.Injective (fun i : Fin 3 ↦ cellMap i (corner (i + 1))) := by
  intro i j h
  have heq : cellMap i (corner (i + 1)) = cellMap j (corner (j + 1)) := h
  by_contra! hij
  have hi : cellMap i (corner (i + 1)) ∈ cellMap i '' solidTriangle :=
    mem_image_of_mem _ (corner_mem_solidTriangle _)
  have hj : cellMap j (corner (j + 1)) ∈ cellMap j '' solidTriangle :=
    mem_image_of_mem _ (corner_mem_solidTriangle _)
  have h₁ : cellMap i (corner (i + 1)) ∈ cellMap i '' solidTriangle ∩ cellMap j '' solidTriangle :=
    ⟨hi, heq.symm ▸ hj⟩
  have h₂ : cellMap j (corner (j + 1)) ∈ cellMap j '' solidTriangle ∩ cellMap i '' solidTriangle :=
    ⟨hj, heq ▸ hi⟩
  rw [cellMap_image_solidTriangle_inter hij, mem_singleton_iff] at h₁
  rw [cellMap_image_solidTriangle_inter hij.symm, mem_singleton_iff] at h₂
  exact (by decide : ∀ a b : Fin 3, a + 1 = b → b + 1 ≠ a)
    i j (corner_injective (cellMap_injective i h₁)) (corner_injective (cellMap_injective j h₂))

/-- The midpoint of a level edge is a vertex at the next level. -/
theorem edgeMidpoint_mem_vertices_succ {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) :
    Sym2.midpoint ℝ e ∈ vertices (m + 1) := by
  obtain ⟨w, i, rfl⟩ := mem_edges.mp he
  exact mem_vertices.mpr ⟨Fin.snoc w i, i + 1, by
    rw [wordMap_snoc, Function.comp_apply, cellMap_apply, wordMap_midpoint, Sym2.midpoint_mk]⟩

/-- The midpoint of a level edge does not occur at that level. -/
theorem edgeMidpoint_notMem_vertices {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) :
    Sym2.midpoint ℝ e ∉ vertices m := by
  obtain ⟨w, i, rfl⟩ := mem_edges.mp he
  rw [Sym2.midpoint_mk, ← wordMap_midpoint, ← cellMap_apply]
  exact wordMap_cellMap_corner_notMem_vertices w (fun h ↦ one_ne_zero (left_eq_add.mp h))

/-- Distinct edges of one level have different midpoints. -/
theorem edgeMidpoint_injOn_edges (m : ℕ) :
    InjOn (Sym2.midpoint ℝ) (edges m : Set (Sym2 Plane)) := by
  intro e he f hf hef
  obtain ⟨u, i, rfl⟩ := mem_edges.mp he
  obtain ⟨v, j, rfl⟩ := mem_edges.mp hf
  simp only [Sym2.midpoint_mk, ← wordMap_midpoint, ← cellMap_apply] at hef
  by_cases h : u = v
  · subst v
    obtain rfl := cellMap_cyclic_corner_injective (wordMap_injective u hef)
    rfl
  · have hu := cellMap_corner_mem_wordMap_image u i (i + 1)
    have hmem := cellMap_corner_mem_wordMap_image v j (j + 1)
    obtain ⟨⟨k, _, hk, _⟩, _⟩ :=
      wordMap_image_solidTriangle_inter_eq_singleton h (hef ▸ hu) hmem
    exact (cellMap_corner_ne_corner (fun h ↦ one_ne_zero (left_eq_add.mp h)) k
      (wordMap_injective u (hef.trans hk.symm))).elim

open scoped Classical in
/-- The vertices added at the next level are precisely the midpoints of the current edges. -/
theorem vertices_succ_sdiff (m : ℕ) :
    vertices (m + 1) \ vertices m = (edges m).image (Sym2.midpoint ℝ) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_image]
  refine ⟨fun ⟨hn, ho⟩ ↦ ?_, ?_⟩
  · obtain ⟨w, j, rfl⟩ := mem_vertices.mp hn
    have hw : wordMap w = wordMap (Fin.init w) ∘ cellMap (w (Fin.last m)) := by
      rw [← wordMap_snoc, Fin.snoc_init_self]
    rw [hw, Function.comp_apply] at ho ⊢
    let i := w (Fin.last m)
    have hij : i ≠ j := by
      intro heq
      have hfixed : cellMap i (corner j) = corner j := by
        rw [← heq]
        exact isFixedPt_cellMap i
      exact ho (mem_vertices.mpr ⟨Fin.init w, j, congrArg (wordMap (Fin.init w)) hfixed.symm⟩)
    have hcycle : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
    rcases hcycle i j hij with h | h
    · subst j
      exact ⟨_, mem_edges.mpr ⟨Fin.init w, i, rfl⟩,
        by rw [Sym2.midpoint_mk, ← wordMap_midpoint, ← cellMap_apply]⟩
    · refine ⟨_, mem_edges.mpr ⟨Fin.init w, j, rfl⟩, ?_⟩
      rw [Sym2.midpoint_mk, ← wordMap_midpoint, ← cellMap_apply, ← h, cellMap_corner_comm]
  · rintro ⟨e, he, rfl⟩
    exact ⟨edgeMidpoint_mem_vertices_succ he, edgeMidpoint_notMem_vertices he⟩

/-- There are `3^(m+1)` edges at level `m`. -/
theorem card_edges (m : ℕ) : (edges m).card = 3 ^ (m + 1) := by
  classical
  induction m with
  | zero =>
    have hinj : Function.Injective (fun i : Fin 3 ↦ s(corner i, corner (i + 1))) := by
      intro i j h
      have hm := congrArg (Sym2.midpoint ℝ) h
      rw [Sym2.midpoint_mk, Sym2.midpoint_mk, ← cellMap_apply, ← cellMap_apply] at hm
      exact cellMap_cyclic_corner_injective hm
    simp [Finset.card_image_of_injective _ hinj]
  | succ m ih =>
    rw [edges_succ, Finset.card_biUnion (fun _ _ _ _ h ↦ pairwise_disjoint_image_edges m h)]
    simp_rw [Finset.card_image_of_injective _ (Sym2.map.injective (cellMap_injective _)), ih]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ (3 : ℕ) (m + 1), Nat.mul_comm]
    rfl

/-- There are `(3^(m+1) + 3) / 2` vertices at level `m`. -/
theorem card_vertices (m : ℕ) : (vertices m).card = (3 ^ (m + 1) + 3) / 2 := by
  classical
  suffices h : 2 * (vertices m).card = 3 ^ (m + 1) + 3 by omega
  induction m with
  | zero => simp [Finset.card_image_of_injective _ corner_injective]
  | succ m ih =>
    have hcard := Finset.card_sdiff_add_card_eq_card (vertices_mono (Nat.le_succ m))
    rw [vertices_succ_sdiff, Finset.card_image_of_injOn (edgeMidpoint_injOn_edges m), card_edges]
      at hcard
    rw [← hcard, Nat.mul_add, ih, pow_succ (3 : ℕ) (m + 1)]
    ring

end TauCeti.SierpinskiGasket
