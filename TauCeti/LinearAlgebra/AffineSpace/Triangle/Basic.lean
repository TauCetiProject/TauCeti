/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Centered triangles

Two independent vectors together with the negative of their sum form an affine triangle.
If an alternating map is nonzero on the edge vectors, the vertices can be ordered to make
its value positive.

Adapted from `Mei/Geometry/Affine/Triangle/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace LinearIndependent

variable {𝕜 V : Type*} [Field 𝕜] [NeZero (3 : 𝕜)] [AddCommGroup V] [Module 𝕜 V]

/-- Two independent vectors and the negative of their sum are affinely independent
in characteristic different from three. -/
theorem affineIndependent_vecCons_neg_sub {u v : V} (huv : LinearIndependent 𝕜 ![u, v]) :
    AffineIndependent 𝕜 ![u, v, -u - v] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw hs
  have hzero : ∑ j : Fin 2, ![w 0 - w 2, w 1 - w 2] j • ![u, v] j = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    convert hs using 1
    module
  have hc := Fintype.linearIndependent_iff.mp huv _ hzero
  have h0 := hc 0
  have h1 := hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsum : (3 : 𝕜) * w 2 = 0 := by linear_combination hw - h0 - h1
  have h2 := (mul_eq_zero.mp hsum).resolve_left (NeZero.ne _)
  intro j
  fin_cases j <;> simp_all

end LinearIndependent

namespace Affine.Triangle

variable {R V P M : Type*} [Ring R] [AddCommGroup V] [Module R V] [AffineSpace V P]
  [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M]

/-- Reindex a triangle so that an alternating map nonzero on its edge vectors takes a positive
value on the reordered edge vectors. -/
theorem exists_reindex_alternatingMap_apply_pos (s : Triangle R P) (f : V [⋀^Fin 2]→ₗ[R] M)
    (hf : f (fun j : Fin 2 => s.points j.succ -ᵥ s.points 0) ≠ 0) :
    ∃ e : Equiv.Perm (Fin 3),
      0 < f (fun j : Fin 2 => (s.reindex e).points j.succ -ᵥ (s.reindex e).points 0) := by
  by_cases hpos : 0 < f (fun j : Fin 2 => s.points j.succ -ᵥ s.points 0)
  · exact ⟨Equiv.refl _, by simpa using hpos⟩
  refine ⟨Equiv.swap 1 2, ?_⟩
  have hedge : (fun j : Fin 2 => (s.reindex (Equiv.swap 1 2)).points j.succ -ᵥ
      (s.reindex (Equiv.swap 1 2)).points 0) =
      (fun j : Fin 2 => s.points j.succ -ᵥ s.points 0) ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j <;> simp [Simplex.reindex_points, Equiv.swap_apply_def]
  rw [hedge, f.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
  exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hf)

end Affine.Triangle

namespace Affine.Simplex

/-- The centroid of a positive-dimensional simplex lies in its interior. -/
theorem centroid_mem_interior {𝕜 V P : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex 𝕜 P n) :
    s.centroid ∈ s.interior := by
  rw [centroid_eq_affineCombination, affineCombination_mem_interior_iff
    (Finset.sum_centroidWeights_eq_one_of_card_eq_add_one 𝕜 Finset.univ (Finset.card_fin (n + 1)))]
  intro i
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have h1 : (1 : 𝕜) < (n : 𝕜) + 1 := lt_add_of_pos_left 1 (Nat.cast_pos.mpr (NeZero.pos n))
  exact ⟨inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1⟩

end Affine.Simplex
