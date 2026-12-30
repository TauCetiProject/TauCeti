/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Expanders.RotationMap.Complete
import TauCeti.Combinatorics.Expanders.RotationMap.Cycle
import TauCeti.Combinatorics.Expanders.RotationMap.Power
import TauCeti.Combinatorics.Expanders.RotationMap.Tensor
import TauCeti.Combinatorics.Expanders.RotationMap.ZigZag.Basic

/-!
# Spectral parameters of small cycles and of their products

This file evaluates the spectral parameter `λ` of rotation maps on the cycles `C₃`, `C₄` and `C₅`.

* `λ(C₅) = cos (π/5) = (1 + √5)/4`, while the bipartite cycle `C₄` has `λ(C₄) = 1`.
* With a half-loop at each vertex, `λ = 1/3` for the four-cycle and `λ = 0` for the triangle.
* The power theorem gives `λ(C₅²) = (3 + √5)/8` and `λ(C₄²) = 1`: the square of the four-cycle is
  disconnected.
* The tensor product theorem gives `λ(K₃ ⊗ C₅) = (1 + √5)/4`. It needs nonempty port sets: the
  tensor product of `C₅` with the one-vertex graph without edges has `λ = 0`.
* The zig-zag product of `K₅` with the four-cycle on its ports has `λ = 1`, although `λ(K₅) = 1/4`:
  in `TauCeti.secondEigenvalue_zigZag_lt_one` the hypothesis on the small graph cannot be dropped.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §§2.3, 3 and 4.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

open Finset Matrix TauCeti

-- The five-cycle.
example : secondEigenvalue (cycleRotation 5) = (1 + √5) / 4 := secondEigenvalue_cycleRotation_five

-- The four-cycle is bipartite.
example : secondEigenvalue (cycleRotation 4) = 1 :=
  secondEigenvalue_cycleRotation_of_even (by decide)

-- Its adjacency counts are the adjacency matrix of the cycle graph.
example : adjCount (cycleRotation 4) = !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] := by
  rw [adjCount_cycleRotation 4 (by decide)]
  decide

-- A half-loop at each vertex of the four-cycle removes the eigenvalue `-1`.
example : secondEigenvalue (addHalfLoops (cycleRotation 4)) = 1 / 3 := by
  rw [secondEigenvalue_addHalfLoops_cycleRotation (by decide), Nat.cast_ofNat,
    show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

-- The triangle with a half-loop at each vertex has one edge from any vertex to any vertex.
example : secondEigenvalue (addHalfLoops (cycleRotation 3)) = 0 := by
  rw [secondEigenvalue_addHalfLoops_cycleRotation le_rfl, Nat.cast_ofNat,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

-- The square of the five-cycle.
example : secondEigenvalue (rotationPower (cycleRotation 5) 2) = (3 + √5) / 8 := by
  rw [secondEigenvalue_rotationPower (cycleRotation_involutive 5) two_ne_zero,
    secondEigenvalue_cycleRotation_five]
  linear_combination (1 / 16 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

-- The square of the four-cycle joins only vertices of the same parity, so it is disconnected.
example : adjCount (rotationPower (cycleRotation 4) 2) =
    !![2, 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2] := by
  rw [adjCount_rotationPower, adjCount_cycleRotation 4 (by decide)]
  decide

example : secondEigenvalue (rotationPower (cycleRotation 4) 2) = 1 := by
  rw [secondEigenvalue_rotationPower (cycleRotation_involutive 4) two_ne_zero,
    secondEigenvalue_cycleRotation_of_even (by decide), one_pow]

-- The tensor product of the triangle and the five-cycle: the larger parameter is that of `C₅`.
example : secondEigenvalue (rotationTensor (completeRotation 2) (cycleRotation 5)) =
    (1 + √5) / 4 := by
  rw [secondEigenvalue_rotationTensor (completeRotation_involutive 2) (cycleRotation_involutive 5),
    secondEigenvalue_completeRotation, secondEigenvalue_cycleRotation_five, max_eq_right]
  have : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
  norm_num
  linarith

-- Without ports the tensor product theorem fails: `completeRotation 0` is one vertex and no port.
example : secondEigenvalue (rotationTensor (completeRotation 0) (cycleRotation 5)) = 0 ∧
    max (secondEigenvalue (completeRotation 0)) (secondEigenvalue (cycleRotation 5)) =
      (1 + √5) / 4 := by
  constructor
  · refine le_antisymm ((secondEigenvalue_le_iff _).2 fun x _ _ ↦ ?_) (secondEigenvalue_nonneg _)
    simp
  · rw [secondEigenvalue_completeRotation, secondEigenvalue_cycleRotation_five, max_eq_right]
    · rw [Nat.cast_zero, _root_.inv_zero]
      positivity

-- The zig-zag product of `K₅` with the bipartite graph `C₄` has `λ = 1`, although `λ(K₅) = 1/4`:
-- the function equal to `1` and `-1` on alternate vertices of each cloud is an eigenvector for
-- `-1`.
example : secondEigenvalue (zigZag (completeRotation 4) (cycleRotation 4)) = 1 := by
  refine le_antisymm (secondEigenvalue_le_one
    (zigZag_involutive (completeRotation_involutive 4) (cycleRotation_involutive 4))) ?_
  let w : Fin 5 × Fin 4 → ℤ := fun x ↦ ![1, -1, 1, -1] x.2
  have hw : ∀ v, ∑ i, w (zigZag (completeRotation 4) (cycleRotation 4) (v, i)).1 = -4 * w v := by
    simp only [Prod.forall, Fintype.sum_prod_type, Fin.sum_univ_two, w, zigZag_apply,
      completeRotation_apply, cycleRotation_apply_zero, cycleRotation_apply_one]
    decide
  have h := abs_le_secondEigenvalue_of_mulVec_eq_smul
    (zigZag (completeRotation 4) (cycleRotation 4)) (x := fun v ↦ (w v : ℝ)) (μ := -1)
    (fun h ↦ by simpa [w] using congrFun h (0, 0))
    (by exact_mod_cast (by decide : ∑ v, w v = 0)) ?_
  · simpa using h
  · rw [normAdj_eq_inv_card_smul_map_adjCount, smul_mulVec, adjCount_mulVec]
    funext v
    have hv : ∑ i, (w (zigZag (completeRotation 4) (cycleRotation 4) (v, i)).1 : ℝ) =
        -4 * w v := by exact_mod_cast hw v
    simp only [Pi.smul_apply, smul_eq_mul, hv, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
