/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.SimpleGraph
public import TauCeti.Combinatorics.Expanders.RotationMap.ZigZag

/-!
# Rotation maps of complete graphs, and sharpness of the zig-zag theorem

The complete graph on the vertices `Fin (n + 1)` is `n`-regular. `TauCeti.completeRotation n`
labels its edges by the ports `Fin n`: the `i`-th edge at `v` leads to `v + i + 1`, where it is
the `(n - 1 - i)`-th edge (vertices taken modulo `n + 1`). This rotation map is involutive
(`TauCeti.completeRotation_involutive`), its adjacency counts are the adjacency matrix of the
complete graph (`TauCeti.adjCount_completeRotation`), and so its spectral parameter is `1/n`
(`TauCeti.secondEigenvalue_completeRotation`).

With these labellings, the zig-zag product `zigZag K₅ K₄` of the complete graph
`K₅ = completeRotation 4` with the complete graph `K₄ = completeRotation 3` on its ports is a
`9`-regular graph on `20` vertices whose spectral parameter is
`(1 + √10)/9` (`TauCeti.secondEigenvalue_zigZag_completeRotation_four_three`). This is exactly
`f(1/4, 1/3)`, where `f` is the bound `TauCeti.zigZagBound` of the zig-zag theorem
`TauCeti.secondEigenvalue_zigZag_le` and `1/4`, `1/3` are the spectral parameters of the two
factors: the bound of the zig-zag theorem is attained
(`TauCeti.secondEigenvalue_zigZag_completeRotation_four_three_eq_zigZagBound`).

## Implementation notes

The upper bound is the zig-zag theorem. For the lower bound, the adjacency matrix `A` of the
product has the eigenvalue `-1 - √10`, the root of `x² + 2x - 9` of largest absolute value: for
the integer vector `w` equal to `-1` on the cloud of the vertex `0`, to `1` on the cloud of the
vertex `1` and to `0` elsewhere, and `u = (A + 1) w`, one has `(A + 1) u = 10 w`, so
`√10 w - u` is an eigenvector of `A` for `-1 - √10` with coordinate sum zero. The two integer
identities are checked by `decide`.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.1, Definition 3.1 and
  Theorem 4.3. [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open Finset Matrix

namespace TauCeti

/-- The rotation map of the complete graph on `Fin (n + 1)`, with ports `Fin n`: the `i`-th edge
at `v` leads to `v + (i + 1)`, and arrives there as the edge `Fin.rev i = n - 1 - i`. -/
def completeRotation (n : ℕ) : Fin (n + 1) × Fin n → Fin (n + 1) × Fin n :=
  fun x ↦ (x.1 + x.2.succ, x.2.rev)

/-- The `i`-th edge at `v` of the complete graph leads to `v + (i + 1)`, where it is the edge
`Fin.rev i`. -/
@[simp] theorem completeRotation_apply (n : ℕ) (v : Fin (n + 1)) (i : Fin n) :
    completeRotation n (v, i) = (v + i.succ, i.rev) := (rfl)

/-- The labelling of the complete graph is a rotation map: following the edge `Fin.rev i` back
from `v + (i + 1)` returns to `v` along the edge `i`. -/
theorem completeRotation_involutive (n : ℕ) : Function.Involutive (completeRotation n) := by
  rintro ⟨v, i⟩
  have h : i.succ + i.rev.succ = 0 := by
    ext
    rw [Fin.val_add, Fin.val_succ, Fin.val_succ, Fin.val_rev, Fin.val_zero,
      show i + 1 + (n - (i + 1) + 1) = n + 1 by omega, Nat.mod_self]
  rw [completeRotation_apply, completeRotation_apply, add_assoc, h, add_zero, Fin.rev_rev]

/-- The adjacency counts of `completeRotation n` are the adjacency matrix of the complete graph:
there is exactly one port from `v` to each `w ≠ v`, and none from `v` to itself. -/
@[simp] theorem adjCount_completeRotation (n : ℕ) :
    adjCount (completeRotation n) = (⊤ : SimpleGraph (Fin (n + 1))).adjMatrix ℕ := by
  ext v w
  simp only [adjCount_apply, completeRotation_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.top_adj]
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨(w - v).pred (sub_ne_zero.2 (Ne.symm h)), ?_⟩
    ext i
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ i), ← Fin.succ_inj (a := i),
      Fin.succ_pred, eq_sub_iff_add_eq']
  · rw [not_ne_iff] at h
    subst h
    simp

/-- The spectral parameter of the complete graph on `n + 1` vertices is `1/n`. For `n = 0` both
sides are `0`. -/
@[simp] theorem secondEigenvalue_completeRotation (n : ℕ) :
    secondEigenvalue (completeRotation n) = (n : ℝ)⁻¹ := by
  rcases n with _ | n
  · simp
  · rw [secondEigenvalue_eq_inv_of_adjCount_eq_adjMatrix_top (adjCount_completeRotation _)]
    simp

/-- The zig-zag bound for `K₅` and `K₄` is `f(1/4, 1/3) = (1 + √10)/9`. -/
private theorem zigZagBound_secondEigenvalue_completeRotation_four_three :
    zigZagBound (secondEigenvalue (completeRotation 4)) (secondEigenvalue (completeRotation 3)) =
      (1 + √10) / 9 := by
  have h : (1 - (3 : ℝ)⁻¹ ^ 2) ^ 2 * 4⁻¹ ^ 2 + 4 * 3⁻¹ ^ 2 = (2 / 9) ^ 2 * 10 := by
    norm_num
  rw [secondEigenvalue_completeRotation, secondEigenvalue_completeRotation, Nat.cast_ofNat,
    Nat.cast_ofNat, zigZagBound_def, h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

/-- The vector on the vertices of `zigZag K₅ K₄` equal to `-1` on the cloud of `0`, to `1` on
the cloud of `1`, and to `0` elsewhere. -/
private def zigZagWitness₁ : Fin 5 × Fin 4 → ℤ :=
  fun x ↦ ![-1, 1, 0, 0, 0] x.1

/-- The vector `(A + 1) w` for the adjacency matrix `A` of `zigZag K₅ K₄` and
`w = zigZagWitness₁`. -/
private def zigZagWitness₂ : Fin 5 × Fin 4 → ℤ :=
  fun x ↦
    ![![-1, 2, 2, 2], ![-2, -2, -2, 1], ![0, 0, 3, -3], ![0, 3, -3, 0], ![3, -3, 0, 0]] x.1 x.2

/-- The vector `√10 w - u` on the vertices of `zigZag K₅ K₄`, for `w = zigZagWitness₁` and
`u = zigZagWitness₂`: an eigenvector of the adjacency matrix for `-1 - √10`. -/
private noncomputable def zigZagEigenvector : Fin 5 × Fin 4 → ℝ :=
  fun v ↦ √10 * zigZagWitness₁ v - zigZagWitness₂ v

/-- The vector `zigZagEigenvector` is nonzero: its value at `(0, 0)` is `1 - √10`. -/
private theorem zigZagEigenvector_ne_zero : zigZagEigenvector ≠ 0 := by
  intro h
  have h0 := congrFun h (0, 0)
  simp only [zigZagEigenvector, zigZagWitness₁, zigZagWitness₂] at h0
  norm_num at h0
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)]

/-- The vector `zigZagEigenvector` has coordinate sum zero. -/
private theorem sum_zigZagEigenvector : ∑ v, zigZagEigenvector v = 0 := by
  have h₁ : ∑ v, zigZagWitness₁ v = 0 := by decide
  have h₂ : ∑ v, zigZagWitness₂ v = 0 := by decide
  simp only [zigZagEigenvector, sum_sub_distrib, ← mul_sum, ← Int.cast_sum, h₁, h₂,
    Int.cast_zero, mul_zero, sub_zero]

/-- The vector `zigZagEigenvector` is an eigenvector of the normalized adjacency matrix of
`zigZag K₅ K₄` for `-(1 + √10)/9`. -/
private theorem normAdj_zigZag_mulVec_zigZagEigenvector :
    normAdj (zigZag (completeRotation 4) (completeRotation 3)) *ᵥ zigZagEigenvector =
      (-((1 + √10) / 9)) • zigZagEigenvector := by
  set Z := zigZag (completeRotation 4) (completeRotation 3)
  -- With `A = adjCount Z`, `w = zigZagWitness₁` and `u = zigZagWitness₂`, the integer
  -- identities `A w = u - w` and `A u = 10 w - u` are checked by evaluation.
  have hw : ∀ v : Fin 5 × Fin 4,
      ∑ i, zigZagWitness₁ (Z (v, i)).1 = zigZagWitness₂ v - zigZagWitness₁ v := by
    simp only [Prod.forall, Fintype.sum_prod_type, Z, zigZag_apply]
    decide
  have hu : ∀ v : Fin 5 × Fin 4,
      ∑ i, zigZagWitness₂ (Z (v, i)).1 = 10 * zigZagWitness₁ v - zigZagWitness₂ v := by
    simp only [Prod.forall, Fintype.sum_prod_type, Z, zigZag_apply]
    decide
  rw [normAdj_eq_inv_card_smul_map_adjCount, smul_mulVec, adjCount_mulVec]
  funext v
  have hw' : ∑ i, (zigZagWitness₁ (Z (v, i)).1 : ℝ) =
      zigZagWitness₂ v - zigZagWitness₁ v := by
    exact_mod_cast hw v
  have hu' : ∑ i, (zigZagWitness₂ (Z (v, i)).1 : ℝ) =
      10 * zigZagWitness₁ v - zigZagWitness₂ v := by
    exact_mod_cast hu v
  simp only [zigZagEigenvector, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, hw',
    hu', Fintype.card_prod, Fintype.card_fin]
  linear_combination
    (zigZagWitness₁ v / 9 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)

/-- The spectral parameter of the zig-zag product of the complete graph `K₅` with the complete
graph `K₄` on its ports, both labelled by `completeRotation`, is `(1 + √10)/9`. -/
theorem secondEigenvalue_zigZag_completeRotation_four_three :
    secondEigenvalue (zigZag (completeRotation 4) (completeRotation 3)) = (1 + √10) / 9 := by
  refine le_antisymm ?_ ?_
  · exact (secondEigenvalue_zigZag_le (completeRotation_involutive 4)
      (completeRotation_involutive 3)).trans_eq
      zigZagBound_secondEigenvalue_completeRotation_four_three
  · have h := abs_le_secondEigenvalue_of_mulVec_eq_smul _ zigZagEigenvector_ne_zero
      sum_zigZagEigenvector normAdj_zigZag_mulVec_zigZagEigenvector
    rwa [abs_neg, abs_of_pos (by positivity)] at h

/-- The zig-zag theorem `secondEigenvalue_zigZag_le` is sharp: for the complete graphs `K₅` and
`K₄` labelled by `completeRotation`, the spectral parameter of `zigZag K₅ K₄` equals the bound
`zigZagBound (λ(K₅)) (λ(K₄)) = f(1/4, 1/3)`. -/
theorem secondEigenvalue_zigZag_completeRotation_four_three_eq_zigZagBound :
    secondEigenvalue (zigZag (completeRotation 4) (completeRotation 3)) =
      zigZagBound (secondEigenvalue (completeRotation 4))
        (secondEigenvalue (completeRotation 3)) := by
  rw [secondEigenvalue_zigZag_completeRotation_four_three,
    zigZagBound_secondEigenvalue_completeRotation_four_three]

end TauCeti
