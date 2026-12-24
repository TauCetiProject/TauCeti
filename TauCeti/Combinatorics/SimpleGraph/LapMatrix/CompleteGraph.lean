/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Rooted forests of the complete graph

On `n` vertices, the spanning forests of the complete graph rooted at a set `R` of `k` vertices
number `k nⁿ⁻ᵏ⁻¹`. In the division-free form proved here, `n · #forests = k nⁿ⁻ᵏ`, the count also
covers `k = n`, where the only such forest is the empty one, and `k = 0`, where there is none on a
nonempty vertex set. For a single root `R = {q}` the forests are the spanning trees
(`SimpleGraph.rootedForests_singleton`), so the case `k = 1` is Cayley's count `nⁿ⁻²` in the form
`n · #trees = nⁿ⁻¹`.

Summing over the root sets counts all rooted forests with a given number of roots: on `n ≥ 1`
vertices there are `C(n - 1, k - 1) nⁿ⁻ᵏ` of them with `k ≥ 1` roots, and in particular `nⁿ⁻¹`
rooted trees.

## Main results

* `SimpleGraph.natCast_mul_det_submatrix_lapMatrix_top`: over every commutative ring, `n` times
  the principal minor of the Laplacian of the complete graph off a set of `k` vertices is
  `k nⁿ⁻ᵏ`.
* `SimpleGraph.mul_card_rootedForests_top`: on `n` vertices, `n` times the number of spanning
  forests of the complete graph rooted at a set of `k` vertices is `k nⁿ⁻ᵏ`.
* `SimpleGraph.card_rootedForests_top_of_ne_univ`: for `k < n` there are `k nⁿ⁻ᵏ⁻¹` such forests.
* `SimpleGraph.sum_powersetCard_card_rootedForests_top`: on `n ≥ 1` vertices there are
  `C(n - 1, k - 1) nⁿ⁻ᵏ` rooted forests with `k ≥ 1` roots.
* `SimpleGraph.sum_card_rootedForests_top_singleton`: on `n ≥ 1` vertices there are `nⁿ⁻¹` rooted
  trees.

## Implementation notes

The count is the rooted-forest theorem (`SimpleGraph.det_submatrix_lapMatrix`) evaluated on the
complete graph. Its Laplacian is `n I - J`, with `J` the all-ones matrix, so the principal minor
off `R` is `det (n I_m - J_m)` for `m = n - k`, which is `nᵐ - m nᵐ⁻¹` by the matrix determinant
lemma `Matrix.det_smul_one_add_vecMulVec`; multiplied by `n` it is `k nᵐ`.

A rooted forest is an edge set together with its set of roots, so the forests with `k` roots are
counted by a sum over the `k`-element sets `R` of vertices. That count, the one for `R ≠ V` and the
one of rooted trees are adapted from the formalization of Stanley's Proposition 5.3.2 by C. Defant
in [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
(Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
`EnumerativeCombinatorics/Tree/PlantedForestCount.lean` (`numPlantedForestsWithRoots_eq`,
`numPlantedForests_eq_choose_pred`, `numRootedTrees_eq`), where rooted forests are parent
functions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Proposition 5.3.2, p. 26.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over every commutative ring, `n` times the principal minor of the Laplacian `n I - J` of the
complete graph on `n` vertices, taken off a set `R` of `k` vertices, is `k nⁿ⁻ᵏ`. -/
theorem natCast_mul_det_submatrix_lapMatrix_top (K : Type*) [CommRing K] (R : Finset V) :
    (Fintype.card V : K) *
        (((⊤ : SimpleGraph V).lapMatrix K).submatrix (fun x : {x // x ∉ R} => x.val)
          fun x => x.val).det =
      #R * (Fintype.card V : K) ^ (Fintype.card V - #R) := by
  have hm : Fintype.card {x // x ∉ R} + #R = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel R.card_le_univ]
  -- The principal minor of `n I - J` is `n I_m - J_m`, a scalar matrix plus a rank-one matrix.
  have hL : ((⊤ : SimpleGraph V).lapMatrix K).submatrix (fun x : {x // x ∉ R} => x.val)
      (fun x => x.val) =
        (Fintype.card V : K) • (1 : Matrix {x // x ∉ R} {x // x ∉ R} K) +
          vecMulVec (fun _ => -1) fun _ => 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [vecMulVec_apply, Matrix.natCast_apply, sub_eq_add_neg]
    · simp [vecMulVec_apply, Matrix.natCast_apply, one_apply_ne h, Subtype.val_injective.ne h]
  rw [hL, det_smul_one_add_vecMulVec, ← hm, Nat.add_sub_cancel]
  simp only [dotProduct, mul_one, sum_const, card_univ, nsmul_eq_mul, mul_neg]
  -- With `m = n - k`, it remains that `n (nᵐ - m nᵐ⁻¹) = k nᵐ` for `n = m + k`.
  generalize Fintype.card {x // x ∉ R} = m
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- **Forests with prescribed roots.** On `n` vertices, the spanning forests of the complete graph
rooted at a set `R` of `k` vertices number `k nⁿ⁻ᵏ⁻¹`, in the division-free form
`n · #forests = k nⁿ⁻ᵏ`, which also covers `k = n`. -/
theorem mul_card_rootedForests_top (R : Finset V) :
    Fintype.card V * #((⊤ : SimpleGraph V).rootedForests R) =
      #R * Fintype.card V ^ (Fintype.card V - #R) := by
  have h := natCast_mul_det_submatrix_lapMatrix_top ℤ R
  rw [det_submatrix_lapMatrix] at h
  exact_mod_cast h

/-- On `n` vertices, the spanning forests of the complete graph rooted at a set `R` of `k < n`
vertices number `k nⁿ⁻ᵏ⁻¹`. For `k = n` there is one such forest (`SimpleGraph.rootedForests_univ`),
while the formula, with its exponent truncated to `0`, would give `n`. -/
theorem card_rootedForests_top_of_ne_univ {R : Finset V} (hR : R ≠ univ) :
    #((⊤ : SimpleGraph V).rootedForests R) =
      #R * Fintype.card V ^ (Fintype.card V - #R - 1) := by
  have hlt : #R < Fintype.card V := (card_lt_iff_ne_univ R).mpr hR
  refine Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hlt) ?_
  rw [mul_card_rootedForests_top, mul_left_comm, mul_pow_sub_one (Nat.sub_ne_zero_of_lt hlt)]

/-- **Forests with a given number of roots.** On `n ≥ 1` vertices and for `k ≥ 1`, the spanning
forests of the complete graph rooted at a set of `k` vertices, summed over all such sets, number
`C(n - 1, k - 1) nⁿ⁻ᵏ`. -/
theorem sum_powersetCard_card_rootedForests_top [Nonempty V] {k : ℕ} (hk : k ≠ 0) :
    ∑ R ∈ univ.powersetCard k, #((⊤ : SimpleGraph V).rootedForests R) =
      (Fintype.card V - 1).choose (k - 1) * Fintype.card V ^ (Fintype.card V - k) := by
  have hchoose : Fintype.card V * (Fintype.card V - 1).choose (k - 1) =
      (Fintype.card V).choose k * k := by
    simpa only [Nat.sub_add_cancel Fintype.card_pos, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
      using Nat.add_one_mul_choose_eq (Fintype.card V - 1) (k - 1)
  refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V)) ?_
  calc Fintype.card V * ∑ R ∈ univ.powersetCard k, #((⊤ : SimpleGraph V).rootedForests R)
      = ∑ _ ∈ (univ : Finset V).powersetCard k, k * Fintype.card V ^ (Fintype.card V - k) := by
        rw [mul_sum]
        refine sum_congr rfl fun R hR ↦ ?_
        rw [mul_card_rootedForests_top, (mem_powersetCard.mp hR).2]
    _ = Fintype.card V *
          ((Fintype.card V - 1).choose (k - 1) * Fintype.card V ^ (Fintype.card V - k)) := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
        grind

/-- **Rooted trees.** On `n ≥ 1` vertices there are `nⁿ⁻¹` rooted trees: the spanning forests of
the complete graph rooted at a single vertex, which are its spanning trees
(`SimpleGraph.rootedForests_singleton`), summed over that vertex. -/
theorem sum_card_rootedForests_top_singleton [Nonempty V] :
    ∑ r : V, #((⊤ : SimpleGraph V).rootedForests {r}) =
      Fintype.card V ^ (Fintype.card V - 1) := by
  simpa [powersetCard_one] using sum_powersetCard_card_rootedForests_top (V := V) one_ne_zero

end SimpleGraph
