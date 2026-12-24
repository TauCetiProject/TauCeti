/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Fin.PartialSums

/-!
# The geometry of barycentric subdivision cells

A point belongs to a subdivision cell exactly when its weights are nondecreasing in the
cell permutation order. The coverage and boundary-only overlaps give the geometry for
subdivision additivity of Lipschitz simplex volume counted with multiplicity.

See also
`barycentricSubdivisionRealizationMap_orderedSubdivisionPoint` in
`AbstractSimplicialComplex.BarycentricSubdivision`
and `AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_surjective` for the analogous
construction on simplicial-complex realizations.

## References

* A. Hatcher, *Algebraic Topology*, §2.1, Exercise 24 and proof of Proposition 2.21, step (1).
-/

public section

open Convexity Equiv Set
open scoped BigOperators

namespace TauCeti.BarycentricSubdivision

/-- Permuting the vertices of the standard simplex carries the subdivision cell of `π` to that of
`τ * π`. -/
theorem vertex_mul {n : ℕ} (τ π : Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    vertex (τ * π) k = (vertex π k).map τ := by
  rw [vertex_def, vertex_def, ← Equiv.coe_toEmbedding τ, StdSimplex.map_subBarycenter]
  congr 1
  rw [Finset.map_map, Perm.mul_def, Equiv.trans_toEmbedding]

/-- A tail-face barycenter has equal weights on its vertices and zero elsewhere. -/
@[simp] theorem weights_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1))) (k i : Fin (n + 1)) :
    (vertex π k).weights (π i) = if k ≤ i then ((n + 1 - k.val : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  rw [vertex_def, StdSimplex.weights_subBarycenter, FunLike.coe_sum, Finset.sum_apply]
  simp [Finsupp.single_apply, Fin.card_Ici]

/-- The size of the tail face from `k`, as a real number, is positive. -/
private theorem natCast_sub_pos {n : ℕ} (k : Fin (n + 1)) :
    (0 : ℝ) < ((n + 1 - k.val : ℕ) : ℝ) := by
  exact_mod_cast Nat.sub_pos_of_lt k.isLt

/-- Parameter weights divided by the sizes of the corresponding tail faces. -/
private noncomputable def scaledWeights {n : ℕ} (w : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  w k * ((n + 1 - k.val : ℕ) : ℝ)⁻¹

private theorem sum_mul_weights_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1)))
    (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ k, w k * (vertex π k).weights (π i) = ∑ k ∈ Finset.Iic i, scaledWeights w k := by
  simp only [weights_vertex_apply, mul_ite, mul_zero, scaledWeights]
  rw [← Finset.sum_filter, Finset.filter_ge_eq_Iic]

/-- A subdivision cell evaluates its weights by normalized prefix sums. -/
@[simp high] theorem weights_affineMapMk_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (StdSimplex.affineMapMk (vertex π) x).weights (π i) =
      ∑ k ∈ Finset.Iic i, x.weights k * ((n + 1 - k.val : ℕ) : ℝ)⁻¹ := by
  simp only [StdSimplex.weights_affineMapMk_apply, sum_mul_weights_vertex_apply, scaledWeights]

private theorem weights_continuousAffineMapMk_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i) =
      partialSumsLinearEquiv ℝ (n + 1) (scaledWeights x.weights) i := by
  rw [StdSimplex.continuousAffineMapMk_apply, StdSimplex.weights_affineMapMk_apply,
    sum_mul_weights_vertex_apply, partialSumsLinearEquiv_apply_eq_sum_Iic]

/-- Consecutive cell weights differ by the scaled parameter weight at the successor. -/
private theorem weights_continuousAffineMapMk_vertex_succ {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (i : Fin n) :
    (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i.succ) =
      (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i.castSucc) +
        scaledWeights x.weights i.succ := by
  simp only [weights_continuousAffineMapMk_vertex_apply, partialSumsLinearEquiv_apply,
    ← Fin.succ_castSucc, Fin.partialSum_succ]

/-- A subdivision cell lies in the region ordered by its indexing permutation. -/
theorem monotone_weights_continuousAffineMapMk_vertex {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) :
    Monotone (fun i ↦ (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i)) := by
  refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
  rw [weights_continuousAffineMapMk_vertex_succ, le_add_iff_nonneg_right, scaledWeights]
  exact mul_nonneg (x.weights_nonneg _) (inv_nonneg.mpr (natCast_sub_pos _).le)

/-- Each barycentric subdivision simplex embeds in the original simplex. -/
theorem continuousAffineMapMk_vertex_injective {n : ℕ} (π : Perm (Fin (n + 1))) :
    Function.Injective (StdSimplex.continuousAffineMapMk (vertex π)) := by
  intro x y hxy
  have he : scaledWeights x.weights = scaledWeights y.weights := by
    apply (partialSumsLinearEquiv ℝ (n + 1)).injective
    funext i
    simpa only [weights_continuousAffineMapMk_vertex_apply] using
      congrArg (fun z : StdSimplex ℝ (Fin (n + 1)) ↦ z.weights (π i)) hxy
  ext i
  have hi := congrFun he i
  rw [scaledWeights, scaledWeights] at hi
  exact mul_right_cancel₀ (inv_ne_zero (natCast_sub_pos i).ne') hi

private theorem mem_range_of_monotone {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (hx : Monotone fun i ↦ x.weights (π i)) :
    x ∈ range (StdSimplex.continuousAffineMapMk (vertex π)) := by
  classical
  let f (i : Fin (n + 1)) := x.weights (π i)
  let d := (partialSumsLinearEquiv ℝ (n + 1)).symm f
  let w (i : Fin (n + 1)) : ℝ := ((n + 1 - i.val : ℕ) : ℝ) * d i
  have hd (i : Fin (n + 1)) : 0 ≤ d i := by
    dsimp only [d]
    rw [partialSumsLinearEquiv_symm_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [f]
    · simpa [f, sub_nonneg] using hx j.castSucc_lt_succ.le
  have hw_nonneg (i : Fin (n + 1)) : 0 ≤ w i := mul_nonneg (Nat.cast_nonneg _) (hd i)
  have hw_eval : scaledWeights w = d := funext fun i ↦ by
    simp only [scaledWeights, w, mul_right_comm, mul_inv_cancel₀ (natCast_sub_pos i).ne',
      one_mul]
  have hw_forward (i : Fin (n + 1)) : ∑ k, w k * (vertex π k).weights (π i) = f i := by
    rw [sum_mul_weights_vertex_apply, hw_eval, ← partialSumsLinearEquiv_apply_eq_sum_Iic]
    exact congrFun ((partialSumsLinearEquiv ℝ (n + 1)).apply_symm_apply f) i
  have wt (z : StdSimplex ℝ (Fin (n + 1))) : ∑ i, z.weights (π i) = 1 :=
    (Equiv.sum_comp π (fun j ↦ z.weights j)).trans z.total_of_fintype
  have hw_total : ∑ i, w i = 1 := by
    calc
      ∑ i, w i = ∑ i, ∑ j, w i * (vertex π i).weights (π j) := by
        simp only [← Finset.mul_sum, wt, mul_one]
      _ = ∑ j, ∑ i, w i * (vertex π i).weights (π j) := Finset.sum_comm
      _ = 1 := by simpa only [hw_forward] using wt x
  obtain ⟨y, hy⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hw_nonneg, hw_total⟩
  refine ⟨y, ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := π.surjective i
  rw [StdSimplex.continuousAffineMapMk_apply, StdSimplex.weights_affineMapMk_apply]
  simpa only [← congrFun hy, Function.comp_apply, f] using hw_forward j

/-- A point belongs to a subdivision cell exactly when its permuted weights are nondecreasing. -/
@[simp] theorem exists_affineMapMk_vertex_eq_iff {n : ℕ}
    (π : Perm (Fin (n + 1))) (x : StdSimplex ℝ (Fin (n + 1))) :
    (∃ y : StdSimplex ℝ (Fin (n + 1)), StdSimplex.affineMapMk (vertex π) y = x) ↔
      Monotone (fun i ↦ x.weights (π i)) := by
  constructor
  · rintro ⟨y, rfl⟩
    simpa only [StdSimplex.continuousAffineMapMk_apply] using
      monotone_weights_continuousAffineMapMk_vertex π y
  · intro h
    obtain ⟨y, hy⟩ := mem_range_of_monotone π x h
    exact ⟨y, (StdSimplex.continuousAffineMapMk_apply _ _).symm.trans hy⟩

/-- Range membership in the continuous affine cell is the same ordered-weight criterion. -/
theorem mem_range_continuousAffineMapMk_vertex_iff {n : ℕ}
    (π : Perm (Fin (n + 1))) (x : StdSimplex ℝ (Fin (n + 1))) :
    x ∈ range (StdSimplex.continuousAffineMapMk (vertex π)) ↔
      Monotone (fun i ↦ x.weights (π i)) := by simp

/-- The barycentric subdivision cells cover the original simplex. -/
theorem iUnion_range_continuousAffineMapMk_vertex {n : ℕ} :
    (⋃ π : Perm (Fin (n + 1)), range (StdSimplex.continuousAffineMapMk (vertex π))) =
      univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨Tuple.sort (fun i ↦ x.weights i), ?_⟩
  exact (mem_range_continuousAffineMapMk_vertex_iff _ x).2 (Tuple.monotone_sort _)

/-- Cell weights increase strictly exactly when each successor parameter weight is positive. -/
theorem strictMono_weights_continuousAffineMapMk_vertex_iff {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) :
    StrictMono (fun i ↦ (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i)) ↔
      ∀ i : Fin n, 0 < x.weights i.succ := by
  rw [Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i ↦ ?_
  rw [weights_continuousAffineMapMk_vertex_succ, lt_add_iff_pos_right, scaledWeights]
  exact mul_pos_iff_of_pos_right (inv_pos.2 (natCast_sub_pos _))

/-- An overlap with a distinct subdivision cell forces a successor weight to vanish. -/
theorem exists_weights_succ_eq_zero_of_mem_range_continuousAffineMapMk_vertex {n : ℕ}
    {π τ : Perm (Fin (n + 1))} (hπτ : π ≠ τ)
    (x : StdSimplex ℝ (Fin (n + 1)))
    (hx : StdSimplex.continuousAffineMapMk (vertex π) x ∈
      range (StdSimplex.continuousAffineMapMk (vertex τ))) :
    ∃ i : Fin n, x.weights i.succ = 0 := by
  by_contra! hpos
  let z := StdSimplex.continuousAffineMapMk (vertex π) x
  have hmono : Monotone (fun i ↦ z.weights (τ i)) :=
    (mem_range_continuousAffineMapMk_vertex_iff τ z).1 hx
  have hstrict : StrictMono (fun i ↦ z.weights (π i)) :=
    (strictMono_weights_continuousAffineMapMk_vertex_iff π x).2
      (fun i ↦ lt_of_le_of_ne (x.weights_nonneg i.succ) (hpos i).symm)
  have he : (fun i ↦ z.weights (π i)) = (fun i ↦ z.weights (τ i)) :=
    Tuple.unique_monotone hstrict.monotone hmono
  have hz : Function.Injective (fun i ↦ z.weights i) :=
    hstrict.injective.of_comp_right π.surjective
  exact hπτ (Equiv.ext fun i ↦ hz (congrFun he i))

end TauCeti.BarycentricSubdivision
