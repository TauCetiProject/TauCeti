/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# The geometry of barycentric subdivision cells

The tail-face barycenters give affine cells whose weights are ordered by the cell permutation.
Normalized differences of successive ordered weights recover the parameters of each cell, so
the cells embed and cover. Distinct cells can intersect only at points with a zero parameter
weight in each cell.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.21.
-/

public section

open Convexity Equiv Set
open scoped BigOperators

namespace TauCeti.BarycentricSubdivision

/-- A tail-face barycenter has equal weights on its vertices and zero elsewhere. -/
theorem weights_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1))) (k i : Fin (n + 1)) :
    (vertex π k).weights (π i) = if k ≤ i then ((n + 1 - k.val : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  rw [vertex_def, StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp [Finsupp.single_apply, Fin.card_Ici]

/-- A subdivision cell evaluates its weights by normalized prefix sums. -/
theorem weights_continuousAffineMapMk_vertex_apply {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i) =
      ∑ k ∈ Finset.Iic i, x.weights k * ((n + 1 - k.val : ℕ) : ℝ)⁻¹ := by
  rw [StdSimplex.continuousAffineMapMk_apply, StdSimplex.weights_affineMapMk_apply]
  simp only [weights_vertex_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp

/-- A subdivision cell lies in the region ordered by its indexing permutation. -/
theorem monotone_weights_continuousAffineMapMk_vertex {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) :
    Monotone (fun i ↦ (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i)) := by
  intro i j hij
  dsimp only
  rw [weights_continuousAffineMapMk_vertex_apply, weights_continuousAffineMapMk_vertex_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hij) fun k _ _ ↦
    mul_nonneg (x.weights_nonneg k) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Each barycentric subdivision simplex embeds in the original simplex. -/
theorem injective_continuousAffineMapMk_vertex {n : ℕ} (π : Perm (Fin (n + 1))) :
    Function.Injective (StdSimplex.continuousAffineMapMk (vertex π)) := by
  intro x y hxy
  have h (i : Fin (n + 1)) :
      ∑ j ∈ Finset.Iic i, x.weights j * ((n + 1 - j.val : ℕ) : ℝ)⁻¹ =
        ∑ j ∈ Finset.Iic i, y.weights j * ((n + 1 - j.val : ℕ) : ℝ)⁻¹ := by
    rw [← weights_continuousAffineMapMk_vertex_apply,
      ← weights_continuousAffineMapMk_vertex_apply, hxy]
  have he (i : Fin (n + 1)) : x.weights i = y.weights i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hi := h i
      rw [← Finset.insert_Iio, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)] at hi
      have hs :
          ∑ j ∈ Finset.Iio i, x.weights j * ((n + 1 - j.val : ℕ) : ℝ)⁻¹ =
            ∑ j ∈ Finset.Iio i, y.weights j * ((n + 1 - j.val : ℕ) : ℝ)⁻¹ := by
        exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Iio.1 hj)]
      rw [hs, add_left_inj] at hi
      exact mul_right_cancel₀ (inv_ne_zero (by exact_mod_cast Nat.sub_ne_zero_of_lt i.isLt)) hi
  ext i
  exact he i

private theorem sum_Iic_sub_previous {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (∑ k ∈ Finset.Iic i, (f k - if k = 0 then 0 else f (k - 1))) = f i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← Finset.insert_Iio, Finset.sum_insert (by simp)]
    by_cases hi : i = 0
    · subst i
      have hempty : Finset.Iio (0 : Fin (N + 1)) = ∅ := by
        ext k
        simp
      simp [hempty]
    · have hh := ih (i - 1) (by
        rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hi]
        have := Fin.pos_iff_ne_zero.2 hi
        omega)
      rw [Fin.Iic_sub_one_eq_Iio (Fin.pos_iff_ne_zero.2 hi)] at hh
      rw [ite_eq_right hi, hh]
      ring

/-- The region ordered by a permutation lies in the corresponding subdivision cell. -/
theorem mem_range_continuousAffineMapMk_vertex_of_monotone {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (hx : Monotone fun i ↦ x.weights (π i)) :
    x ∈ range (StdSimplex.continuousAffineMapMk (vertex π)) := by
  classical
  let f (i : Fin (n + 1)) := x.weights (π i)
  let d (i : Fin (n + 1)) : ℝ := f i - if i = 0 then 0 else f (i - 1)
  let w (i : Fin (n + 1)) : ℝ := (n + 1 - i.val : ℕ) * d i
  have hw_nonneg (i : Fin (n + 1)) : 0 ≤ w i := by
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold d
    split_ifs with hi
    · exact sub_nonneg.mpr (x.weights_nonneg _)
    · exact sub_nonneg.mpr (hx (by
        rw [Fin.le_def, Fin.val_sub_one_of_ne_zero hi]
        omega))
  have hw_eval (i : Fin (n + 1)) : w i * ((n + 1 - i.val : ℕ) : ℝ)⁻¹ = d i := by
    have hn : ((n + 1 - i.val : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.sub_ne_zero_of_lt i.isLt
    change (((n + 1 - i.val : ℕ) : ℝ) * d i) * _ = _
    rw [mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  have hw_forward (i : Fin (n + 1)) :
      ∑ k, w k * (vertex π k).weights (π i) = f i := by
    simp only [weights_vertex_apply, mul_ite, mul_zero, hw_eval]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun k : Fin (n + 1) ↦ k ≤ i) = Finset.Iic i := by
      ext k
      simp
    rw [hfilter]
    exact sum_Iic_sub_previous f i
  have weight_total (z : StdSimplex ℝ (Fin (n + 1))) : ∑ i, z.weights (π i) = 1 := by
    have hz := z.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hz
    exact (Equiv.sum_comp π (fun j ↦ z.weights j)).trans hz
  have hw_total : ∑ i, w i = 1 := by
    calc
      ∑ i, w i = ∑ i, ∑ j, w i * (vertex π i).weights (π j) := by
        simp only [← Finset.mul_sum, weight_total, mul_one]
      _ = ∑ j, ∑ i, w i * (vertex π i).weights (π j) := Finset.sum_comm
      _ = 1 := by simpa only [hw_forward] using weight_total x
  let y : StdSimplex ℝ (Fin (n + 1)) :=
    ⟨Finsupp.equivFunOnFinite.symm w, by
      intro i
      rw [Finsupp.coe_equivFunOnFinite_symm]
      exact hw_nonneg i, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa using hw_total⟩
  refine ⟨y, ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := π.surjective i
  rw [StdSimplex.continuousAffineMapMk_apply, StdSimplex.weights_affineMapMk_apply]
  simpa only [y, Finsupp.coe_equivFunOnFinite_symm, f] using hw_forward j

/-- The barycentric subdivision cells cover the original simplex. -/
theorem iUnion_range_continuousAffineMapMk_vertex {n : ℕ} :
    (⋃ π : Perm (Fin (n + 1)), range (StdSimplex.continuousAffineMapMk (vertex π))) =
      univ := by
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨Tuple.sort (fun i ↦ x.weights i), ?_⟩
  exact mem_range_continuousAffineMapMk_vertex_of_monotone _ x (Tuple.monotone_sort _)

/-- A point with positive weights maps to weights strictly ordered by the cell permutation. -/
theorem strictMono_weights_continuousAffineMapMk_vertex_of_pos {n : ℕ} (π : Perm (Fin (n + 1)))
    (x : StdSimplex ℝ (Fin (n + 1))) (hx : ∀ i, 0 < x.weights i) :
    StrictMono (fun i ↦ (StdSimplex.continuousAffineMapMk (vertex π) x).weights (π i)) := by
  intro i j hij
  dsimp only
  rw [weights_continuousAffineMapMk_vertex_apply, weights_continuousAffineMapMk_vertex_apply]
  exact Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.2 hij.le) (Finset.mem_Iic.2 le_rfl)
    (fun h ↦ hij.not_ge (Finset.mem_Iic.1 h))
    (mul_pos (hx j) (inv_pos.2 (by exact_mod_cast Nat.sub_pos_of_lt j.isLt)))
    (fun k _ _ ↦ mul_nonneg (x.weights_nonneg k) (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- The overlap of distinct subdivision cells pulls back to a point with a zero weight. -/
theorem not_all_weights_pos_of_mem_range_continuousAffineMapMk_vertex {n : ℕ}
    {π τ : Perm (Fin (n + 1))} (hπτ : π ≠ τ)
    (x : StdSimplex ℝ (Fin (n + 1)))
    (hx : StdSimplex.continuousAffineMapMk (vertex π) x ∈
      range (StdSimplex.continuousAffineMapMk (vertex τ))) :
    ¬ ∀ i, 0 < x.weights i := by
  obtain ⟨y, hy⟩ := hx
  intro hpos
  let z := StdSimplex.continuousAffineMapMk (vertex π) x
  have hmono : Monotone (fun i ↦ z.weights (τ i)) := by
    dsimp only [z]
    rw [← hy]
    exact monotone_weights_continuousAffineMapMk_vertex τ y
  have hstrict : StrictMono (fun i ↦ z.weights (π i)) :=
    strictMono_weights_continuousAffineMapMk_vertex_of_pos π x hpos
  have he : (fun i ↦ z.weights (π i)) = (fun i ↦ z.weights (τ i)) :=
    Tuple.unique_monotone hstrict.monotone hmono
  have hz : Function.Injective (fun i ↦ z.weights i) := by
    rintro i j h
    obtain ⟨i, rfl⟩ := π.surjective i
    obtain ⟨j, rfl⟩ := π.surjective j
    exact congrArg π (hstrict.injective h)
  exact hπτ (Equiv.ext fun i ↦ hz (congrFun he i))

end TauCeti.BarycentricSubdivision
