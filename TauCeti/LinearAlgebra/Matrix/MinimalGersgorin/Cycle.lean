/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MinimalGersgorin.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.GroupTheory.Perm.Cycle.Induction

/-!
# Minimal Geršgorin sets for a single cycle

Suppose the only allowed off-diagonal entries are along a cycle through all indices.
The product of weighted Geršgorin radii is independent of the positive weights.
The minimal Geršgorin set is exactly the lemniscate region where the product of distances
to the diagonal entries is at most that invariant product. On the frontier the two
products agree. In particular, if any cycle entry vanishes, the region reduces to the
points at distance zero from a diagonal entry.

This gives the cyclic example of R. S. Varga, *Minimal Gerschgorin sets*, Pacific J. Math.
15 (1965), 719–729, (27)–(30), allowing an arbitrary product in place of one.
-/

public section

open Finset

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup K]
  {A : Matrix n n K} {c : Equiv.Perm n}

private theorem sum_erase_norm_mul_of_single {i k : n} (hk : k ≠ i)
    (hA : ∀ j, j ≠ i → j ≠ k → A i j = 0) (x : n → ℝ) :
    ∑ j ∈ univ.erase i, ‖A i j‖ * x j = ‖A i k‖ * x k := by
  refine sum_eq_single_of_mem k (mem_erase.mpr ⟨hk, mem_univ _⟩) ?_
  intro j hj hji
  simp [hA j (ne_of_mem_erase hj) hji]

/-- If the off-diagonal entries are supported on a fixed-point-free permutation,
the weighted radii multiply to the product of the norms along the permutation.
The weights need only be nonzero for this identity. -/
theorem prod_weightedRowRadius_of_perm (hfix : ∀ i, c i ≠ i)
    (hA : ∀ i j, j ≠ i → j ≠ c i → A i j = 0) {x : n → ℝ} (hx : ∀ i, x i ≠ 0) :
    ∏ i, ((∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i) = ∏ i, ‖A i (c i)‖ := by
  simp only [fun i ↦ sum_erase_norm_mul_of_single (hfix i) (hA i), prod_div_distrib,
    prod_mul_distrib, Equiv.prod_comp c x]
  exact mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr fun i _ ↦ hx i)

variable [Nontrivial n]

/-- For a matrix supported on the diagonal and a single spanning cycle, the minimal
Geršgorin set is the closed lemniscate region determined by that cycle. -/
theorem minimalGersgorinSet_eq_of_isCycleOn (hc : c.IsCycleOn Set.univ)
    (hA : ∀ i j, j ≠ i → j ≠ c i → A i j = 0) :
    A.minimalGersgorinSet = {z | ∏ i, ‖z - A i i‖ ≤ ∏ i, ‖A i (c i)‖} := by
  have hfix (i : n) := hc.apply_ne Set.nontrivial_univ (Set.mem_univ i)
  ext z
  simp only [Set.mem_ofPred]
  constructor
  · intro hz
    obtain ⟨v, hv, hv₀, hrow⟩ := mem_minimalGersgorinSet_iff_exists_nonneg.mp hz
    simp only [fun i ↦ sum_erase_norm_mul_of_single (hfix i) (hA i)] at hrow
    by_cases hd : ∀ i, 0 < ‖z - A i i‖
    · -- Away from the centres, positivity propagates around the whole cycle.
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv₀
      have hpos (i : n) : 0 < v i := by
        refine hc.induction (p := fun j ↦ 0 < v j) Set.finite_univ (Set.mem_univ k)
          (lt_of_le_of_ne (hv k) hk.symm) ?_ (Set.mem_univ i)
        intro j _ hj
        exact pos_of_mul_pos_right ((mul_pos (hd j) hj).trans_le (hrow j)) (norm_nonneg _)
      have hp := prod_le_prod₀ (s := univ) (fun i _ ↦ mul_nonneg (norm_nonneg _) (hv i))
        (fun i _ ↦ hrow i)
      rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp c v] at hp
      exact le_of_mul_le_mul_right hp (prod_pos fun i _ ↦ hpos i)
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [prod_eq_zero (f := fun j ↦ ‖z - A j j‖) (mem_univ i) (hi.antisymm (norm_nonneg _))]
    exact prod_nonneg fun _ _ ↦ norm_nonneg _
  · intro hz
    refine mem_minimalGersgorinSet.mpr fun x hx ↦ ?_
    rw [← prod_weightedRowRadius_of_perm hfix hA (fun i ↦ (hx i).ne')] at hz
    have hr (i : n) : 0 ≤ (∑ j ∈ univ.erase i, ‖A i j‖ * x j) / x i :=
      div_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hx j).le) (hx i).le
    -- Compare individual factors via the identity permutation, allowing zero radii.
    obtain ⟨i, -, hi⟩ := exists_mul_le_mul_of_prod_le_prod (σ := id)
      (fun _ h ↦ h) Function.injective_id.injOn univ_nonempty (fun _ _ ↦ norm_nonneg _)
      (fun i _ ↦ hr i) hz
    exact ⟨i, (le_div_iff₀ (hx i)).mp ((mul_self_le_mul_self_iff (norm_nonneg _) (hr i)).mpr hi)⟩

/-- On the frontier of the minimal Geršgorin set of a matrix supported on the diagonal
and a spanning cycle, the product of distances to the diagonal entries equals the product
of the cycle norms. -/
theorem prod_norm_sub_diag_eq_of_mem_frontier_minimalGersgorinSet
    (hc : c.IsCycleOn Set.univ) (hA : ∀ i j, j ≠ i → j ≠ c i → A i j = 0)
    {z : K} (hz : z ∈ frontier A.minimalGersgorinSet) :
    ∏ i, ‖z - A i i‖ = ∏ i, ‖A i (c i)‖ := by
  rw [minimalGersgorinSet_eq_of_isCycleOn hc hA] at hz
  exact frontier_le_subset_eq (f := fun w ↦ ∏ i, ‖w - A i i‖) (by fun_prop)
    continuous_const hz

end Matrix
