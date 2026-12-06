/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Approximation.KolmogorovWidth

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Volume

/-!
# The product inequality for the weak greedy algorithm

In a real inner product space, the errors `σ_n = TauCeti.greedyError K g n` of a weak greedy
sequence `g` for a bounded set `K` with constant `γ > 0` are controlled by the Kolmogorov widths
`d_m = TauCeti.kolmogorovWidth K m` through the product inequality of DeVore, Petrova and
Wojtaszczyk: for `N ≥ 0` and `m ≤ k`,

`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`.

It is the comparison between greedy errors and widths behind the greedy rates of Cohen and
DeVore: taking `N = 0` and using that the greedy errors are nonincreasing turns it into bounds of
`σ_n` by powers of `d_0` and `d_m`, through which polynomial and exponential decay of the widths
transfers to the greedy errors.

The proof projects the `k` greedy elements `g_(N+1), …, g_(N+k)` onto the orthogonal complement
of the greedy space `V_(N+1)`. The Gram–Schmidt vectors of the projected family are at least as
long as the distances `dist(g_(N+i), V_(N+i)) ≥ γ σ_(N+i)`, the projected vectors have norm at most
`σ_(N+1)`, and they lie within distance `d_m + ε` of the projection of a subspace of rank at most
`m`. The volume bound `InnerProductSpace.prod_norm_gramSchmidt_sq_le` then gives the inequality
with `d_m + ε`, and `ε → 0` gives it with `d_m`.

## Main results

* `TauCeti.prod_greedyError_sq_le`: the product inequality.

## References

* R. DeVore, G. Petrova and P. Wojtaszczyk, *Greedy algorithms for reduced bases in Banach
  spaces*, Constructive Approximation 37 (2013), 455–466.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), Theorem 8.3, (8.21), p. 138.
-/

public section

open Filter Metric Set Submodule InnerProductSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Project the terms `g (n₀ + i)` of a sequence onto the orthogonal complement of the greedy space
`V_(n₀)`. The distance from `g (n₀ + i)` to the greedy space `V_(n₀ + i)` is at most the norm of
the `i`-th Gram–Schmidt vector of the projected family: that vector differs from `g (n₀ + i)` by
the projection of `g (n₀ + i)` to `V_(n₀)` plus a combination of the earlier projected terms, all of
which lie in `V_(n₀ + i)`. -/
private theorem infDist_greedySpace_le_norm_gramSchmidt (g : ℕ → V) (n₀ : ℕ) {k : ℕ}
    (i : Fin k) :
    infDist (g (n₀ + i)) (greedySpace g (n₀ + i) : Set V) ≤
      ‖gramSchmidt ℝ (fun j : Fin k ↦ (greedySpace g n₀)ᗮ.starProjection (g (n₀ + j))) i‖ := by
  set U := greedySpace g n₀
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (n₀ + j))
  have hU : U ≤ greedySpace g (n₀ + i) := monotone_greedySpace g (Nat.le_add_right _ _)
  -- The Gram–Schmidt step subtracts from `h i` a vector `y` in the span of the earlier `h j`.
  set y := h i - gramSchmidt ℝ h i
  have hy : y ∈ span ℝ (h '' Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ h i]
    have hsum := gramSchmidt_def ℝ h i
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at hsum
    rw [show y = _ from hsum.symm]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    exact span_mono (singleton_subset_iff.2 (mem_image_of_mem _ (Finset.mem_Iio.1 hj)))
      (starProjection_apply_mem (𝕜 := ℝ) (ℝ ∙ gramSchmidt ℝ h j) (h i))
  have hspan : span ℝ (h '' Iio i) ≤ greedySpace g (n₀ + i) := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [h, starProjection_orthogonal_val]
    exact sub_mem (mem_greedySpace_of_lt (by simpa using hj))
      (hU (starProjection_apply_mem U _))
  have hmem : U.starProjection (g (n₀ + i)) + y ∈ greedySpace g (n₀ + i) :=
    add_mem (hU (starProjection_apply_mem U _)) (hspan hy)
  refine (infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [dist_eq_norm]
  congr 1
  simp only [y, h, starProjection_orthogonal_val]
  abel

/-- The product inequality with `d_m` replaced by any `c` such that some subspace `H` of rank at
most `m` is within distance less than `c` of every point of `K`. -/
private theorem prod_greedyError_sq_le_of_forall_infDist_lt {K : Set V}
    (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → V} (hg : IsWeakGreedy K γ g)
    (N : ℕ) {k m : ℕ} (hmk : m ≤ k) {H : Submodule ℝ V} (hH : Module.rank ℝ H ≤ m) {c : ℝ}
    (hHK : ∀ v ∈ K, infDist v (H : Set V) < c) :
    ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m)) := by
  have hg' := isWeakGreedy_iff.1 hg
  set U := greedySpace g (N + 1)
  -- Project `g (N + 1 + i)` onto the orthogonal complement of `V_(N+1)`.
  set h : Fin k → V := fun j ↦ Uᗮ.starProjection (g (N + 1 + j))
  set P := (Uᗮ.starProjection : V →ₗ[ℝ] V)
  -- The Gram–Schmidt vectors of `h` are at least `γ σ_(N+1+i)` long.
  have hlow : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
      ∏ i, ‖gramSchmidt ℝ h i‖ ^ 2 := by
    have hprod : γ ^ (2 * k) * ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 =
        ∏ i : Fin k, (γ * greedyError K g (N + 1 + i)) ^ 2 := by
      simp [mul_pow, Finset.prod_mul_distrib, pow_mul]
    rw [hprod]
    gcongr with i
    · exact mul_nonneg hγ.le (greedyError_nonneg _ _ _)
    · exact ((hg' _).2).trans (infDist_greedySpace_le_norm_gramSchmidt g (N + 1) i)
  -- The projected vectors have norm at most `σ_(N+1)`.
  have ha (i : Fin k) : ‖h i‖ ≤ greedyError K g (N + 1) := by
    simp only [h, starProjection_orthogonal_val, ← dist_eq_norm, dist_starProjection_eq_infDist]
    exact infDist_le_greedyError hK (hg' _).1 g (N + 1)
  -- They lie within distance `c` of the projection of `H`, of rank at most `m`.
  have hb (i : Fin k) : infDist (h i) (H.map P : Set V) ≤ c := by
    obtain ⟨w, hw, hdist⟩ := (infDist_lt_iff ⟨0, H.zero_mem⟩).1 (hHK _ (hg' (N + 1 + i)).1)
    refine (infDist_le_dist_of_mem (mem_map_of_mem hw)).trans (le_of_lt ?_)
    refine lt_of_le_of_lt ?_ hdist
    rw [dist_eq_norm, dist_eq_norm,
      show h i - P w = Uᗮ.starProjection (g (N + 1 + i) - w) by simp [h, P, map_sub]]
    exact norm_starProjection_apply_le _ _
  have hvol := prod_norm_gramSchmidt_sq_le hmk h ((rank_map_le P H).trans hH) ha hb
  have hγk : 0 < γ ^ (2 * k) := pow_pos hγ _
  rw [← le_div_iff₀' hγk] at hlow
  refine (hlow.trans (div_le_div_of_nonneg_right hvol hγk.le)).trans_eq ?_
  simp only [inv_pow]
  ring

/-- **The product inequality** of DeVore, Petrova and Wojtaszczyk. In a real inner product space,
for a weak greedy sequence with constant `γ > 0` for a bounded set `K`, every `N` and every
`m ≤ k`,
`∏_{i=1}^k σ_(N+i)² ≤ γ^(-2k) (k/m)^m (k/(k-m))^(k-m) σ_(N+1)^(2m) d_m^(2(k-m))`. -/
theorem prod_greedyError_sq_le {K : Set V} (hK : Bornology.IsBounded K) {γ : ℝ} (hγ : 0 < γ)
    {g : ℕ → V} (hg : IsWeakGreedy K γ g) (N : ℕ) {k m : ℕ} (hmk : m ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 ≤
      γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
        greedyError K g (N + 1) ^ (2 * m) * kolmogorovWidth K m ^ (2 * (k - m)) := by
  have hLHS : ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 =
      ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ greedyError K g (N + 1 + i) ^ 2),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    simp only [add_comm 1, add_assoc]
  -- The inequality holds with any `c > d_m` in place of `d_m`; let `c` decrease to `d_m`.
  have hc (c : ℝ) (hc : kolmogorovWidth K m < c) :
      ∏ i : Fin k, greedyError K g (N + 1 + i) ^ 2 ≤
        γ⁻¹ ^ (2 * k) * (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) *
          greedyError K g (N + 1) ^ (2 * m) * c ^ (2 * (k - m)) := by
    obtain ⟨H, hH, hHK⟩ := exists_forall_infDist_lt_of_kolmogorovWidth_lt hK hc
    exact prod_greedyError_sq_le_of_forall_infDist_lt hK hγ hg N hmk hH hHK
  rw [hLHS]
  exact ge_of_tendsto (((by fun_prop : Continuous fun c : ℝ ↦ γ⁻¹ ^ (2 * k) *
      (((k : ℝ) / m) ^ m * ((k : ℝ) / (k - m)) ^ (k - m)) * greedyError K g (N + 1) ^ (2 * m) *
        c ^ (2 * (k - m))).tendsto _).mono_left (nhdsWithin_le_nhds (s := Ioi _)))
    (eventually_nhdsWithin_of_forall fun c hc' ↦ hc c (mem_Ioi.1 hc'))

end TauCeti
