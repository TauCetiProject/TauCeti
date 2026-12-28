/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.MetricSpace.PartitionOfUnity

/-!
# Uniform approximation by finite partitions of unity

A continuous map `F` from a compact space `X` to a real normed space is uniformly
approximated by the finite convex combinations `x ↦ ∑ᶠ k, ρ k x • F k` of its own values at
finitely many points, with weights given by a partition of unity `ρ` indexed by those points.
This reduces statements about the uniform norm on `C(X, E)` to statements about finitely many
values. It is used, for example, to pass from Grothendieck's inequality for matrices to bounded
bilinear forms on spaces of continuous functions.

For scalar-valued families this gives `ContinuousMap.exists_partitionOfUnity_norm_sum_smul_sub_le`,
a uniform approximation of finitely many functions in `C(X, 𝕜)` by combinations of the
partition functions, and `PartitionOfUnity.norm_sum_smul_le_one` bounds the uniform norm of such
combinations with coefficients of norm at most one.

On a compact metrizable space, `ContinuousMap.exists_tendsto_sum_smul_eval` gives one sequence of
finite partitions along which every continuous map is the uniform limit of these combinations. On a
compact pseudometric space, `PartitionOfUnity.exists_forall_dist_lt` gives finite partitions with
arbitrarily small supports.
-/

public section

open Set Metric Filter Topology

/-- For every `δ > 0`, a compact pseudometric space has a partition of unity indexed by a finite set
of points, such that the function of the index `i` vanishes at distance at least `δ` from `i`. -/
theorem PartitionOfUnity.exists_forall_dist_lt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (ρ : PartitionOfUnity s X), ∀ i x, ρ i x ≠ 0 → dist (i : X) x < δ := by
  obtain ⟨s, -, hs⟩ := (isCompact_univ (X := X)).elim_nhds_subcover (ball · δ)
    fun x _ ↦ ball_mem_nhds x hδ
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s ↦ ball (i : X) δ) (fun _ ↦ isOpen_ball) (by simpa only [iUnion_subtype] using hs)
  exact ⟨s, ρ, fun i x hx ↦ (dist_comm _ _).trans_lt (hρ i (subset_closure hx))⟩

namespace ContinuousMap

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous map on a compact space is uniformly within `ε > 0` of the convex
combinations of its values at the points of a finite set `s`, weighted by a partition of unity
indexed by `s`. -/
theorem exists_partitionOfUnity_dist_finsum_smul_le (F : C(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (ρ : PartitionOfUnity s X),
      ∀ x, dist (∑ᶠ k, ρ k x • F k) (F x) ≤ ε := by
  -- Cover `X` by the open sets where `F` is within `ε` of its value at a point.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun k : X ↦ F ⁻¹' ball (F k) ε)
    (fun k ↦ isOpen_ball.preimage F.continuous)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self hε⟩)
  -- The tent functions around the points of `s`, normalised to sum to one.
  let g (k : s) : C(X, ℝ) := ⟨fun x ↦ max 0 (ε - dist (F k) (F x)), by fun_prop⟩
  have hg_apply : ∀ k x, g k x = max 0 (ε - dist (F k) (F x)) := fun _ _ ↦ rfl
  have hg : ∀ k x, 0 ≤ g k x := fun k x ↦ hg_apply k x ▸ le_max_left _ _
  have hpos : ∀ x, 0 < ∑ k, g k x := fun x ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact Finset.sum_pos' (fun j _ ↦ hg j x) ⟨⟨k, hk⟩, Finset.mem_univ _,
      lt_max_of_lt_right (sub_pos.2 (by simpa [dist_comm] using hxk))⟩
  have hsum : ∀ x, ∑ k, g k x / ∑ j, g j x = 1 := fun x ↦ by
    rw [← Finset.sum_div, div_self (hpos x).ne']
  let ρ : PartitionOfUnity s X :=
    { toFun := fun k ↦ ⟨fun x ↦ g k x / ∑ j, g j x,
        (g k).continuous.div (continuous_finsetSum _ fun j _ ↦ (g j).continuous)
          fun x ↦ (hpos x).ne'⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun k x ↦ div_nonneg (hg k x) (hpos x).le
      sum_eq_one' := fun x _ ↦ by rw [finsum_eq_sum_of_fintype]; exact hsum x
      sum_le_one' := fun x ↦ by rw [finsum_eq_sum_of_fintype]; exact (hsum x).le }
  have hρ_apply : ∀ k x, ρ k x = g k x / ∑ j, g j x := fun _ _ ↦ rfl
  refine ⟨s, ρ, fun x ↦ ?_⟩
  rw [← mem_closedBall]
  refine ρ.finsum_smul_mem_convex (g := fun k _ ↦ F k) (mem_univ x) (fun k hk ↦ ?_)
    (convex_closedBall (F x) ε)
  rw [hρ_apply, hg_apply] at hk
  rw [mem_closedBall]
  by_contra hgt
  exact hk (by rw [max_eq_left (by linarith [not_le.1 hgt]), zero_div])

/-- A finite family in `C(X, 𝕜)` is uniformly within `δ > 0` of the combinations
`∑ k, f i k • ρ k` of its values at the points of a finite set, for a partition of unity `ρ`
indexed by those points. -/
theorem exists_partitionOfUnity_norm_sum_smul_sub_le {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι]
    (f : ι → C(X, 𝕜)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (ρ : PartitionOfUnity s X), ∀ i,
      ‖∑ k : s, f i k • (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(X, 𝕜)) - f i‖ ≤ δ := by
  have := Fintype.ofFinite ι
  obtain ⟨s, ρ, hρ⟩ := (ContinuousMap.pi f).exists_partitionOfUnity_dist_finsum_smul_le hδ
  refine ⟨s, ρ, fun i ↦ (ContinuousMap.norm_le _ hδ.le).2 fun x ↦ ?_⟩
  have hx := (norm_le_pi_norm (∑ᶠ k, ρ k x • ContinuousMap.pi f k - ContinuousMap.pi f x) i).trans
    ((dist_eq_norm _ _).symm.trans_le (hρ x))
  simpa only [sub_apply, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousMap.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousMap.pi_eval,
    finsum_eq_sum_of_fintype, Pi.sub_apply, RCLike.real_smul_eq_coe_mul, mul_comm] using hx

/-- On a compact metrizable space, a continuous map is the uniform limit of the combinations
`∑ i : J n, ρ n i • x i` of its values on finite sets `J n`; the coefficient functions `ρ n i` are
the same for all maps. -/
theorem exists_tendsto_sum_smul_eval (K F : Type*) [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace.MetrizableSpace K] [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ∃ (J : ℕ → Finset K) (ρ : ∀ n, J n → C(K, ℝ)), ∀ x : C(K, F),
      Tendsto (fun n ↦ ∑ i : J n, ρ n i • const K (x i)) atTop (𝓝 x) := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  choose J ρ hρ using fun n : ℕ ↦
    PartitionOfUnity.exists_forall_dist_lt (X := K) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨J, fun n i ↦ ρ n i, fun x ↦ tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hx⟩ := uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ (dist_le (half_pos hε).le).2 (fun t ↦ ?_) |>.trans_lt
    (half_lt_self hε)⟩
  have hmem := (ρ n).finsum_smul_mem_convex (g := fun i _ ↦ x i) (mem_univ t)
    (fun i hi ↦ mem_closedBall.2 (hx ((hρ n i t hi).trans
      ((Nat.one_div_le_one_div hn).trans_lt hN))).le) (convex_closedBall (x t) (ε / 2))
  simpa [finsum_eq_sum_of_fintype] using hmem

end ContinuousMap

namespace PartitionOfUnity

variable {X 𝕜 κ : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜] [Fintype κ]

/-- For a finite partition of unity `ρ` and scalars `c k` of norm at most one, the continuous
function `∑ k, c k * ρ k` has uniform norm at most one. -/
theorem norm_sum_smul_le_one (ρ : PartitionOfUnity κ X) {c : κ → 𝕜} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖∑ k, c k • (⟨fun x ↦ (ρ k x : 𝕜), by fun_prop⟩ : C(X, 𝕜))‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul]
  calc ‖∑ k, c k * (ρ k x : 𝕜)‖ ≤ ∑ k, ‖c k * (ρ k x : 𝕜)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ρ k x := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ρ.nonneg k x)]
        exact mul_le_of_le_one_left (ρ.nonneg k x) (hc k)
    _ ≤ 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x

end PartitionOfUnity
