/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Inclusion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact inclusions of Hölder spaces need finite-dimensional values

Let `A` be a compact chart atlas of a nonempty manifold `M` and `F = ℓ²(ℕ, ℝ)`. The constant maps
`u_n` with value the `n`th unit vector `eₙ` of `ℓ²` have `C^{k,α}_A` norm `1`
(`Examples.HolderInfiniteDim.norm_constUnit`) and pairwise finite-atlas `C^k` distance `√2`
(`Examples.HolderInfiniteDim.finiteAtlasSeminorm_constUnit_sub`), which is also their distance
in every `C^{k,β}_A(M, ℓ²)` (`Examples.HolderInfiniteDim.norm_constUnit_sub`). So no
subsequence converges, and for `β ≤ α` the inclusion `C^{k,α}_A(M, ℓ²) → C^{k,β}_A(M, ℓ²)` is
not a compact operator (`Examples.HolderInfiniteDim.not_isCompactOperator_inclusionL`): the
compactness of the inclusion for `β < α` needs finite-dimensional values.

The computation rests on the norm of a constant map: for nonempty `M`, the constant map with value
`c` has `C^{k,α}_A` norm and finite-atlas `C^k` norm `‖c‖`
(`TauCeti.CompactChartAtlas.CkHolderSpace.norm_const`, `ContMDiffMap.finiteAtlasSeminorm_const`).
-/

public section

open Set Filter Topology
open scoped Manifold NNReal lp

namespace TauCeti.Examples.HolderInfiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (A : CompactChartAtlas I M) (k : ℕ) (α : ℝ≥0) [IsManifold I k M]

/-- The `n`th unit vector of `ℓ²(ℕ, ℝ)`. -/
noncomputable abbrev unitVec (n : ℕ) : ℓ²(ℕ, ℝ) := lp.single 2 n (1 : ℝ)

/-- Distinct unit vectors of `ℓ²(ℕ, ℝ)` are at distance `√2`. -/
theorem norm_unitVec_sub {n m : ℕ} (hnm : n ≠ m) : ‖unitVec n - unitVec m‖ = √2 := by
  have h := norm_sub_sq_real (unitVec n) (unitVec m)
  have hinner : inner ℝ (unitVec n) (unitVec m) = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne 2 m _ hnm, inner_zero_right]
  rw [hinner, lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_one] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]
  norm_num

/-- The constant map `u_n` with value the `n`th unit vector of `ℓ²(ℕ, ℝ)`. -/
noncomputable def constUnit (n : ℕ) : A.CkHolderSpace k α ℓ²(ℕ, ℝ) :=
  CompactChartAtlas.CkHolderSpace.const A k α (unitVec n)

/-- **The maps `u_n` have norm `1`** in `C^{k,α}_A(M, ℓ²)`. -/
theorem norm_constUnit [Nonempty M] (n : ℕ) : ‖constUnit A k α n‖ = 1 := by
  rw [constUnit, CompactChartAtlas.CkHolderSpace.norm_const, lp.norm_single (by norm_num),
    norm_one]

/-- **The maps `u_n` are pairwise at finite-atlas `C^k` distance `√2`.** -/
theorem finiteAtlasSeminorm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (CompactChartAtlas.CkHolderSpace.toContMDiffMap A k α ℓ²(ℕ, ℝ)
        (constUnit A k α n - constUnit A k α m)) = √2 := by
  rw [constUnit, constUnit, CompactChartAtlas.CkHolderSpace.const_sub,
    CompactChartAtlas.CkHolderSpace.toContMDiffMap_const,
    ContMDiffMap.finiteAtlasSeminorm_const
      (fun y ↦ (A.interior_cover y).imp fun _ ⟨hy, hyK⟩ ↦ ⟨hy, interior_subset hyK⟩),
    norm_unitVec_sub hnm]

/-- The maps `u_n` are pairwise at distance `√2` in `C^{k,β}_A(M, ℓ²)` for every `β`. -/
theorem norm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ‖constUnit A k α n - constUnit A k α m‖ = √2 := by
  rw [constUnit, constUnit, CompactChartAtlas.CkHolderSpace.const_sub,
    CompactChartAtlas.CkHolderSpace.norm_const, norm_unitVec_sub hnm]

/-- **The inclusion `C^{k,α}_A(M, ℓ²) → C^{k,β}_A(M, ℓ²)` is not compact** on a nonempty manifold,
for any `β ≤ α`: the images of the bounded sequence `u_n` are pairwise at distance `√2`. -/
theorem not_isCompactOperator_inclusionL [Nonempty M] {β : ℝ≥0} (hβα : β ≤ α) :
    ¬ IsCompactOperator (CompactChartAtlas.CkHolderSpace.inclusionL A k ℓ²(ℕ, ℝ) hβα) := by
  rintro ⟨K, hK, hK0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hK0
  -- The points `(ε / 2) • u_n` lie in the ball, so their images lie in `K`.
  set v : ℕ → A.CkHolderSpace k β ℓ²(ℕ, ℝ) := fun n ↦
    CompactChartAtlas.CkHolderSpace.inclusionL A k ℓ²(ℕ, ℝ) hβα ((ε / 2) • constUnit A k α n)
  have hvK (n : ℕ) : v n ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_constUnit, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith)
  have hv (n : ℕ) : v n = (ε / 2) • constUnit A k β n := by
    simp only [v, constUnit, map_smul, CompactChartAtlas.CkHolderSpace.inclusionL_const]
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hvK
  have hdist : Tendsto (fun n ↦ dist (v (φ n)) (v (φ (n + 1)))) atTop (𝓝 0) := by
    simpa using (hlim.dist (hlim.comp (tendsto_add_atTop_nat 1)))
  have hconst (n : ℕ) : dist (v (φ n)) (v (φ (n + 1))) = ε / 2 * √2 := by
    rw [dist_eq_norm, hv, hv, ← smul_sub, norm_smul,
      norm_constUnit_sub A k β (hφ.injective.ne (Nat.succ_ne_self n).symm), Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  simp only [hconst, tendsto_const_nhds_iff] at hdist
  have : 0 < ε / 2 * √2 := by positivity
  exact this.ne' hdist

end TauCeti.Examples.HolderInfiniteDim
