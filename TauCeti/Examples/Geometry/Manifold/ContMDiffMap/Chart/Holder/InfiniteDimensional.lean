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

Let `A` be a compact chart atlas of a nonempty manifold `M` and `F = ℓ²` (real). The constant maps
`u_n` with value the `n`th unit vector `eₙ` of `ℓ²` have `C^{k,α}_A` norm `1`
(`Examples.HolderInfiniteDim.norm_constUnit`) and pairwise finite-atlas `C^k` distance `√2`
(`Examples.HolderInfiniteDim.finiteAtlasSeminorm_constUnit_sub`), which is also their distance
in every `C^{k,β}_A(M, ℓ²)` (`Examples.HolderInfiniteDim.norm_constUnit_sub`). So no
subsequence converges, and for `β ≤ α` the inclusion `C^{k,α}_A(M, ℓ²) → C^{k,β}_A(M, ℓ²)` is
not a compact operator (`Examples.HolderInfiniteDim.not_isCompactOperator_inclusionL`): the
compactness of the inclusion for `β < α` needs finite-dimensional values.

The computation rests on the norm of a constant map: for nonempty `M`, the constant map with value
`c` has `C^{k,α}_A` norm and finite-atlas `C^k` norm `‖c‖`
(`Examples.HolderInfiniteDim.norm_constCkHolder`,
`Examples.HolderInfiniteDim.finiteAtlasSeminorm_const`), since its coordinate derivatives of
positive order vanish and its derivative of order zero is the constant `c`.
-/

public section

open Set Filter Topology
open scoped Manifold NNReal

namespace TauCeti.Examples.HolderInfiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : CompactChartAtlas I M) (k : ℕ) (α : ℝ≥0) [IsManifold I k M]

/-- The coordinate derivatives of a constant map: the value for order `0` and `0` otherwise. -/
theorem norm_chartIteratedFDeriv_const_le (c : F) (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ k)
    (z : (extChartAt I x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv (ContMDiffMap.const (n := k) c : C^k⟮I, M; 𝓘(ℝ, F), F⟯)
      x m hm z‖ ≤ ‖c‖ := by
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hfun : ((ContMDiffMap.const (n := k) c : C^k⟮I, M; 𝓘(ℝ, F), F⟯) ∘
      (extChartAt I x).symm) = fun _ ↦ c := rfl
  rw [hfun]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_const_of_ne hm0, Pi.zero_apply, norm_zero]
    exact norm_nonneg c

/-- The `k`th coordinate derivative of a constant map does not depend on the point. -/
theorem chartIteratedFDeriv_const_eq (c : F) (x : M) (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ k)
    (z w : (extChartAt I x).target) :
    ContMDiffMap.chartIteratedFDeriv (ContMDiffMap.const (n := k) c : C^k⟮I, M; 𝓘(ℝ, F), F⟯)
      x m hm z =
    ContMDiffMap.chartIteratedFDeriv (ContMDiffMap.const (n := k) c : C^k⟮I, M; 𝓘(ℝ, F), F⟯)
      x m hm w := by
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hfun : ((ContMDiffMap.const (n := k) c : C^k⟮I, M; 𝓘(ℝ, F), F⟯) ∘
      (extChartAt I x).symm) = fun _ ↦ c := rfl
  rw [hfun]
  rcases eq_or_ne m 0 with rfl | hm0
  · ext v
    simp
  · rw [iteratedFDerivWithin_const_of_ne hm0]
    rfl

/-- The constant map with value `c`, as an element of `C^{k,α}_A(M, F)`. -/
noncomputable def constCkHolder (c : F) : A.CkHolderSpace k α F :=
  CompactChartAtlas.CkHolderSpace.mk (ContMDiffMap.const c) fun _ ↦
    ContMDiffMap.MemChartHolder.of_norm_sub_le (C := 0) fun z _ w _ ↦ by
      rw [chartIteratedFDeriv_const_eq k c _ k le_rfl z w, sub_self, norm_zero, NNReal.coe_zero,
        zero_mul]

/-- The constant map takes the value `c` everywhere. -/
@[simp]
theorem constCkHolder_apply (c : F) (y : M) : constCkHolder A k α c y = c := by
  rw [constCkHolder, CompactChartAtlas.CkHolderSpace.coe_mk]
  rfl

/-- Differences of constant maps are constant. -/
theorem constCkHolder_sub (c d : F) :
    constCkHolder A k α c - constCkHolder A k α d = constCkHolder A k α (c - d) :=
  CompactChartAtlas.CkHolderSpace.ext fun y ↦ by simp

/-- On a nonempty manifold the finite-atlas `C^k` norm of the constant map with value `c` is
`‖c‖`. -/
theorem finiteAtlasSeminorm_const [Nonempty M] (c : F) :
    ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (ContMDiffMap.const c : C^k⟮I, M; 𝓘(ℝ, F), F⟯) = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContMDiffMap.finiteAtlasSeminorm_le_iff _ _ k le_rfl _ (norm_nonneg c)).2
      fun i m hm z _ ↦ norm_chartIteratedFDeriv_const_le k c _ m _ z
  · obtain ⟨y⟩ := ‹Nonempty M›
    exact ContMDiffMap.norm_apply_le_finiteAtlasSeminorm
      (fun y ↦ (A.interior_cover y).imp fun _ ⟨hy, hyK⟩ ↦ ⟨hy, interior_subset hyK⟩) k le_rfl
      (ContMDiffMap.const c : C^k⟮I, M; 𝓘(ℝ, F), F⟯) y

/-- On a nonempty manifold the `C^{k,α}_A` norm of the constant map with value `c` is `‖c‖`: its
coordinate derivatives of order `k` are constant, so their Hölder seminorms vanish. -/
theorem norm_constCkHolder [Nonempty M] (c : F) : ‖constCkHolder A k α c‖ = ‖c‖ := by
  rw [CompactChartAtlas.CkHolderSpace.norm_def]
  have hH (i : A.ι) : ContMDiffMap.chartHolderNorm (A.center i) (A.piece i) k le_rfl α
      (CompactChartAtlas.CkHolderSpace.toContMDiffMap A k α F (constCkHolder A k α c)) = 0 :=
    le_antisymm (ContMDiffMap.chartHolderNorm_le_of_norm_sub_le fun z _ w _ ↦ by
      rw [constCkHolder, CompactChartAtlas.CkHolderSpace.toContMDiffMap_mk,
        chartIteratedFDeriv_const_eq k c _ k le_rfl z w, sub_self, norm_zero, NNReal.coe_zero,
        zero_mul]) bot_le
  simp only [hH, NNReal.coe_zero, Finset.sum_const_zero, add_zero]
  rw [constCkHolder, CompactChartAtlas.CkHolderSpace.toContMDiffMap_mk]
  exact finiteAtlasSeminorm_const A k c

/-! ### Constant maps with values in `ℓ²` -/

/-- The real Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- The `n`th unit vector of `ℓ²`. -/
noncomputable abbrev unitVec (n : ℕ) : L2 := lp.single 2 n (1 : ℝ)

/-- Distinct unit vectors of `ℓ²` are at distance `√2`. -/
theorem norm_unitVec_sub {n m : ℕ} (hnm : n ≠ m) : ‖unitVec n - unitVec m‖ = √2 := by
  have h := norm_sub_sq_real (unitVec n) (unitVec m)
  have hinner : inner ℝ (unitVec n) (unitVec m) = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne 2 m _ hnm, inner_zero_right]
  rw [hinner, lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_one] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]
  norm_num

/-- The constant map `u_n` with value the `n`th unit vector of `ℓ²`. -/
noncomputable def constUnit (n : ℕ) : A.CkHolderSpace k α L2 :=
  constCkHolder A k α (unitVec n)

/-- **The maps `u_n` have norm `1`** in `C^{k,α}_A(M, ℓ²)`. -/
theorem norm_constUnit [Nonempty M] (n : ℕ) : ‖constUnit A k α n‖ = 1 := by
  rw [constUnit, norm_constCkHolder, lp.norm_single (by norm_num), norm_one]

/-- **The maps `u_n` are pairwise at finite-atlas `C^k` distance `√2`.** -/
theorem finiteAtlasSeminorm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ContMDiffMap.finiteAtlasSeminorm A.center A.piece k le_rfl
      (CompactChartAtlas.CkHolderSpace.toContMDiffMap A k α L2
        (constUnit A k α n - constUnit A k α m)) = √2 := by
  rw [constUnit, constUnit, constCkHolder_sub, constCkHolder,
    CompactChartAtlas.CkHolderSpace.toContMDiffMap_mk, finiteAtlasSeminorm_const,
    norm_unitVec_sub hnm]

/-- The maps `u_n` are pairwise at distance `√2` in `C^{k,β}_A(M, ℓ²)` for every `β`. -/
theorem norm_constUnit_sub [Nonempty M] {n m : ℕ} (hnm : n ≠ m) :
    ‖constUnit A k α n - constUnit A k α m‖ = √2 := by
  rw [constUnit, constUnit, constCkHolder_sub, norm_constCkHolder, norm_unitVec_sub hnm]

/-- **The inclusion `C^{k,α}_A(M, ℓ²) → C^{k,β}_A(M, ℓ²)` is not compact** on a nonempty manifold,
for any `β ≤ α`: the images of the bounded sequence `u_n` are pairwise at distance `√2`. -/
theorem not_isCompactOperator_inclusionL [Nonempty M] {β : ℝ≥0} (hβα : β ≤ α) :
    ¬ IsCompactOperator (CompactChartAtlas.CkHolderSpace.inclusionL A k L2 hβα) := by
  rintro ⟨K, hK, hK0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hK0
  -- The points `(ε / 2) • u_n` lie in the ball, so their images lie in `K`.
  set v : ℕ → A.CkHolderSpace k β L2 := fun n ↦
    CompactChartAtlas.CkHolderSpace.inclusionL A k L2 hβα ((ε / 2) • constUnit A k α n)
  have hvK (n : ℕ) : v n ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_constUnit, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith)
  have hv (n : ℕ) : v n = (ε / 2) • constUnit A k β n :=
    CompactChartAtlas.CkHolderSpace.ext fun y ↦ by
      simp [v, constUnit, CompactChartAtlas.CkHolderSpace.coe_inclusionL]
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
