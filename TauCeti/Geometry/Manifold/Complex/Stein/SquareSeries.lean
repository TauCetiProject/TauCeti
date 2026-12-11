/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Exhaustion
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper sums of squared moduli on Stein manifolds

A holomorphically convex compact exhaustion gives finite families of global holomorphic
functions that are small on earlier compact sets and large on successive shells. Their powers
can be chosen so that the *sum* of squared moduli, rather than just each individual modulus,
obeys any prescribed smallness bound. This accounts for the varying number of functions in
each family.

The resulting series converges locally uniformly and defines a nonnegative proper continuous
function. The individual holomorphic functions and the local uniform convergence are retained
in the statement, for use in constructions of smooth plurisubharmonic exhaustions. No
differentiability of the sum is asserted here.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §5.1.
-/

public section

open Set Filter
open scoped Manifold Topology BigOperators

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Finite holomorphic separators with a bound on the total squared modulus. On `K` the
sum is smaller than `ε`, whereas on the compact set `L`, disjoint from the holomorphic hull
of `K`, it is larger than `A`. -/
theorem _root_.IsCompact.exists_mdifferentiable_sum_norm_sq_lt
    {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hLK : Disjoint L (mholomorphicHull I K)) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ x ∈ K, (∑ i, ‖f i x‖ ^ 2) < ε) ∧ ∀ x ∈ L, A < ∑ i, ‖f i x‖ ^ 2 := by
  obtain ⟨m, g, hg, hgK, hgL⟩ :=
    hK.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull
      hL hLK (by norm_num : (0 : ℝ) < 1 / 2) (max A 1)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < m + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun i ↦ g i ^ (k + 1), fun i ↦ (hg i).pow _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsmall (i : Fin m) : ‖(g i ^ (k + 1)) x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
      have hgi : ‖g i x‖ ≤ (1 / 2 : ℝ) := (hgK.self_of_nhdsSet x hx i).le
      simp only [Pi.pow_apply, norm_pow]
      calc (‖g i x‖ ^ (k + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (∑ i, ‖(g i ^ (k + 1)) x‖ ^ 2) ≤ m * (1 / 2 : ℝ) ^ k := by
          simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hsmall i)
      _ < ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hk
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  · obtain ⟨i, hi⟩ := hgL x hx
    have h1 : 1 ≤ ‖g i x‖ := (le_max_right A 1).trans hi.le
    have hpow : ‖g i x‖ ≤ ‖g i x‖ ^ (k + 1) := le_self_pow₀ h1 (by omega)
    have hsq : ‖g i x‖ ≤ (‖g i x‖ ^ (k + 1)) ^ 2 :=
      hpow.trans (le_self_pow₀ (h1.trans hpow) (by norm_num))
    exact ((lt_of_le_of_lt (le_max_left A 1) hi).trans_le hsq).trans_le
      (by simpa using Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg ‖(g j ^ (k + 1)) x‖) (Finset.mem_univ i))

/-- On a holomorphically convex compact exhaustion, choose finite families of global holomorphic
functions whose squared moduli have summable bounds on the earlier compact sets and grow on
the successive shells. -/
theorem _root_.CompactExhaustion.exists_mdifferentiable_sum_norm_sq_on_shells
    (K : CompactExhaustion M)
    (hK : ∀ n, mholomorphicHull I (K n) = K n) :
    ∃ (m : ℕ → ℕ) (f : (n : ℕ) → Fin (m n) → M → ℂ),
      (∀ n i, MDifferentiable I 𝓘(ℂ) (f n i)) ∧
      (∀ n x, x ∈ K n → (∑ i, ‖f n i x‖ ^ 2) < (1 / 2 : ℝ) ^ n) ∧
      ∀ n x, x ∈ K (n + 2) \ interior (K (n + 1)) → (n : ℝ) < ∑ i, ‖f n i x‖ ^ 2 := by
  have hsep (n : ℕ) := (K.isCompact n).exists_mdifferentiable_sum_norm_sq_lt
    ((K.isCompact (n + 2)).diff isOpen_interior)
    (by rw [hK n]; exact disjoint_sdiff_left.mono_right (K.subset_interior_succ n))
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) (n : ℝ)
  choose m f hf hsmall hlarge using hsep
  exact ⟨m, f, hf, hsmall, hlarge⟩

/-- A holomorphically convex compact exhaustion admits a locally uniformly convergent series
of finite sums of squared moduli of global holomorphic functions whose sum is proper.
Its sum is a continuous nonnegative exhaustion. On a weakly locally compact σ-compact Stein
manifold, a suitable `K` is supplied by
`TauCeti.IsSteinManifold.exists_compactExhaustion_mholomorphicHull_eq`. -/
theorem _root_.CompactExhaustion.exists_isProperMap_tsum_sum_norm_sq
    (K : CompactExhaustion M) (hK : ∀ n, mholomorphicHull I (K n) = K n) :
    ∃ (m : ℕ → ℕ) (f : (n : ℕ) → Fin (m n) → M → ℂ),
      (∀ n i, MDifferentiable I 𝓘(ℂ) (f n i)) ∧
      HasSumLocallyUniformly (fun n x ↦ ∑ i, ‖f n i x‖ ^ 2)
        (fun x ↦ ∑' n, ∑ i, ‖f n i x‖ ^ 2) ∧
      IsProperMap (fun x ↦ ∑' n, ∑ i, ‖f n i x‖ ^ 2) := by
  obtain ⟨m, f, hf, hsmall, hlarge⟩ := K.exists_mdifferentiable_sum_norm_sq_on_shells hK
  let q (n : ℕ) (x : M) : ℝ := ∑ i, ‖f n i x‖ ^ 2
  have hq (n : ℕ) : Continuous (q n) := continuous_finsetSum _ fun i _ ↦
    (hf n i).continuous.norm.pow 2
  have hq0 (n : ℕ) (x : M) : 0 ≤ q n x := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum : HasSumLocallyUniformly q (fun x ↦ ∑' n, q n x) := by
    apply hasSumLocallyUniformly_of_of_forall_exists_nhds
    intro x
    obtain ⟨N, hN⟩ := K.exists_mem_nhds x
    refine ⟨K N, hN, ?_⟩
    rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
    apply tendstoUniformlyOn_tsum_of_cofinite_eventually
      (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn y hy
    simpa only [Real.norm_of_nonneg (hq0 n y)] using (hsmall n y (K.subset hn hy)).le
  have hcont : Continuous (fun x ↦ ∑' n, q n x) :=
    hsum.continuous (Filter.Frequently.of_forall fun s ↦ continuous_finsetSum s fun n _ ↦ hq n)
  refine ⟨m, f, hf, hsum, isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun C hC ↦ ?_⟩⟩
  -- A sublevel set is contained in a compact stage: the first stage containing an outside
  -- point places it in a later shell, where one nonnegative summand already exceeds the bound.
  obtain ⟨B, hB⟩ := hC.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine (K.isCompact (N + 2)).of_isClosed_subset (hC.isClosed.preimage hcont) fun x hx ↦ ?_
  by_contra hxK
  have hfind : N + 2 < K.find x := lt_of_not_ge (fun h ↦ hxK (K.mem_iff_find_le.mpr h))
  let n := K.find x - 2
  have hn : n + 2 = K.find x := by dsimp [n]; omega
  have hshell : x ∈ K (n + 2) \ interior (K (n + 1)) := by
    refine ⟨hn ▸ K.mem_find x, fun h ↦ ?_⟩
    have := K.mem_iff_find_le.mp (interior_subset h)
    omega
  have hbound : q n x ≤ ∑' j, q j x :=
    hsum.hasSum.summable.le_tsum n (fun j _ ↦ hq0 j x)
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (by dsimp [n]; omega)
  exact (hN.trans_le hNn).not_ge ((hlarge n x hshell).le.trans (hbound.trans (hB hx)))

end TauCeti
