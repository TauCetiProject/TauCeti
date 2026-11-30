/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.GroupWalk.Basic
public import TauCeti.Probability.MarkovChain.GroupWalk.Reachability
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Convergence of random walks on finite groups to the uniform law

Let `G` be a finite group with measurable singletons and let `μ` be a nonzero measure on `G`
(in particular, a probability measure) with support `Σ = μ.positiveSingletons`. This file proves
the convergence criterion for the multiplicative random walk driven by `μ`:

* `MeasureTheory.Measure.isAperiodic_multiplicativeWalk_iff`: under irreducibility,
  `μ.multiplicativeWalk` is aperiodic if and only if `Σ` is not contained in any coset `g • N`
  of a proper normal subgroup `N` of `G`.
* `MeasureTheory.Measure.tendsto_tvDist_mconvPow_iff`: `tvDist (μ.mconvPow t) U / 2 → 0` as
  `t → ∞` if and only if `Subgroup.closure Σ = ⊤` and `Σ` lies in no coset of a proper normal
  subgroup of `G`.

We also record the concrete checks on the trivial group and on measures charging the identity.

## References

* L. Saloff-Coste, *Random walks on finite groups*, in *Probability on Discrete Structures*,
  Encyclopaedia of Mathematical Sciences, vol. 110, Springer, 2004, Theorem 2.1 and Proposition 2.3,
  pp. 268–271.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 2.13, p. 28.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

section FiniteGroup

variable {G : Type*} [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]

private theorem period_dvd_of_mconvPow_apply_one_pos (μ : Measure G) {k : ℕ}
    (hk : 0 < (μ.mconvPow k) {1}) :
    μ.multiplicativeWalk.period (1 : G) ∣ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact dvd_zero _
  · exact Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.mpr
      ⟨hkpos, by simpa [multiplicativeWalk_pow_apply_singleton] using hk⟩)

private theorem exists_pos_mconvPow_apply_singleton_of_closure_eq_top (μ : Measure G)
    (hgen : Subgroup.closure μ.positiveSingletons = ⊤) (x : G) :
    ∃ k : ℕ, 0 < (μ.mconvPow k) {x} := by
  rw [exists_pos_mconvPow_apply_singleton_iff, ← Subgroup.closure_toSubmonoid_of_finite,
    Subgroup.mem_toSubmonoid, hgen]
  exact Subgroup.mem_top x

/-- Elements reached at times divisible by the period of `1` form a subgroup of `G`. -/
private def returnDivisibleSubgroup (μ : Measure G) : Subgroup G :=
  let S : Set G :=
    {g : G | ∃ k : ℕ, μ.multiplicativeWalk.period (1 : G) ∣ k ∧ 0 < (μ.mconvPow k) {g}}
  have h1 : (1 : G) ∈ S := ⟨0, dvd_zero _, by simp⟩
  subgroupOfIdempotent S ⟨1, h1⟩ <| Set.Subset.antisymm
    (by
      rintro _ ⟨a, ⟨m, hm_dvd, hm⟩, b, ⟨n, hn_dvd, hn⟩, rfl⟩
      exact ⟨m + n, dvd_add hm_dvd hn_dvd, mconvPow_add_apply_singleton_pos hm hn⟩)
    (Set.subset_mul_left S h1)

private theorem returnDivisibleSubgroup_normal (μ : Measure G)
    (hgen : Subgroup.closure μ.positiveSingletons = ⊤) :
    (returnDivisibleSubgroup μ).Normal := by
  refine ⟨fun x hx a ↦ ?_⟩
  obtain ⟨k, hk_dvd, hk⟩ := hx
  obtain ⟨m, hm⟩ := exists_pos_mconvPow_apply_singleton_of_closure_eq_top μ hgen a
  obtain ⟨n, hn⟩ := exists_pos_mconvPow_apply_singleton_of_closure_eq_top μ hgen a⁻¹
  have hd_mn : μ.multiplicativeWalk.period (1 : G) ∣ m + n :=
    period_dvd_of_mconvPow_apply_one_pos μ <|
      mul_inv_cancel a ▸ mconvPow_add_apply_singleton_pos hm hn
  refine ⟨m + k + n, ?_, ?_⟩
  · rw [show m + k + n = (m + n) + k by omega]
    exact dvd_add hd_mn hk_dvd
  · exact mconvPow_add_apply_singleton_pos (mconvPow_add_apply_singleton_pos hm hk) hn

private theorem exists_pos_support_subset_smul_returnDivisibleSubgroup (μ : Measure G)
    [NeZero μ] (hgen : Subgroup.closure μ.positiveSingletons = ⊤) :
    ∃ g₀ : G, 0 < μ {g₀} ∧
      μ.positiveSingletons ⊆ g₀ • (returnDivisibleSubgroup μ : Set G) := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, 0 < μ {g₀} := by
    by_contra! h
    exact NeZero.ne μ (Measure.ext_of_singleton fun g ↦ nonpos_iff_eq_zero.mp (h g))
  obtain ⟨m₀, hm₀⟩ :=
    exists_pos_mconvPow_apply_singleton_of_closure_eq_top μ hgen g₀⁻¹
  have hd_m₀1 : μ.multiplicativeWalk.period (1 : G) ∣ m₀ + 1 :=
    period_dvd_of_mconvPow_apply_one_pos μ <|
      inv_mul_cancel g₀ ▸ mconvPow_succ_apply_singleton_pos hm₀ hg₀
  refine ⟨g₀, hg₀, fun x hx ↦ ⟨g₀⁻¹ * x, ?_, mul_inv_cancel_left g₀ x⟩⟩
  exact ⟨m₀ + 1, hd_m₀1, mconvPow_succ_apply_singleton_pos hm₀
    (pos_iff_ne_zero.mpr ((mem_positiveSingletons_iff μ x).1 hx))⟩

omit [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem mem_of_mem_smul {N : Subgroup G} {g x : G} (hx : x ∈ N)
    (hxg : x ∈ g • (N : Set G)) : g ∈ N := by
  have hgx : g⁻¹ * x ∈ N := (mem_leftCoset_iff g).mp hxg
  simpa using N.mul_mem hx (N.inv_mem hgx)

omit [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem eq_top_of_closure_eq_top_of_subset_smul_of_mem {S : Set G} {N : Subgroup G}
    {g : G} (hgen : Subgroup.closure S = ⊤) (hsub : S ⊆ g • (N : Set G)) (hg : g ∈ N) :
    N = ⊤ :=
  eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le N).mpr (smul_coe_set hg ▸ hsub))

/-- Suppose `μ.positiveSingletons` generates `G` and lies in no coset of a proper normal subgroup.
Then the multiplicative random walk driven by `μ` is aperiodic. -/
theorem isAperiodic_multiplicativeWalk_of_not_subset_coset (μ : Measure G) [NeZero μ]
    (hgen : Subgroup.closure μ.positiveSingletons = ⊤)
    (hcoset : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
      ∀ g : G, ¬ μ.positiveSingletons ⊆ g • (N : Set G)) :
    μ.multiplicativeWalk.IsAperiodic := by
  have : μ.multiplicativeWalk.IsIrreducible Measure.count :=
    (isIrreducible_multiplicativeWalk_iff μ).mpr hgen
  rw [Kernel.isAperiodic_iff_period_eq_one (1 : G)]
  obtain ⟨g₀, hg₀, hsub⟩ := exists_pos_support_subset_smul_returnDivisibleSubgroup μ hgen
  have hN_top : returnDivisibleSubgroup μ = ⊤ := by
    by_contra hne
    exact hcoset (returnDivisibleSubgroup μ) (returnDivisibleSubgroup_normal μ hgen) hne g₀ hsub
  obtain ⟨k, hk_dvd, hk⟩ := hN_top ▸ Subgroup.mem_top g₀⁻¹
  have hd_k1 : μ.multiplicativeWalk.period (1 : G) ∣ k + 1 :=
    period_dvd_of_mconvPow_apply_one_pos μ <|
      inv_mul_cancel g₀ ▸ mconvPow_succ_apply_singleton_pos hk hg₀
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hk_dvd).mp hd_k1)

/-- For an irreducible multiplicative random walk on a finite discrete group, aperiodicity is
equivalent to `μ.positiveSingletons` lying in no coset of a proper normal subgroup. -/
theorem isAperiodic_multiplicativeWalk_iff (μ : Measure G) [NeZero μ]
    (hgen : Subgroup.closure μ.positiveSingletons = ⊤) :
    μ.multiplicativeWalk.IsAperiodic ↔
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
        ∀ g : G, ¬ μ.positiveSingletons ⊆ g • (N : Set G) := by
  refine ⟨fun hap N hN hne g hsub ↦ ?_,
    isAperiodic_multiplicativeWalk_of_not_subset_coset μ hgen⟩
  have : μ.multiplicativeWalk.IsIrreducible Measure.count :=
    (isIrreducible_multiplicativeWalk_iff μ).mpr hgen
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (hap.eventually_pos_pow_apply_singleton (1 : G) 1)
  have hmem_pow (t : ℕ) (ht : 0 < (μ.mconvPow t) {1}) : g ^ t ∈ N := by
    have hae := ae_mem_pow_smul_mconvPow_of_subset_smul hN hsub t
    have h1 : (1 : G) ∈ g ^ t • (N : Set G) := by
      by_contra hnot
      exact ht.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp hae))
    exact mem_of_mem_smul N.one_mem h1
  have hK0 : g ^ K ∈ N :=
    hmem_pow K (by simpa [multiplicativeWalk_pow_apply_singleton] using hK K le_rfl)
  have hK1 : g ^ (K + 1) ∈ N :=
    hmem_pow (K + 1) (by
      simpa [multiplicativeWalk_pow_apply_singleton] using hK (K + 1) (Nat.le_succ K))
  have hg : g ∈ N := by
    rw [show g = (g ^ K)⁻¹ * g ^ (K + 1) by rw [pow_succ]; group]
    exact N.mul_mem (N.inv_mem hK0) hK1
  exact hne (eq_top_of_closure_eq_top_of_subset_smul_of_mem hgen hsub hg)

end FiniteGroup

section FintypeGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

omit [MeasurableSingletonClass G] in
private theorem not_tendsto_tvDist_of_ae_mem_of_le_half (μ : Measure G)
    [IsProbabilityMeasure μ] (s : ℕ → Set G) (hs : ∀ t, MeasurableSet (s t))
    (hae : ∀ t, ∀ᵐ x ∂μ.mconvPow t, x ∈ s t)
    (hU : ∀ t, (Measure.uniformOfFinset (Finset.univ : Finset G)).real (s t) ≤ 1 / 2) :
    ¬ Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
      atTop (𝓝 0) :=
  fun htend ↦ (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0) <| ge_of_tendsto htend <|
    Eventually.of_forall fun t ↦ by
      have hpow : (μ.mconvPow t).real (s t) = 1 := by
        rw [measureReal_def, (mem_ae_iff_prob_eq_one (hs t)).mp (hae t), ENNReal.toReal_one]
      have hle := measureReal_sub_le_tvDist_div_two (μ := μ.mconvPow t)
        (ν := Measure.uniformOfFinset (Finset.univ : Finset G)) (by simp) (s t)
      linarith [hU t]

private theorem closure_eq_top_and_not_subset_coset_of_tendsto_tvDist_mconvPow (μ : Measure G)
    [IsProbabilityMeasure μ]
    (htend : Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
      atTop (𝓝 0)) :
    Subgroup.closure μ.positiveSingletons = ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
        ∀ g : G, ¬ μ.positiveSingletons ⊆ g • (N : Set G) := by
  constructor
  · by_contra hgen
    let H := Subgroup.closure μ.positiveSingletons
    have hH_meas : MeasurableSet (H : Set G) := (Set.to_countable _).measurableSet
    have hμ_ae : ∀ᵐ x ∂μ, x ∈ (H : Set G) :=
      ae_iff_of_countable.2 fun _ hx ↦
        Subgroup.subset_closure ((mem_positiveSingletons_iff μ _).2 hx)
    have hU : (Measure.uniformOfFinset (Finset.univ : Finset G)).real (H : Set G) ≤ 1 / 2 := by
      simpa using H.uniformOfFinset_univ_real_smul_coe_le_half hgen 1
    exact not_tendsto_tvDist_of_ae_mem_of_le_half μ (fun _ ↦ (H : Set G)) (fun _ ↦ hH_meas)
      (fun t ↦ ae_mem_mconvPow_of_ae_mem hH_meas H.one_mem (fun _ hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
        exact H.mul_mem ha hb) hμ_ae t)
      (fun _ ↦ hU) htend
  · intro N hN hne g hsub
    exact not_tendsto_tvDist_of_ae_mem_of_le_half μ (fun t ↦ g ^ t • (N : Set G))
      (fun _ ↦ (Set.to_countable _).measurableSet)
      (fun t ↦ ae_mem_pow_smul_mconvPow_of_subset_smul hN hsub t)
      (fun t ↦ N.uniformOfFinset_univ_real_smul_coe_le_half hne (g ^ t)) htend

private theorem tendsto_tvDist_mconvPow_of_closure_eq_top_of_not_subset_coset (μ : Measure G)
    [IsProbabilityMeasure μ] (hgen : Subgroup.closure μ.positiveSingletons = ⊤)
    (hcoset : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
      ∀ g : G, ¬ μ.positiveSingletons ⊆ g • (N : Set G)) :
    Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
      atTop (𝓝 0) := by
  let U : Measure G := Measure.uniformOfFinset Finset.univ
  have : μ.multiplicativeWalk.IsIrreducible Measure.count :=
    (isIrreducible_multiplicativeWalk_iff μ).mpr hgen
  have hap : μ.multiplicativeWalk.IsAperiodic :=
    isAperiodic_multiplicativeWalk_of_not_subset_coset μ hgen hcoset
  have hinv : μ.multiplicativeWalk.Invariant U :=
    invariant_multiplicativeWalk_uniformOfFinset μ
  have hcomp := hinv.tendsto_tvDist_pow_comp hap (Measure.dirac (1 : G))
  have heq (t : ℕ) :
      tvDist ((μ.multiplicativeWalk ^ t) ∘ₘ Measure.dirac (1 : G)) U / 2 =
        tvDist (μ.mconvPow t) U / 2 := by
    rw [Measure.dirac_bind (Kernel.measurable _), tvDist_multiplicativeWalk_pow]
  simpa [heq] using hcomp.div_const 2

/-- **Convergence to the uniform law.** For a probability measure `μ` on a finite group `G` with
measurable singletons, `μ.mconvPow t` converges to the uniform law in total variation if and only
if `μ.positiveSingletons` generates `G` and is contained in no coset of a proper normal
subgroup. -/
theorem tendsto_tvDist_mconvPow_iff (μ : Measure G) [IsProbabilityMeasure μ] :
    Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
        atTop (𝓝 0) ↔
      Subgroup.closure μ.positiveSingletons = ⊤ ∧
        ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
          ∀ g : G, ¬ μ.positiveSingletons ⊆ g • (N : Set G) :=
  ⟨closure_eq_top_and_not_subset_coset_of_tendsto_tvDist_mconvPow μ,
    fun ⟨hgen, hcoset⟩ ↦
      tendsto_tvDist_mconvPow_of_closure_eq_top_of_not_subset_coset μ hgen hcoset⟩

/-- If `μ` gives positive mass to the identity and `μ.positiveSingletons` generates `G`, then
`μ.mconvPow t` converges to the uniform law in total variation. -/
theorem tendsto_tvDist_mconvPow_of_apply_one_ne_zero (μ : Measure G)
    [IsProbabilityMeasure μ] (h1 : μ {1} ≠ 0)
    (hgen : Subgroup.closure μ.positiveSingletons = ⊤) :
    Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
      atTop (𝓝 0) :=
  (tendsto_tvDist_mconvPow_iff μ).mpr ⟨hgen, fun _ _ hne _ hsub ↦
    hne (eq_top_of_closure_eq_top_of_subset_smul_of_mem hgen hsub
      (mem_of_mem_smul (Subgroup.one_mem _) (hsub ((mem_positiveSingletons_iff μ 1).2 h1))))⟩

omit [MeasurableSingletonClass G] in
/-- On the trivial group, `μ.mconvPow t` converges trivially to the uniform law. -/
theorem tendsto_tvDist_mconvPow_of_subsingleton [Subsingleton G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    Tendsto (fun t ↦ tvDist (μ.mconvPow t) (Measure.uniformOfFinset Finset.univ) / 2)
      atTop (𝓝 0) := by
  simp [tvDist_mconvPow_uniformOfFinset_div_two_of_subsingleton]

end FintypeGroup

end MeasureTheory.Measure
