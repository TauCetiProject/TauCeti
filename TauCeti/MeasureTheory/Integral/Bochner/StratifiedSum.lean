/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stratified infinite sums and Bochner integrals

Given an index type `ι`, a classifying map `χ : ι → α`, and a family of functions `K : ι → X → E`,
the **stratified term** `MeasureTheory.stratifiedTerm χ K S i x` restricts `K i x` to indices
satisfying `χ i ∈ S`, and the **stratified sum** `MeasureTheory.stratifiedSum χ K S x` is the
infinite sum `∑' i : ι, stratifiedTerm χ K S i x`.

This packages the analytic decomposition of a geometric-side integral `∫ x, ∑' i, K i x ∂μ` into a
convergent sum over the fibers `a : α` of `χ` (for instance, grouping rational elements `γ` of an
algebraic group by their characteristic polynomial):

* Basic evaluation, linearity, and invariance under `χ`-preserving bijections and group conjugation
  (`MeasureTheory.stratifiedTerm_def`, `MeasureTheory.stratifiedSum_def`,
  `MeasureTheory.stratifiedSum_eq_of_equiv`, `MeasureTheory.stratifiedSum_eq_of_conj`,
  `MeasureTheory.stratifiedSum_add`, `MeasureTheory.stratifiedSum_smul`).
* Finite stratification and pointwise dominated convergence along `F : Finset α`
  (`MeasureTheory.stratifiedSum_coe_finset`, `MeasureTheory.tendsto_stratifiedSum_finset`).
* Bochner integration over a finite measure space: finite additivity, convergence of the fiber
  series `HasSum (fun a ↦ ∫ x, stratifiedSum χ K {a} x ∂μ) (∫ x, stratifiedSum χ K Set.univ x ∂μ)`,
  a.e. fiber vanishing, and measure-preserving invariance
  (`MeasureTheory.integral_stratifiedSum_coe_finset`, `MeasureTheory.hasSum_integral_stratifiedSum`,
  `MeasureTheory.integral_stratifiedSum_singleton_eq_zero_of_ae`,
  `MeasureTheory.integral_stratifiedSum_eq_of_measurePreserving`).

## Provenance

Adapted from `New.Space.tsum_polyTerm_ratEmbed_mul`, `New.Space.geometricSide`,
`New.Space.geometricSide_coe_finset`, `New.Space.hasSum_geometricSide`,
`New.Space.geometricSide_translate`, and `New.Space.geometricSide_singleton_eq_zero_of_forall` in
`src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from adelic unitary groups and characteristic polynomials to an arbitrary classifying map
`χ : ι → α`, arbitrary finite measure space `(X, μ)`, and arbitrary real Banach space `E`.
-/

public section

open Filter Topology

namespace MeasureTheory

/-! ### Stratified terms and infinite sums -/

section Algebraic

variable {ι α X E : Type*}

/-- The kernel term `K i x` restricted to indices `i` whose invariant `χ i` lies in `S`. -/
noncomputable def stratifiedTerm [Zero E] (χ : ι → α) (K : ι → X → E) (S : Set α)
    (i : ι) (x : X) : E :=
  open scoped Classical in
  if χ i ∈ S then K i x else 0

/-- Unfolding lemma for `MeasureTheory.stratifiedTerm`. -/
theorem stratifiedTerm_def [Zero E] (χ : ι → α) (K : ι → X → E) (S : Set α) (i : ι) (x : X) :
    stratifiedTerm χ K S i x =
      (open scoped Classical in if χ i ∈ S then K i x else 0) :=
  (rfl)

/-- When `χ i ∈ S`, `stratifiedTerm χ K S i x` equals `K i x`. -/
@[simp]
theorem stratifiedTerm_apply_of_mem [Zero E] {χ : ι → α} {K : ι → X → E} {S : Set α}
    {i : ι} (hi : χ i ∈ S) (x : X) :
    stratifiedTerm χ K S i x = K i x := by
  classical
  simp [stratifiedTerm_def, hi]

/-- When `χ i ∉ S`, `stratifiedTerm χ K S i x` equals `0`. -/
@[simp]
theorem stratifiedTerm_apply_of_notMem [Zero E] {χ : ι → α} {K : ι → X → E} {S : Set α}
    {i : ι} (hi : χ i ∉ S) (x : X) :
    stratifiedTerm χ K S i x = 0 := by
  classical
  simp [stratifiedTerm_def, hi]

/-- Restricting to the empty set yields zero. -/
theorem stratifiedTerm_empty [Zero E] (χ : ι → α) (K : ι → X → E) (i : ι) (x : X) :
    stratifiedTerm χ K ∅ i x = 0 :=
  stratifiedTerm_apply_of_notMem (Set.notMem_empty _) x

/-- Restricting to `Set.univ` recovers `K i x`. -/
theorem stratifiedTerm_univ [Zero E] (χ : ι → α) (K : ι → X → E) (i : ι) (x : X) :
    stratifiedTerm χ K Set.univ i x = K i x :=
  stratifiedTerm_apply_of_mem (Set.mem_univ _) x

/-- `stratifiedTerm` is additive in the kernel `K`. -/
theorem stratifiedTerm_add [AddZeroClass E] (χ : ι → α) (K₁ K₂ : ι → X → E) (S : Set α)
    (i : ι) (x : X) :
    stratifiedTerm χ (fun j y ↦ K₁ j y + K₂ j y) S i x =
      stratifiedTerm χ K₁ S i x + stratifiedTerm χ K₂ S i x := by
  by_cases hi : χ i ∈ S <;> simp [hi]

/-- `stratifiedTerm` is homogeneous in the kernel `K`. -/
theorem stratifiedTerm_smul {R : Type*} [Zero E] [SMulZeroClass R E] (χ : ι → α) (c : R)
    (K : ι → X → E) (S : Set α) (i : ι) (x : X) :
    stratifiedTerm χ (fun j y ↦ c • K j y) S i x = c • stratifiedTerm χ K S i x := by
  by_cases hi : χ i ∈ S <;> simp [hi]

/-- The infinite sum of `K i x` over all indices `i` with `χ i ∈ S`. -/
noncomputable def stratifiedSum [AddCommMonoid E] [TopologicalSpace E] (χ : ι → α)
    (K : ι → X → E) (S : Set α) (x : X) : E :=
  ∑' i : ι, stratifiedTerm χ K S i x

/-- Unfolding lemma for `MeasureTheory.stratifiedSum`. -/
theorem stratifiedSum_def [AddCommMonoid E] [TopologicalSpace E] (χ : ι → α) (K : ι → X → E)
    (S : Set α) (x : X) :
    stratifiedSum χ K S x = ∑' i : ι, stratifiedTerm χ K S i x :=
  (rfl)

/-- The stratified sum over `∅` is `0`. -/
@[simp]
theorem stratifiedSum_empty [AddCommMonoid E] [TopologicalSpace E] (χ : ι → α) (K : ι → X → E)
    (x : X) : stratifiedSum χ K ∅ x = 0 := by
  simp [stratifiedSum_def]

/-- The stratified sum over `Set.univ` is `∑' i, K i x`. -/
@[simp]
theorem stratifiedSum_univ [AddCommMonoid E] [TopologicalSpace E] (χ : ι → α) (K : ι → X → E)
    (x : X) : stratifiedSum χ K Set.univ x = ∑' i : ι, K i x := by
  simp [stratifiedSum_def]

/-- A bijection `e : ι ≃ ι` that preserves `χ` and transports `K · x` to `K · y` preserves
`stratifiedSum`. -/
theorem stratifiedSum_eq_of_equiv [AddCommMonoid E] [TopologicalSpace E] {χ : ι → α}
    {K : ι → X → E} (S : Set α) (e : ι ≃ ι) (hχ : ∀ i, χ (e i) = χ i) {x y : X}
    (hK : ∀ i, K (e i) x = K i y) :
    stratifiedSum χ K S x = stratifiedSum χ K S y := by
  rw [stratifiedSum_def, stratifiedSum_def, ← e.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : χ i ∈ S
  · rw [stratifiedTerm_apply_of_mem (by rwa [hχ]), stratifiedTerm_apply_of_mem hi, hK i]
  · rw [stratifiedTerm_apply_of_notMem (by rwa [hχ]), stratifiedTerm_apply_of_notMem hi]

/-- For a group `Γ` with a conjugation-invariant map `χ : Γ → α`, if `K (δ * γ * δ⁻¹) x = K γ y`
for all `γ`, then `stratifiedSum χ K S x = stratifiedSum χ K S y`. -/
theorem stratifiedSum_eq_of_conj {Γ : Type*} [Group Γ] [AddCommMonoid E] [TopologicalSpace E]
    {χ : Γ → α} {K : Γ → X → E} (S : Set α) (δ : Γ) (hχ : ∀ γ, χ (δ * γ * δ⁻¹) = χ γ)
    {x y : X} (hK : ∀ γ, K (δ * γ * δ⁻¹) x = K γ y) :
    stratifiedSum χ K S x = stratifiedSum χ K S y :=
  stratifiedSum_eq_of_equiv S (MulAut.conj δ).toEquiv hχ hK

/-- `stratifiedSum` is additive in the kernel `K` when both stratified sums are summable. -/
theorem stratifiedSum_add [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [T2Space E]
    {χ : ι → α} {K₁ K₂ : ι → X → E} {S : Set α} {x : X}
    (h₁ : Summable fun i ↦ stratifiedTerm χ K₁ S i x)
    (h₂ : Summable fun i ↦ stratifiedTerm χ K₂ S i x) :
    stratifiedSum χ (fun j y ↦ K₁ j y + K₂ j y) S x =
      stratifiedSum χ K₁ S x + stratifiedSum χ K₂ S x := by
  rw [stratifiedSum_def, stratifiedSum_def, stratifiedSum_def, ← h₁.tsum_add h₂]
  exact tsum_congr fun i ↦ stratifiedTerm_add χ K₁ K₂ S i x

/-- `stratifiedSum` commutes with continuous scalar multiplication when summable. -/
theorem stratifiedSum_smul {R : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [DistribSMul R E] [ContinuousConstSMul R E] [T2Space E] {χ : ι → α} {K : ι → X → E}
    {S : Set α} {x : X} (c : R) (h : Summable fun i ↦ stratifiedTerm χ K S i x) :
    stratifiedSum χ (fun j y ↦ c • K j y) S x = c • stratifiedSum χ K S x := by
  rw [stratifiedSum_def, stratifiedSum_def, ← h.tsum_const_smul c]
  exact tsum_congr fun i ↦ stratifiedTerm_smul χ c K S i x

/-- For a finite subset `F : Finset α`, when each fiber term `i ↦ stratifiedTerm χ K {a} i x` is
summable for `a ∈ F`, `stratifiedSum χ K F x` decomposes as the finite sum over `a ∈ F` of the
fiber sums `stratifiedSum χ K {a} x`. -/
theorem stratifiedSum_coe_finset [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [T2Space E] {χ : ι → α} {K : ι → X → E} (F : Finset α) {x : X}
    (hs : ∀ a ∈ F, Summable fun i ↦ stratifiedTerm χ K {a} i x) :
    stratifiedSum χ K (F : Set α) x = ∑ a ∈ F, stratifiedSum χ K {a} x := by
  classical
  rw [stratifiedSum_def]
  simp_rw [stratifiedSum_def]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : χ i ∈ F
  · rw [stratifiedTerm_apply_of_mem (Finset.mem_coe.mpr hi),
      Finset.sum_eq_single (χ i) (fun a _ hne ↦ stratifiedTerm_apply_of_notMem
        (Set.mem_singleton_iff.not.mpr (Ne.symm hne)) x) (fun h ↦ absurd hi h),
      stratifiedTerm_apply_of_mem (Set.mem_singleton (χ i))]
  · rw [stratifiedTerm_apply_of_notMem (Finset.mem_coe.not.mpr hi)]
    exact (Finset.sum_eq_zero fun a ha ↦ stratifiedTerm_apply_of_notMem (S := {a})
      (fun h ↦ hi (by rw [Set.mem_singleton_iff.mp h]; exact ha)) x).symm

end Algebraic

/-! ### Pointwise convergence and Bochner integration -/

section Bochner

variable {ι α X E : Type*} [NormedAddCommGroup E]

/-- Pointwise dominated convergence of `stratifiedSum χ K F x` along `F : Finset α` (`atTop`) to
`stratifiedSum χ K Set.univ x`, whenever `i ↦ ‖K i x‖` is summable. -/
theorem tendsto_stratifiedSum_finset [CompleteSpace E] {χ : ι → α} {K : ι → X → E} {x : X}
    (hx : Summable fun i ↦ ‖K i x‖) :
    Tendsto (fun F : Finset α ↦ stratifiedSum χ K (F : Set α) x) atTop
      (𝓝 (stratifiedSum χ K Set.univ x)) := by
  refine tendsto_tsum_of_dominated_convergence hx
    (fun i ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun F i ↦ ?_)
  · filter_upwards [Filter.eventually_finset_mem_atTop (χ i)] with F hF
    rw [stratifiedTerm_apply_of_mem (Finset.mem_coe.mpr hF), stratifiedTerm_univ]
  · by_cases hi : χ i ∈ F
    · rw [stratifiedTerm_apply_of_mem (Finset.mem_coe.mpr hi)]
    · rw [stratifiedTerm_apply_of_notMem (Finset.mem_coe.not.mpr hi), norm_zero]
      exact norm_nonneg _

variable [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ E]

/-- For a finite set `F : Finset α`, when the fiber terms are a.e. summable and each fiber sum
`stratifiedSum χ K {a}` is integrable for `a ∈ F`, the integral of `stratifiedSum χ K F` equals the
sum over `a ∈ F` of the fiber integrals `∫ x, stratifiedSum χ K {a} x ∂μ`. -/
theorem integral_stratifiedSum_coe_finset {χ : ι → α} {K : ι → X → E} (F : Finset α)
    (hs : ∀ᵐ x ∂μ, ∀ a ∈ F, Summable fun i ↦ stratifiedTerm χ K {a} i x)
    (hint : ∀ a ∈ F, Integrable (stratifiedSum χ K {a}) μ) :
    ∫ x, stratifiedSum χ K (F : Set α) x ∂μ = ∑ a ∈ F, ∫ x, stratifiedSum χ K {a} x ∂μ := by
  rw [← integral_finsetSum F hint]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  exact stratifiedSum_coe_finset F hx

/-- **Stratified decomposition of a Bochner integral.** On a finite measure space `(X, μ)` with a
countable target `α`, if `i ↦ ‖K i x‖` is a.e. summable, each fiber sum `stratifiedSum χ K {a}` is
a.e. strongly measurable, and the finite stratifications `stratifiedSum χ K F` are uniformly
bounded in norm a.e. by a constant `D`, then the fiber integrals
`a ↦ ∫ x, stratifiedSum χ K {a} x ∂μ` sum to `∫ x, stratifiedSum χ K Set.univ x ∂μ`. -/
theorem hasSum_integral_stratifiedSum [CompleteSpace E] [IsFiniteMeasure μ] [Countable α]
    {χ : ι → α} {K : ι → X → E}
    (hs : ∀ᵐ x ∂μ, Summable fun i ↦ ‖K i x‖)
    (hmeas : ∀ a : α, AEStronglyMeasurable (stratifiedSum χ K {a}) μ)
    {D : ℝ} (hbound : ∀ F : Finset α, ∀ᵐ x ∂μ, ‖stratifiedSum χ K (F : Set α) x‖ ≤ D) :
    HasSum (fun a : α ↦ ∫ x, stratifiedSum χ K {a} x ∂μ)
      (∫ x, stratifiedSum χ K Set.univ x ∂μ) := by
  have hsing_summable (a : α) : ∀ᵐ x ∂μ, Summable fun i ↦ stratifiedTerm χ K {a} i x := by
    filter_upwards [hs] with x hx
    refine Summable.of_norm_bounded hx fun i ↦ ?_
    by_cases hi : χ i = a
    · rw [stratifiedTerm_apply_of_mem (Set.mem_singleton_iff.mpr hi)]
    · rw [stratifiedTerm_apply_of_notMem (Set.mem_singleton_iff.not.mpr hi), norm_zero]
      exact norm_nonneg _
  have hmeas_finset (F : Finset α) : AEStronglyMeasurable (stratifiedSum χ K (F : Set α)) μ := by
    refine (Finset.aestronglyMeasurable_fun_sum F fun a _ ↦ hmeas a).congr ?_
    filter_upwards [(ae_ball_iff F.countable_toSet).mpr fun a _ ↦ hsing_summable a] with x hx
    exact (stratifiedSum_coe_finset F hx).symm
  have hsing_int (a : α) : Integrable (stratifiedSum χ K {a}) μ := by
    rw [← Finset.coe_singleton a]
    exact Integrable.of_bound (hmeas_finset {a}) D (hbound {a})
  have hlim : Tendsto (fun F : Finset α ↦ ∫ x, stratifiedSum χ K (F : Set α) x ∂μ) atTop
      (𝓝 (∫ x, stratifiedSum χ K Set.univ x ∂μ)) :=
    tendsto_integral_filter_of_norm_le_const (.of_forall hmeas_finset) ⟨D, .of_forall hbound⟩
      (by filter_upwards [hs] with x hx; exact tendsto_stratifiedSum_finset hx)
  refine hlim.congr fun F ↦ integral_stratifiedSum_coe_finset F ?_ (fun a _ ↦ hsing_int a)
  exact (ae_ball_iff F.countable_toSet).mpr fun a _ ↦ hsing_summable a

/-- If for a.e. `x`, `K i x = 0` for every index `i` with `χ i = a`, then the fiber integral over
`{a}` vanishes. -/
theorem integral_stratifiedSum_singleton_eq_zero_of_ae {χ : ι → α} {K : ι → X → E} {a : α}
    (hzero : ∀ᵐ x ∂μ, ∀ i, χ i = a → K i x = 0) :
    ∫ x, stratifiedSum χ K {a} x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero] with x hx
  rw [stratifiedSum_def]
  have hterm : (fun i ↦ stratifiedTerm χ K {a} i x) = fun _ ↦ 0 := by
    funext i
    by_cases hi : χ i = a
    · rw [stratifiedTerm_apply_of_mem (Set.mem_singleton_iff.mpr hi), hx i hi]
    · exact stratifiedTerm_apply_of_notMem (Set.mem_singleton_iff.not.mpr hi) x
  simp [hterm]

/-- A measure-preserving measurable embedding `T : X → Y` transporting `K'` to `K ∘ T` a.e.
preserves the stratified Bochner integral. -/
theorem integral_stratifiedSum_eq_of_measurePreserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {χ : ι → α} {K : ι → Y → E} {K' : ι → X → E} (S : Set α) {T : X → Y}
    (hT : MeasurePreserving T μ ν) (hTe : MeasurableEmbedding T)
    (hK : ∀ᵐ x ∂μ, ∀ i, K' i x = K i (T x)) :
    ∫ x, stratifiedSum χ K' S x ∂μ = ∫ y, stratifiedSum χ K S y ∂ν := by
  have hcomp : stratifiedSum χ K' S =ᵐ[μ] fun x ↦ stratifiedSum χ K S (T x) := by
    filter_upwards [hK] with x hx
    rw [stratifiedSum_def, stratifiedSum_def]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : χ i ∈ S
    · rw [stratifiedTerm_apply_of_mem hi, stratifiedTerm_apply_of_mem hi, hx i]
    · rw [stratifiedTerm_apply_of_notMem hi, stratifiedTerm_apply_of_notMem hi]
  rw [integral_congr_ae hcomp]
  exact hT.integral_comp hTe (stratifiedSum χ K S)

end Bochner

end MeasureTheory
