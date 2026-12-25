/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Series dominated pointwise by an `Lᵖ` function, or with summable `Lᵖ` seminorms

Let `fᵢ`, for `i` in a countable index type, be almost everywhere strongly measurable functions
with values in a normed group `E`, and let `G ∈ Lᵖ(μ)` be real-valued with
`∑_{i ∈ s} ‖fᵢ(x)‖ ≤ G(x)` for every finite set `s` and almost every `x`. Such a series need not
converge in the norm of `Lᵖ`: for `p = ∞`, indicators of disjoint sets of positive measure times
unit vectors give partial sums at distance one from the sum. It nevertheless behaves well in
every weaker sense:

* it converges absolutely at almost every point, when `E` is complete;
* any almost everywhere sum `F` satisfies `‖F(x)‖ ≤ G(x)`, so `F ∈ Lᵖ` with `‖F‖ₚ ≤ ‖G‖ₚ`;
* for finite `p` the partial sums converge to `F` in `Lᵖ`, by dominated convergence;
* for every measurable field `φ` of continuous linear maps with `‖φ‖ G` integrable, the series of
  integrals `∑ᵢ ∫ φ(x) (fᵢ(x)) dμ` has sum `∫ φ(x) (F(x)) dμ`. For `p = ∞` this applies to
  every `φ ∈ L¹(μ; E*)`, which is convergence of the partial sums in the weak-star sense. This
  needs no `Lᵖ` theory, and is `MeasureTheory.hasSum_integral_apply_of_ae_hasSum` in
  `TauCeti.MeasureTheory.Integral.DominatedConvergence`.

If instead the `Lᵖ` seminorms of the terms of a sequence are summable, with `1 ≤ p ≤ ∞`, then the
partial sums converge in `Lᵖ` to any almost everywhere sum, also for `p = ∞`.

The main application of dominated series is to `∑ᵢ gᵢ ⊗ vᵢ` with scalar coefficients `gᵢ` satisfying
`∑ᵢ ‖gᵢ‖ ≤ G` and bounded vectors `‖vᵢ‖ ≤ C`. Such series arise when a positive operator on
scalar `L∞` is applied termwise to a countably valued vector function.

## Main declarations

* `MeasureTheory.ae_hasSum_tsum_of_forall_sum_norm_le`: almost everywhere absolute convergence.
* `MeasureTheory.ae_norm_le_of_ae_hasSum`: the pointwise bound `‖F(x)‖ ≤ G(x)`.
* `MeasureTheory.eLpNorm_le_of_ae_hasSum`: the bound `‖F‖ₚ ≤ ‖G‖ₚ`.
* `MeasureTheory.memLp_of_ae_hasSum`: the sum lies in `Lᵖ`.
* `MeasureTheory.tendsto_eLpNorm_sum_sub_of_ae_hasSum`: convergence in `Lᵖ` for `p ≠ ∞`.
* `MeasureTheory.tendsto_eLpNorm_sum_range_sub`: for `1 ≤ p`, summable `Lᵖ` seminorms of the terms
  give convergence of the partial sums in `Lᵖ`.
* `MeasureTheory.Lp.exists_ae_hasSum_of_forall_sum_norm_le`: existence of the sum in `Lᵖ`.
* `MeasureTheory.Lp.exists_ae_hasSum_smul_of_forall_sum_norm_le`: the series `∑ᵢ gᵢ ⊗ vᵢ`, with
  `‖F‖ₚ ≤ C ‖G‖ₚ`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {f : ι → α → E} {G : α → ℝ} {F : α → E}

/-- If the finite partial sums of `‖fᵢ(x)‖` are bounded by `G(x)` and `∑ᵢ fᵢ(x) = F(x)`, then
`‖F(x)‖ ≤ G(x)`, at almost every point. -/
theorem ae_norm_le_of_ae_hasSum (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (F x)) : ∀ᵐ x ∂μ, ‖F x‖ ≤ G x := by
  filter_upwards [hfG, hF] with x hx hFx
  exact le_of_tendsto' hFx.norm fun s => (norm_sum_le _ _).trans (hx s)

/-- **Dominated series converge absolutely almost everywhere.** If the finite partial sums of
`‖fᵢ(x)‖` are bounded by `G(x)` at almost every point, with values in a complete space, then
`∑ᵢ fᵢ(x)` converges to `∑' i, fᵢ(x)` at almost every point. -/
theorem ae_hasSum_tsum_of_forall_sum_norm_le [CompleteSpace E]
    (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x) :
    ∀ᵐ x ∂μ, HasSum (fun i => f i x) (∑' i, f i x) := by
  filter_upwards [hfG] with x hx
  exact ((summable_of_sum_le (fun i => norm_nonneg _) hx).of_norm).hasSum

/-- The almost everywhere sum of a countable family of almost everywhere strongly measurable
functions whose partial sums of norms are bounded by `G` has `Lᵖ` seminorm at most that of `G`. -/
theorem eLpNorm_le_of_ae_hasSum [Countable ι] (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (F x)) : eLpNorm F p μ ≤ eLpNorm G p μ :=
  eLpNorm_mono_ae_real (aestronglyMeasurable_of_ae_hasSum hf hF) (ae_norm_le_of_ae_hasSum hfG hF)

/-- **Dominated series in `Lᵖ`.** The almost everywhere sum of a countable family of almost
everywhere strongly measurable functions whose partial sums of norms are bounded by `G ∈ Lᵖ`
lies in `Lᵖ`. -/
theorem memLp_of_ae_hasSum [Countable ι] (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hG : MemLp G p μ) (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (F x)) : MemLp F p μ :=
  hG.mono' (aestronglyMeasurable_of_ae_hasSum hf hF) (ae_norm_le_of_ae_hasSum hfG hF)

/-- **Dominated series converge in `Lᵖ` for finite `p`.** If the partial sums of norms of a
countable family are bounded by `G ∈ Lᵖ` with `p ≠ ∞`, its finite partial sums converge in `Lᵖ`
to its almost everywhere sum. -/
theorem tendsto_eLpNorm_sum_sub_of_ae_hasSum [Countable ι] (hp : p ≠ ∞)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hG : MemLp G p μ)
    (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x)
    (hF : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (F x)) :
    Tendsto (fun s : Finset ι => eLpNorm (fun x => ∑ i ∈ s, f i x - F x) p μ) atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hp
    (.of_forall fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ => hf i) hG
    (.of_forall fun s => ?_) hF
  filter_upwards [hfG, ae_norm_le_of_ae_hasSum hfG hF] with x hx hFx
  have hsum : ‖∑ i ∈ s, f i x‖ₑ ≤ ‖G x‖ₑ :=
    eNorm_le_iff_norm_le.2 (((norm_sum_le _ _).trans (hx s)).trans (Real.le_norm_self _))
  have hlim : ‖F x‖ₑ ≤ ‖G x‖ₑ := eNorm_le_iff_norm_le.2 (hFx.trans (Real.le_norm_self _))
  calc ‖∑ i ∈ s, f i x - F x‖ₑ ≤ ‖∑ i ∈ s, f i x‖ₑ + ‖F x‖ₑ := eNorm_sub_le
    _ ≤ ‖G x‖ₑ + ‖G x‖ₑ := add_le_add hsum hlim
    _ = (2 : ℝ≥0) * ‖G x‖ₑ := by rw [ENNReal.coe_ofNat, two_mul]

/-- **Series with summable `Lᵖ` seminorms converge in `Lᵖ`.** Let `1 ≤ p ≤ ∞`. If a series of
functions `u n` converges unconditionally (`HasSum`) to `g x` for almost every `x` and the `Lᵖ`
seminorms of the `u n` are summable, then its partial sums converge to `g` in `Lᵖ`. -/
theorem tendsto_eLpNorm_sum_range_sub {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → α → E} {g : α → E} (hp : 1 ≤ p) (hsum : ∀ᵐ x ∂μ, HasSum (fun n ↦ u n x) (g x))
    (hfin : ∑' n, eLpNorm (u n) p μ ≠ ∞) :
    Tendsto (fun N ↦ eLpNorm ((∑ n ∈ Finset.range N, u n) - g) p μ) atTop (𝓝 0) := by
  have hu : ∀ n, AEStronglyMeasurable (u n) μ := fun n ↦
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_tsum_ne_top hfin n)
  have hpart : ∀ N, AEStronglyMeasurable (∑ n ∈ Finset.range N, u n) μ := fun N ↦
    Finset.aestronglyMeasurable_sum _ fun n _ ↦ hu n
  have hg : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hpart (hsum.mono fun x hx ↦ ?_)
    simpa only [Finset.sum_apply] using hx.tendsto_sum_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ hfin) (fun _ ↦ zero_le) fun N ↦ ?_
  -- The error is the sum of the tail, so Minkowski's inequality for series bounds it.
  have htail : ∀ᵐ x ∂μ, ‖((∑ n ∈ Finset.range N, u n) - g) x‖ₑ ≤ ‖∑' n, ‖u (n + N) x‖ₑ‖ₑ := by
    filter_upwards [hsum] with x hx
    have hxN : HasSum (fun n ↦ u (n + N) x) (g x - ∑ n ∈ Finset.range N, u n x) := by
      refine (hasSum_nat_add_iff (f := fun n ↦ u n x)
        (g := g x - ∑ n ∈ Finset.range N, u n x) N).2 ?_
      rwa [sub_add_cancel]
    rw [Pi.sub_apply, Finset.sum_apply, eNorm_sub_rev, eNorm_eq_self]
    exact hxN.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
  calc eLpNorm ((∑ n ∈ Finset.range N, u n) - g) p μ
      ≤ eLpNorm (fun x ↦ ∑' n, ‖u (n + N) x‖ₑ) p μ := eLpNorm_mono_eNorm_ae ((hpart N).sub hg) htail
    _ ≤ ∑' n, eLpNorm (fun x ↦ ‖u (n + N) x‖ₑ) p μ :=
        eLpNorm_tsum_le (fun n ↦ (hu (n + N)).eNorm) hp
    _ = ∑' n, eLpNorm (u (n + N)) p μ := tsum_congr fun n ↦ eLpNorm_eNorm _ (hu (n + N))

namespace Lp

/-- **The sum of a dominated series in `Lᵖ`.** If the partial sums of norms of a countable family
of almost everywhere strongly measurable functions with values in a Banach space are bounded by
`G ∈ Lᵖ`, the series converges absolutely almost everywhere to an element of `Lᵖ` whose norm is
at most `‖G‖ₚ`. -/
theorem exists_ae_hasSum_of_forall_sum_norm_le [CompleteSpace E] [Countable ι]
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hG : MemLp G p μ)
    (hfG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖f i x‖ ≤ G x) :
    ∃ F : Lp E p μ, (∀ᵐ x ∂μ, HasSum (fun i => f i x) (F x)) ∧
      ‖F‖ ≤ (eLpNorm G p μ).toReal := by
  have hF := ae_hasSum_tsum_of_forall_sum_norm_le hfG
  have hmem := memLp_of_ae_hasSum hf hG hfG hF
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · filter_upwards [hF, hmem.coeFn_toLp] with x hx hxF
    rwa [hxF]
  · rw [norm_toLp]
    exact ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_le_of_ae_hasSum hf hfG hF)

/-- **Series of scalar multiples of bounded vectors.** Let `gᵢ` be almost everywhere strongly
measurable scalar functions whose partial sums of absolute values are bounded by `G ∈ Lᵖ`, and let
`‖vᵢ‖ ≤ C` in a Banach space. Then `∑ᵢ gᵢ(x) vᵢ` converges absolutely almost everywhere to an
element of `Lᵖ` of norm at most `C ‖G‖ₚ`. -/
theorem exists_ae_hasSum_smul_of_forall_sum_norm_le {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [CompleteSpace E] [Countable ι] {g : ι → α → 𝕜}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) (hG : MemLp G p μ)
    (hgG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖g i x‖ ≤ G x) {v : ι → E} {C : ℝ≥0}
    (hv : ∀ i, ‖v i‖ ≤ C) :
    ∃ F : Lp E p μ, (∀ᵐ x ∂μ, HasSum (fun i => g i x • v i) (F x)) ∧
      ‖F‖ ≤ C * (eLpNorm G p μ).toReal := by
  have hCG : ∀ᵐ x ∂μ, ∀ s : Finset ι, ∑ i ∈ s, ‖g i x • v i‖ ≤ C * G x := by
    filter_upwards [hgG] with x hx s
    calc ∑ i ∈ s, ‖g i x • v i‖ ≤ ∑ i ∈ s, C * ‖g i x‖ := by
          gcongr with i
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)
      _ ≤ C * G x := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hx s) C.coe_nonneg
  obtain ⟨F, hF, hFn⟩ := exists_ae_hasSum_of_forall_sum_norm_le
    (fun i => (hg i).smul_const (v i)) (hG.const_smul (C : ℝ)) hCG
  refine ⟨F, hF, hFn.trans_eq ?_⟩
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg C.coe_nonneg]

end Lp

end MeasureTheory
