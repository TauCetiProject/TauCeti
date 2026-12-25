/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Probability.Martingale.MaximalInequality.Family
import TauCeti.MeasureTheory.OuterMeasure.UniformCauchy
import TauCeti.Topology.Order.LeftRight

/-!
# Doob's inequality for a sequence of martingales that is a martingale in its index

Let `M n t` be a family of random variables in a Banach space, indexed by `n : ℕ` and by a time
`t` in a second-countable linear order. Suppose that for each `t ≤ T` the sequence `n ↦ M n t` is
a martingale for one filtration `𝒢`, that `t ↦ M N t - M m t` is a martingale for a filtration
`ℱ`, and that the paths `t ↦ M n t` are almost surely right-continuous before `T`. Then for
`m ≤ N` and `1 < p < ∞`

`‖⨆ n ∈ [m, N], ⨆ t ≤ T, ‖M n t - M m t‖‖ₚ ≤ (p / (p - 1)) ^ 2 ‖M N T - M m T‖ₚ`

(`TauCeti.eLpNorm_biSup_iSup_eNorm_sub_le`). One factor `p / (p - 1)` is Doob's inequality in `n`,
which holds for any countable family of martingales `n ↦ M n t`
(`TauCeti.eLpNorm_biSup_biSup_eNorm_sub_le`); the other is Doob's inequality in `t`.
Consequently, if the terminal values `M n T` form a Cauchy sequence in `Lᵖ`, then almost surely
the paths `t ↦ M n t` are uniformly Cauchy on `(-∞, T]`
(`TauCeti.ae_uniformCauchySeqOn_Iic_of_tendsto_eLpNorm`): the whole sequence, not only a
subsequence, is uniformly Cauchy.

The typical example is a sequence of compensated sums of the marks of a Poisson random measure
over increasing sets of marks: each is a martingale in time, and adding the independent,
mean-zero contribution of the next set of marks makes the sequence a martingale in `n` at every
time at once. This is how the compensated sum of the small jumps of a Lévy process is shown to
converge uniformly on bounded time intervals.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251, the proof of
  Theorem 9.12.
* J. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973; translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Section 3.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝒢 : Filtration ℕ mΩ}
  {M : ℕ → ι → Ω → E}

/-- **Doob's `Lᵖ` inequality for the increments of a countable family of martingales.** If
`n ↦ M n t` is a `𝒢`-martingale for every `t` in a countable set `S`, then for `m, N : ℕ` and
`1 < p < ∞`, the `Lᵖ` norm of `⨆ n ∈ [m, N], ⨆ t ∈ S, ‖M n t - M m t‖` is at most `p / (p - 1)`
times that of `⨆ t ∈ S, ‖M N t - M m t‖`. -/
theorem eLpNorm_biSup_biSup_eNorm_sub_le {S : Set ι} (hSc : S.Countable) {m N : ℕ}
    (hMn : ∀ t ∈ S, Martingale (fun n ↦ M n t) 𝒢 μ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ) p μ ≤
      p / (p - 1) * eLpNorm (fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ) p μ := by
  rcases lt_or_ge N m with hNm | hmN
  · simp [Icc_eq_empty (not_le.2 hNm)]
  have := hSc.to_subtype
  -- For each `t ∈ S`, `n ↦ ‖M n t - M (min m n) t‖` is a submartingale vanishing up to `m`.
  set u : S → ℕ → Ω → ℝ := fun t n ω ↦ ‖M n t ω - M (min m n) t ω‖
  have hu (t : S) : Submartingale (u t) 𝒢 μ :=
    ((hMn t t.property).sub ((hMn t t.property).const_min m)).norm
  have hL : (fun ω ↦ ⨆ t : S, ⨆ n ∈ Icc m N, ENNReal.ofReal (u t n ω)) =
      fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ := by
    ext ω
    simp only [u, ofReal_norm]
    refine le_antisymm (iSup_le fun t ↦ iSup₂_le fun n hn ↦ ?_)
      (iSup₂_le fun n hn ↦ iSup₂_le fun t ht ↦ ?_)
    · rw [min_eq_left hn.1]
      exact le_iSup₂_of_le (f := fun n (_ : n ∈ Icc m N) ↦ ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ) n hn
        (le_iSup₂ (f := fun t (_ : t ∈ S) ↦ ‖M n t ω - M m t ω‖ₑ) t.val t.property)
    · refine le_iSup_of_le ⟨t, ht⟩ <|
        le_iSup₂_of_le (f := fun n (_ : n ∈ Icc m N) ↦ ‖M n t ω - M (min m n) t ω‖ₑ) n hn ?_
      rw [min_eq_left hn.1]
  have hR : (fun ω ↦ ⨆ t : S, ENNReal.ofReal (u t N ω)) =
      fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ := by
    ext ω
    simp only [u, min_eq_left hmN, ofReal_norm, iSup_subtype']
  rw [← hL, ← hR]
  exact eLpNorm_iSup_biSup_ofReal_le hu (finite_Icc m N).countable (fun _ hn ↦ hn.2) hp hp_top

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {ℱ : Filtration ι mΩ} {T : ι}

/-- **Doob's `Lᵖ` inequality in two parameters.** Let `n ↦ M n t` be a `𝒢`-martingale for every
`t ≤ T`, let `t ↦ M N t - M m t` be an `ℱ`-martingale, and let the paths `t ↦ M n t`,
`m ≤ n ≤ N`, be almost surely right-continuous before `T`. For `1 < p < ∞`, the `Lᵖ` norm of
`⨆ n ∈ [m, N], ⨆ t ≤ T, ‖M n t - M m t‖` is at most `(p / (p - 1)) ^ 2` times that of
`M N T - M m T`. -/
theorem eLpNorm_biSup_iSup_eNorm_sub_le {m N : ℕ}
    (hMt : Martingale (M N - M m) ℱ μ) (hMn : ∀ t ≤ T, Martingale (fun n ↦ M n t) 𝒢 μ)
    (hcont : ∀ n ∈ Icc m N, ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ M n u ω) (Ioi t) t)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ≤ T, ‖M n t ω - M m t ω‖ₑ) p μ ≤
      (p / (p - 1)) ^ 2 * eLpNorm (M N T - M m T) p μ := by
  rcases lt_or_ge N m with hNm | hmN
  · simp [Icc_eq_empty (not_le.2 hNm)]
  have hm : m ∈ Icc m N := ⟨le_rfl, hmN⟩
  have hcont' : ∀ᵐ ω ∂μ, ∀ n ∈ Icc m N, ∀ t < T,
      ContinuousWithinAt (fun u ↦ M n u ω - M m u ω) (Ioi t) t := by
    filter_upwards [(eventually_all_finite (finite_Icc m N)).2 hcont] with ω hω n hn t ht
    exact (hω n hn t ht).sub (hω m hm t ht)
  -- One countable set of times `S ⊆ (-∞, T]` computes every running supremum of a
  -- right-continuous path.
  obtain ⟨S, hSc, hST, hS⟩ := TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  have hae : (fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ≤ T, ‖M n t ω - M m t ω‖ₑ) =ᵐ[μ]
      fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ := by
    filter_upwards [hcont'] with ω hω
    exact iSup_congr fun n ↦ iSup_congr fun hn ↦ (hS fun t ht ↦
      continuous_eNorm.continuousAt.comp_continuousWithinAt (hω n hn t ht)).symm
  have hR : eLpNorm (fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ) p μ ≤
      eLpNorm (fun ω ↦ ⨆ t ≤ T, ‖(M N - M m) t ω‖ₑ) p μ := by
    have hmeas : AEMeasurable (fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ) μ :=
      AEMeasurable.biSup S hSc fun t ht ↦ (((hMn t (hST ht)).integrable N).sub
        ((hMn t (hST ht)).integrable m)).aestronglyMeasurable.eNorm
    refine eLpNorm_mono_eNorm hmeas.aestronglyMeasurable fun ω ↦ ?_
    simp only [eNorm_eq_self, Pi.sub_apply]
    exact iSup₂_le fun t ht ↦
      le_iSup₂_of_le (f := fun t (_ : t ≤ T) ↦ ‖M N t ω - M m t ω‖ₑ) t (hST ht) le_rfl
  -- Doob in `n` over the countable set `S`, then Doob in `t` for the martingale `M N - M m`.
  calc eLpNorm (fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ≤ T, ‖M n t ω - M m t ω‖ₑ) p μ
      = eLpNorm (fun ω ↦ ⨆ n ∈ Icc m N, ⨆ t ∈ S, ‖M n t ω - M m t ω‖ₑ) p μ :=
        eLpNorm_congr_ae hae
    _ ≤ p / (p - 1) * eLpNorm (fun ω ↦ ⨆ t ∈ S, ‖M N t ω - M m t ω‖ₑ) p μ :=
        eLpNorm_biSup_biSup_eNorm_sub_le hSc (fun t ht ↦ hMn t (hST ht)) hp hp_top
    _ ≤ p / (p - 1) * (p / (p - 1) * eLpNorm ((M N - M m) T) p μ) := by
        gcongr
        exact hR.trans (hMt.eLpNorm_iSup_eNorm_le
          (hcont'.mono fun ω hω t ht ↦ hω N ⟨hmN, le_rfl⟩ t ht) hp hp_top)
    _ = (p / (p - 1)) ^ 2 * eLpNorm (M N T - M m T) p μ := by
        rw [← mul_assoc, sq, Pi.sub_apply]

/-- **Uniform convergence of a sequence of martingales that is a martingale in its index.** Let
`t ↦ M n t` be `ℱ`-martingales with almost surely right-continuous paths before `T`, let
`n ↦ M n t` be a `𝒢`-martingale for every `t ≤ T`, and let the terminal values `M n T` form a Cauchy
sequence in `Lᵖ` for some `1 < p < ∞`. Then almost surely the paths `t ↦ M n t` are uniformly
Cauchy on `(-∞, T]`. -/
theorem ae_uniformCauchySeqOn_Iic_of_tendsto_eLpNorm (hMt : ∀ n, Martingale (M n) ℱ μ)
    (hMn : ∀ t ≤ T, Martingale (fun n ↦ M n t) 𝒢 μ)
    (hcont : ∀ n, ∀ᵐ ω ∂μ, ∀ t < T, ContinuousWithinAt (fun u ↦ M n u ω) (Ioi t) t)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (hCauchy : Tendsto (fun m ↦ ⨆ N ≥ m, eLpNorm (M N T - M m T) p μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, UniformCauchySeqOn (fun n t ↦ M n t ω) atTop (Iic T) := by
  refine MeasureTheory.ae_uniformCauchySeqOn_of_tendsto_measure fun δ hδ0 hδ ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hc : (p / (p - 1)) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.div_ne_top hp_top (tsub_pos_of_lt hp).ne')
  -- Each exceedance set is an increasing union over `N` of exceedance sets of the maxima over
  -- `[m, N]`, which Chebyshev's inequality and the two-parameter Doob inequality control.
  have hbound (m : ℕ) : μ {ω | δ < ⨆ n ≥ m, ⨆ t ∈ Iic T, edist (M n t ω) (M m t ω)} ≤
      δ⁻¹ ^ p.toReal * ((p / (p - 1)) ^ 2 * ⨆ N ≥ m, eLpNorm (M N T - M m T) p μ) ^ p.toReal := by
    set g : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ n ∈ Icc m N, ⨆ t ≤ T, ‖M n t ω - M m t ω‖ₑ
    have hsub : {ω | δ < ⨆ n ≥ m, ⨆ t ∈ Iic T, edist (M n t ω) (M m t ω)} ⊆
        ⋃ N, {ω | δ < g N ω} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, lt_iSup_iff, mem_iUnion, g, eDist_eq_eNorm_sub, mem_Iic] at hω ⊢
      obtain ⟨n, hn, t, ht, h⟩ := hω
      exact ⟨n, n, ⟨hn, le_rfl⟩, t, ht, h⟩
    have hmono : Monotone fun N ↦ {ω | δ < g N ω} := fun N N' hNN' ω hω ↦ by
      simp only [mem_ofPred_eq, g] at hω ⊢
      exact hω.trans_le (biSup_mono fun n hn ↦ ⟨hn.1, hn.2.trans hNN'⟩)
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun N ↦ ?_
    rcases lt_or_ge N m with hNm | hmN
    · -- The block `[m, N]` is empty.
      have hempty : {ω | δ < g N ω} = ∅ := eq_empty_of_forall_notMem fun ω hω ↦
        (iSup₂_le fun n hn ↦ absurd (hn.1.trans hn.2) (not_le.2 hNm) : g N ω ≤ 0).not_gt
          (hδ0.trans hω)
      simp [hempty]
    have hle : {ω | δ < g N ω} ⊆ {ω | δ ≤ ‖g N ω‖ₑ} := fun ω hω ↦ by
      simpa only [mem_ofPred_eq, eNorm_eq_self] using le_of_lt hω
    calc μ {ω | δ < g N ω} ≤ μ {ω | δ ≤ ‖g N ω‖ₑ} := measure_mono hle
      _ ≤ δ⁻¹ ^ p.toReal * eLpNorm (g N) p μ ^ p.toReal :=
        meas_ge_le_mul_pow_eLpNorm_eNorm μ hp0 hp_top hδ0.ne' fun h ↦ absurd h hδ
      _ ≤ _ := by
        gcongr
        refine (eLpNorm_biSup_iSup_eNorm_sub_le ((hMt N).sub (hMt m)) hMn
          (fun n _ ↦ hcont n) hp hp_top).trans ?_
        gcongr
        exact le_iSup₂ (f := fun N (_ : N ≥ m) ↦ eLpNorm (M N T - M m T) p μ) N hmN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
  have h₁ : Tendsto (fun m ↦ ((p / (p - 1)) ^ 2 * ⨆ N ≥ m, eLpNorm (M N T - M m T) p μ) ^ p.toReal)
      atTop (𝓝 0) := by
    have h₀ := ENNReal.Tendsto.const_mul hCauchy (.inr hc)
    rw [mul_zero] at h₀
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hq] using
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp h₀
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul h₁
    (.inr (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.inv_ne_top.2 hδ0.ne')))

end TauCeti
