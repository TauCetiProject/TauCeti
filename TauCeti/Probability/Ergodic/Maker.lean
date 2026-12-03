/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ergodic.PointwiseErgodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Ergodic.InvariantSigma

/-!
# Maker's ergodic theorem

Let `T` be a measure-preserving endomorphism of a finite measure space `(Ω, μ)` and let `g n`
be observables valued in a real Banach space, converging almost everywhere to `f` and dominated
by one integrable function `G`. Then the averages
`(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (n - 1 - k) (T^[k] x)`, in which the observable used at time
`k` depends on the remaining time `n - 1 - k`, converge almost everywhere to the conditional
expectation `μ[f | MeasurableSpace.invariants T]`
(`MeasureTheory.MeasurePreserving.ae_tendsto_inv_smul_sum_comp_iterate_condExp`).

For a constant sequence this is Birkhoff's pointwise ergodic theorem, which the proof uses. The
error against the Birkhoff average of `f` is bounded by the Birkhoff averages of the tail
suprema `D N = ⨆ j, ‖g (N + j) - f‖`, which converge to `μ[D N | invariants T]`, plus the last `N`
terms, which are controlled by the Birkhoff averages of `G`. Finally `μ[D N | invariants T]`
is small for some `N` almost everywhere, by Markov's inequality and dominated convergence of
`∫ D N` to `0`.

This is the averaging step of the martingale proof of the Shannon–McMillan–Breiman theorem, where
`g k` is the conditional information of a partition given its next `k` iterates.

## Main results

* `MeasureTheory.MeasurePreserving.ae_tendsto_inv_smul_sum_comp_iterate_condExp`: Maker's
  ergodic theorem.
* `Ergodic.ae_tendsto_inv_smul_sum_comp_iterate_integral`: the ergodic form, with limit
  `∫ f ∂μ` on a probability space.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Filter Topology Finset

namespace MeasureTheory

/-- If nonnegative functions `D N` have integrals tending to `0`, then almost everywhere some
conditional expectation `μ[D N | m]` is below any given `ε > 0`, by Markov's inequality. -/
theorem ae_exists_condExp_lt_of_tendsto_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ N, 0 ≤ᵐ[μ] D N)
    (hD : Tendsto (fun N ↦ ∫ y, D N y ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ N, μ[D N | m] x < ε := by
  rw [ae_iff]
  simp only [not_exists, not_lt]
  have hbound (N : ℕ) : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ (∫ y, D N y ∂μ) / ε := by
    rw [le_div_iff₀ hε, mul_comm, ← integral_condExp hm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono
      (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hx N)) hε.le).trans
      (mul_meas_ge_le_integral_of_nonneg (condExp_nonneg (hD_nonneg N)) integrable_condExp ε)
  have h0 : μ.real {x | ∀ N, ε ≤ μ[D N | m] x} ≤ 0 :=
    ge_of_tendsto' (by simpa using hD.div_const ε) hbound
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)

end MeasureTheory

namespace MeasureTheory.MeasurePreserving

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}

omit [MeasurableSpace Ω] in
/-- If Birkhoff averages of `h` converge at `x`, so do the sums `S_M h x` divided by `M + N`. -/
private theorem tendsto_inv_add_mul_birkhoffSum {h : Ω → ℝ} {x : Ω} {c : ℝ} (N : ℕ)
    (hB : Tendsto (fun M ↦ birkhoffAverage ℝ T h M x) atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ)⁻¹ * birkhoffSum T h M x) atTop (𝓝 c) := by
  have hrat := tendsto_natCast_div_add_atTop (N : ℝ)
  have key (M : ℕ) : ((M + N : ℕ) : ℝ)⁻¹ * birkhoffSum T h M x =
      (M : ℝ) / (M + N) * birkhoffAverage ℝ T h M x := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [birkhoffSum]
    rw [birkhoffAverage, smul_eq_mul, Nat.cast_add]
    field_simp
  have h := hrat.mul hB
  rw [one_mul] at h
  refine h.congr fun M ↦ ?_
  rw [key M]

omit [MeasurableSpace Ω] [CompleteSpace E] in
/-- The error of the averages against the Birkhoff average of `f` at time `M + N`, given bounds
along the orbit of `x` by a tail supremum `D` and by `2 * G`. -/
private theorem norm_inv_smul_sum_sub_birkhoffAverage_le {g : ℕ → Ω → E} {f : Ω → E}
    {D G : Ω → ℝ} {x : Ω} {N : ℕ}
    (hD : ∀ k j, ‖g (N + j) (T^[k] x) - f (T^[k] x)‖ ≤ D (T^[k] x))
    (hG : ∀ k n, ‖g n (T^[k] x) - f (T^[k] x)‖ ≤ 2 * G (T^[k] x)) (M : ℕ) :
    ‖((M + N : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (M + N), g (M + N - 1 - k) (T^[k] x) -
      birkhoffAverage ℝ T f (M + N) x‖ ≤ ((M + N : ℕ) : ℝ)⁻¹ * (birkhoffSum T D M x +
        2 * (birkhoffSum T G (M + N) x - birkhoffSum T G M x)) := by
  rw [birkhoffAverage, birkhoffSum, ← smul_sub, ← sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [sum_range_add, birkhoffSum, birkhoffSum, birkhoffSum, sum_range_add, add_sub_cancel_left,
    mul_sum]
  refine add_le_add (sum_le_sum fun j hj ↦ ?_) (sum_le_sum fun j _ ↦ hG (M + j) _)
  have hj : M + N - 1 - j = N + (M - 1 - j) := by
    rw [mem_range] at hj
    omega
  rw [hj]
  exact hD j (M - 1 - j)

omit [MeasurableSpace Ω] in
/-- The bound of `norm_inv_smul_sum_sub_birkhoffAverage_le` tends to the limit of the Birkhoff
averages of `D` when those of `D` and `G` converge. -/
private theorem tendsto_inv_mul_birkhoffSum_add {D G : Ω → ℝ} {x : Ω} {cD cG : ℝ} (N : ℕ)
    (hBD : Tendsto (fun M ↦ birkhoffAverage ℝ T D M x) atTop (𝓝 cD))
    (hBG : Tendsto (fun M ↦ birkhoffAverage ℝ T G M x) atTop (𝓝 cG)) :
    Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ)⁻¹ * (birkhoffSum T D M x +
      2 * (birkhoffSum T G (M + N) x - birkhoffSum T G M x))) atTop (𝓝 cD) := by
  have h1 := tendsto_inv_add_mul_birkhoffSum (T := T) N hBD
  have h2 := tendsto_inv_add_mul_birkhoffSum (T := T) N hBG
  have h3 : Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ)⁻¹ * birkhoffSum T G (M + N) x) atTop
      (𝓝 cG) := by
    simpa [birkhoffAverage] using (tendsto_add_atTop_iff_nat N).2 hBG
  have := h1.add ((h3.sub h2).const_mul 2)
  simp only [sub_self, mul_zero, add_zero] at this
  refine this.congr fun M ↦ ?_
  ring

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- If `u n → v`, the tail suprema `⨆ j, ‖u (N + j) - v‖` tend to `0`. -/
private theorem tendsto_iSup_norm_add_sub {u : ℕ → E} {v : E}
    (h : Tendsto u atTop (𝓝 v)) : Tendsto (fun N ↦ ⨆ j, ‖u (N + j) - v‖) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  refine (ciSup_le fun j ↦ ?_).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  exact (hN₀ (N + j) (by omega)).le

/-- **Maker's ergodic theorem.** Let `T` be a measure-preserving endomorphism of a finite measure
space and let `g n` be almost everywhere strongly measurable observables, valued in a real Banach
space, with `‖g n‖ ≤ G` almost everywhere for one integrable `G`, converging almost everywhere to
`f`. Then `(n : ℝ)⁻¹ • ∑ k ∈ range n, g (n - 1 - k) (T^[k] x)` converges almost everywhere to
`μ[f | MeasurableSpace.invariants T] x`. -/
theorem ae_tendsto_inv_smul_sum_comp_iterate_condExp (hT : MeasurePreserving T μ μ)
    {g : ℕ → Ω → E} {f : Ω → E} {G : Ω → ℝ} (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hG : Integrable G μ) (hgG : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ G x)
    (hgf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, g (n - 1 - k) (T^[k] x))
      atTop (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  -- the good set, where the domination and the convergence hold
  set P : Ω → Prop := fun y ↦ (∀ n, ‖g n y‖ ≤ G y) ∧ Tendsto (fun n ↦ g n y) atTop (𝓝 (f y))
  have hP : ∀ᵐ y ∂μ, P y := (ae_all_iff.2 hgG).and hgf
  have hfG {y : Ω} (hy : P y) : ‖f y‖ ≤ G y := le_of_tendsto' hy.2.norm hy.1
  have hf_meas : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae _ hg hgf
  have hf : Integrable f μ := hG.mono' hf_meas (hP.mono fun y hy ↦ hfG hy)
  have hgf_le {y : Ω} (hy : P y) (n : ℕ) : ‖g n y - f y‖ ≤ 2 * G y := by
    linarith [norm_sub_le (g n y) (f y), hy.1 n, hfG hy]
  -- the tail suprema `D N`, integrable and with integrals tending to `0`
  set D : ℕ → Ω → ℝ := fun N y ↦ ⨆ j, ‖g (N + j) y - f y‖
  have hbdd {y : Ω} (hy : P y) (N : ℕ) : BddAbove (Set.range fun j ↦ ‖g (N + j) y - f y‖) :=
    ⟨2 * G y, Set.forall_mem_range.2 fun j ↦ hgf_le hy (N + j)⟩
  have hD_nonneg (N : ℕ) (y : Ω) : 0 ≤ D N y := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hD_bound (N : ℕ) : ∀ᵐ y ∂μ, ‖D N y‖ ≤ 2 * G y := hP.mono fun y hy ↦ by
    rw [Real.norm_of_nonneg (hD_nonneg N y)]
    exact ciSup_le fun j ↦ hgf_le hy (N + j)
  have hD_int (N : ℕ) : Integrable (D N) μ :=
    (hG.const_mul 2).mono' (AEMeasurable.iSup fun j ↦
      ((hg (N + j)).sub hf_meas).norm.aemeasurable).aestronglyMeasurable (hD_bound N)
  have hD_lim : ∀ᵐ y ∂μ, Tendsto (fun N ↦ D N y) atTop (𝓝 0) :=
    hP.mono fun _ hy ↦ tendsto_iSup_norm_add_sub hy.2
  have hD_int_lim : Tendsto (fun N ↦ ∫ y, D N y ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun y ↦ 2 * G y)
      (fun N ↦ (hD_int N).aestronglyMeasurable) (hG.const_mul 2) hD_bound hD_lim
  have hsmall : ∀ᵐ x ∂μ, ∀ k : ℕ, ∃ N, μ[D N | MeasurableSpace.invariants T] x < 1 / (k + 1) :=
    ae_all_iff.2 fun k ↦ ae_exists_condExp_lt_of_tendsto_integral
      (MeasurableSpace.invariants_le T) (fun N ↦ Eventually.of_forall (hD_nonneg N))
      hD_int_lim Nat.one_div_pos_of_nat
  have horbit : ∀ᵐ x ∂μ, ∀ k, P (T^[k] x) :=
    ae_all_iff.2 fun k ↦ (hT.iterate k).quasiMeasurePreserving.ae hP
  filter_upwards [hsmall, horbit, hT.ae_tendsto_birkhoffAverage_condExp hf,
    hT.ae_tendsto_birkhoffAverage_condExp hG,
    ae_all_iff.2 fun N ↦ hT.ae_tendsto_birkhoffAverage_condExp (hD_int N)]
    with x hsmall horb hBf hBG hBD
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N, hN⟩ := hsmall k
  have hbound := norm_inv_smul_sum_sub_birkhoffAverage_le (T := T) (g := g) (f := f) (D := D N)
      (G := G) (N := N) (fun k j ↦ le_ciSup (hbdd (horb k) N) j) (fun k n ↦ hgf_le (horb k) n)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (((tendsto_inv_mul_birkhoffSum_add N (hBD N) hBG).eventually (gt_mem_nhds
      (hN.trans hk))).and (((tendsto_add_atTop_iff_nat N).2 hBf).eventually
        (Metric.ball_mem_nhds _ (half_pos hε))))
  refine ⟨M₀ + N, fun n hn ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = M + N := ⟨n - N, by omega⟩
  obtain ⟨h₁, h₂⟩ := hM₀ M (by omega)
  rw [dist_eq_norm] at h₂ ⊢
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (birkhoffAverage ℝ T f (M + N) x) _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt ((hbound M).trans h₁.le) h₂
    _ = ε := add_halves ε

end MeasureTheory.MeasurePreserving

namespace Ergodic

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- **Maker's ergodic theorem, ergodic case.** For an ergodic measure-preserving endomorphism of a
probability space and observables `g n → f` almost everywhere, dominated by one integrable
function, `(n : ℝ)⁻¹ • ∑ k ∈ range n, g (n - 1 - k) (T^[k] x)` converges almost everywhere to
`∫ f ∂μ`. -/
theorem ae_tendsto_inv_smul_sum_comp_iterate_integral (hT : Ergodic T μ)
    {g : ℕ → Ω → E} {f : Ω → E} {G : Ω → ℝ} (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hG : Integrable G μ) (hgG : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ G x)
    (hgf : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, g (n - 1 - k) (T^[k] x))
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_inv_smul_sum_comp_iterate_condExp hg hG hgG
    hgf, hT.toPreErgodic.condExp_invariants_ae_eq_integral f] with x hx hEx
  rwa [hEx] at hx

end Ergodic
