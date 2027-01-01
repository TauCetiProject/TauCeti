/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Duality.L2
import TauCeti.MeasureTheory.Function.LpSeminorm.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.HolderEquality

/-!
# Reverse square function inequalities by duality

Let `F` be an inner product space over `𝕜 = ℝ` or `ℂ`, let `Bᵢ` be bounded operators on
`L²(μ, F)` over any measure space, and let `S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` be their square function.
Suppose that every `Bᵢ f` only sees the operators `Bₖ` with `k` in a finite window
`W i`, in the sense that `⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`, that the windows have bounded
overlap, and that partial sums `∑_{i ∈ t N} Bᵢ f` tend to `f`. Then a square function inequality
`‖S g‖_q ≤ C ‖g‖_q` at an exponent `q` gives the reverse inequality `‖f‖_p ≤ L C ‖S f‖_p` at
the conjugate exponent `p`, where `L` bounds the window sizes and overlaps
(`TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`).

The proof pairs `f` with functions `g ∈ L²` in the unit ball of `L^q`, which norm `f` in `Lᵖ`
(`MeasureTheory.Lp.exists_eLpNorm_le_one_and_lt_re_inner`): the window identity and
Cauchy–Schwarz for the banded double sum bound `|⟪∑_{i ∈ t N} Bᵢ f, g⟫|` by `L ∫ S f · S g`
(`TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`), and Hölder's inequality and the
square function inequality for `g` bound this by `L C ‖S f‖_p ‖g‖_q`.

This is the duality step of the Littlewood–Paley theorem for Fourier multipliers on `ℝᵈ`. The
pairing bound also holds for two finite families of functions, by Cauchy–Schwarz at every point
(`TauCeti.enorm_sum_integral_inner_le_lintegral_sum_enorm_sq_rpow_mul`); with Hölder's inequality
(`TauCeti.lintegral_mul_le_eLpNorm_mul_eLpNorm`) it gives the dual square function inequality for
the periodic blocks on the torus.

For `p < ∞`, the tails of a square function with finite `Lᵖ` seminorm tend to zero, so a series in
`Lᵖ` whose finite sums are bounded by their square functions converges unconditionally as soon as
its square function has finite `Lᵖ` seminorm
(`TauCeti.summable_of_forall_eLpNorm_sum_le_mul_eLpNorm_sum_enorm_sq_rpow`). This gives the
reverse square function inequality for the periodic blocks on the torus.

At `p = ∞` the reverse inequality can fail. If pieces `gᵢ` have partial sums growing linearly in
`L^∞`, while each `Bⱼ gᵢ` vanishes off a window `s i` of bounded size, the windows are disjoint and
`‖Bⱼ gᵢ‖_∞` is bounded, then the square function of `∑_{i < N} gᵢ` only grows like `√N`, and no
constant `C` gives `‖f‖_∞ ≤ C ‖S f‖_∞`. For Littlewood–Paley blocks such pieces are a lacunary
sum of functions peaking at one point.

## Main results

* `TauCeti.eLpNorm_tsum_enorm_sq_rpow_eq_iSup`: the `Lᵖ` seminorm of a square function is the
  supremum of those of its truncations to finitely many terms.
* `TauCeti.tendsto_eLpNorm_tsum_nat_add`: at a finite exponent, the tails of a square function in
  `Lᵖ` tend to zero in `Lᵖ`.
* `TauCeti.eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le`: the duality step, from any bound
  `|⟪f, g⟫| ≤ K ∫ S f · S' g` with `‖S' g‖_q ≤ C ‖g‖_q`.
* `TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`: the pairing bound.
* `TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow`: the reverse square function inequality.
* `TauCeti.enorm_sum_integral_inner_le_lintegral_sum_enorm_sq_rpow_mul`: the pairing bound for two
  finite families of functions, by Cauchy–Schwarz at every point, and
  `TauCeti.enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul`, its form for elements of `L²`.
* `TauCeti.enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul` and
  `TauCeti.eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto`: the same for two families `Bᵢ`,
  `B'ᵢ` with `⟪f, g⟫ = ∑ᵢ ⟪Bᵢ f, B'ᵢ g⟫`, which allows weighted blocks.
* `TauCeti.tendsto_eLpNorm_tsum_compl_enorm_sq_rpow_atTop_zero`: for `p < ∞`, the tails of a
  square function with finite `Lᵖ` seminorm tend to zero, and
  `TauCeti.summable_of_forall_eLpNorm_sum_le_mul_eLpNorm_sum_enorm_sq_rpow`: a series in `Lᵖ` whose
  finite sums are bounded by their square functions converges unconditionally as soon as its
  square function has finite `Lᵖ` seminorm.
* `TauCeti.eLpNorm_top_tsum_enorm_sq_rpow_sum_le`: the `L^∞` bound for the square function of a
  sum of lacunary pieces.
* `TauCeti.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow`: lacunary pieces defeat
  the reverse inequality at `p = ∞`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 6.1 (the reverse Littlewood–Paley inequality by duality).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

variable {α ι 𝕜 F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Truncation of the square function.** The square function `(∑ⱼ ‖gⱼ‖²)^{1/2}` of a sequence
of almost everywhere strongly measurable functions is the increasing limit of its truncations
`(∑_{j < J} ‖gⱼ‖²)^{1/2}`, so its `Lᵖ` seminorm is the supremum of theirs. -/
theorem eLpNorm_tsum_enorm_sq_rpow_eq_iSup {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {g : ℕ → α → ε} (hg : ∀ j, AEStronglyMeasurable (g j) μ) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ =
      ⨆ J, eLpNorm (fun x ↦ (∑ j ∈ Finset.range J, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  simp_rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  exact eLpNorm_iSup_eq_iSup_eLpNorm
    (fun J ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hg j).eNorm.pow_const 2).pow_const _)
    (.of_forall fun x a b hab ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)) (by norm_num))

/-- **The tails of a square function in `Lᵖ` tend to zero in `Lᵖ`.** Let `q < ∞` and let `aⱼ` be
almost everywhere measurable `ℝ≥0∞`-valued functions, typically `aⱼ = ‖gⱼ‖ₑ ^ 2`. If
`(∑ⱼ aⱼ)^{1/2}` lies in `L^q`, then the `L^q` seminorms of the tails `(∑ⱼ a_{j + n})^{1/2}` tend to
zero, by dominated convergence. -/
theorem tendsto_eLpNorm_tsum_nat_add {q : ℝ≥0∞} (hq_top : q ≠ ∞)
    {a : ℕ → α → ℝ≥0∞} (ha : ∀ j, AEMeasurable (a j) μ)
    (hfin : eLpNorm (fun x ↦ (∑' j, a j x) ^ (2⁻¹ : ℝ)) q μ < ∞) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ (∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) q μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x ↦ (∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) μ :=
    (AEMeasurable.tsum fun j ↦ ha (j + n)).pow_const _
  -- At `q = 0` the seminorm of every measurable function vanishes.
  rcases eq_or_ne q 0 with rfl | hq0
  · simp_rw [fun n ↦ eLpNorm_exponent_zero (hmeas n).aestronglyMeasurable]
    exact tendsto_const_nhds
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hm0 : AEMeasurable (fun x ↦ (∑' j, a j x) ^ (2⁻¹ : ℝ)) μ := hmeas 0
  simp_rw [fun n ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hmeas n).aestronglyMeasurable,
    eNorm_eq_self]
  have hint : ∫⁻ x, ((∑' j, a j x) ^ (2⁻¹ : ℝ)) ^ q.toReal ∂μ ≠ ∞ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top
      hm0.aestronglyMeasurable).1 hfin
    simpa only [eNorm_eq_self] using h.ne
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ((∑' j, a (j + n) x) ^ (2⁻¹ : ℝ)) ^ q.toReal ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' _ (fun n ↦ (hmeas n).pow_const _)
      (fun n ↦ .of_forall fun x ↦ ?_) hint ?_
    · refine ENNReal.rpow_le_rpow (ENNReal.rpow_le_rpow ?_ (by norm_num)) hq.le
      exact tsum_comp_le_tsum_of_injective (add_left_injective n) fun j ↦ a j x
    · filter_upwards [ae_lt_top' (hm0.pow_const _) hint] with x hx
      have hx' : ∑' j, a j x ≠ ∞ := fun h ↦ by
        simp [h, ENNReal.top_rpow_of_pos, hq] at hx
      have h := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp
        (ENNReal.tendsto_sum_nat_add (fun j ↦ a j x) hx')
      have h' := ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _).comp h
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos, hq] using h'
  rw [lintegral_zero] at hlim
  have h := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp hlim
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos, hq] using h

/-- **The pairing bound.** Let `Bᵢ` be bounded operators on `L²(μ, F)` and let `W i` be finite
windows, each with at most `L` elements, such that every index lies in at most `L` of them and
`⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`. Then for every finite set `t` of indices,
`|⟪∑_{i ∈ t} Bᵢ f, g⟫| ≤ L ∫ S f · S g`, where `S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}`. -/
theorem enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow [DecidableEq ι]
    (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (W : ι → Finset ι) {L : ℕ} (hWL : ∀ i, (W i).card ≤ L)
    (hWL' : ∀ (s : Finset ι) (k : ι), (s.filter (k ∈ W ·)).card ≤ L)
    (hW : ∀ i f g, ⟪B i f, g⟫_𝕜 = ∑ k ∈ W i, ⟪B i f, B k g⟫_𝕜) (t : Finset ι)
    (f g : Lp F 2 μ) :
    ‖⟪∑ i ∈ t, B i f, g⟫_𝕜‖ₑ ≤
      L * ∫⁻ x, (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑' k, ‖B k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
  have hmeas : ∀ i k, AEMeasurable (fun x ↦ ‖B i f x‖ₑ * ‖B k g x‖ₑ) μ :=
    fun i k ↦ (Lp.aestronglyMeasurable _).eNorm.mul (Lp.aestronglyMeasurable _).eNorm
  calc ‖⟪∑ i ∈ t, B i f, g⟫_𝕜‖ₑ
      = ‖∑ i ∈ t, ∑ k ∈ W i, ∫ x, ⟪B i f x, B k g x⟫_𝕜 ∂μ‖ₑ := by
        rw [sum_inner]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [hW]
        simp only [L2.inner_def]
    _ ≤ ∑ i ∈ t, ∑ k ∈ W i, ∫⁻ x, ‖B i f x‖ₑ * ‖B k g x‖ₑ ∂μ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _)))
    _ = ∫⁻ x, ∑ i ∈ t, ∑ k ∈ W i, ‖B i f x‖ₑ * ‖B k g x‖ₑ ∂μ := by
        rw [lintegral_finsetSum' _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas i k]
        exact Finset.sum_congr rfl fun i _ ↦
          (lintegral_finsetSum' _ fun k _ ↦ hmeas i k).symm
    _ ≤ ∫⁻ x, L * ((∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' k, ‖B k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∂μ :=
        lintegral_mono fun x ↦ (_root_.sum_le_tsum _).trans
          (ENNReal.tsum_sum_mul_le_of_card_le W hWL hWL' _ _)
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

/-- **The reverse square function inequality by duality, for an abstract pairing bound.** On any
measure space, let `p` and `q` be Hölder conjugate, let `f ∈ L²(μ, F)`, and let `S f` and `S' g`,
for `g ∈ L²(μ, F)`, be a.e.-measurable functions with `‖S' g‖_q ≤ C ‖g‖_q`. If
`|⟪f, g⟫| ≤ K ∫ S f · S' g` for every `g ∈ L²`, then

`‖f‖_p ≤ K C ‖S f‖_p`.

Neither side is assumed finite. The pairing bound comes from a square function decomposition of
`⟪f, g⟫`, with one family of operators
(`TauCeti.enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow`) or two
(`TauCeti.enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul`). -/
theorem eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    {f : Lp F 2 μ} {Sf : α → ℝ≥0∞} (S' : Lp F 2 μ → α → ℝ≥0∞) (hSf : AEMeasurable Sf μ)
    (hS' : ∀ g, AEMeasurable (S' g) μ) {C K : ℝ≥0∞}
    (hC : ∀ g, eLpNorm (S' g) q μ ≤ C * eLpNorm g q μ)
    (hpair : ∀ g, ‖⟪f, g⟫_𝕜‖ₑ ≤ K * ∫⁻ x, Sf x * S' g x ∂μ) :
    eLpNorm f p μ ≤ K * C * eLpNorm Sf p μ := by
  -- By duality, it suffices to bound `re ⟪f, g⟫` for `g ∈ L²` in the unit ball of `L^q`.
  by_contra! hlt
  obtain ⟨c, -, hXc, hcf⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨g, hg, hcg⟩ := Lp.exists_eLpNorm_le_one_and_lt_re_inner (𝕜 := 𝕜) (q' := q) f hcf
  refine hXc.not_ge ?_
  calc ENNReal.ofReal c ≤ ‖⟪f, g⟫_𝕜‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hcg.le.trans (RCLike.re_le_norm _))
    _ ≤ K * ∫⁻ x, Sf x * S' g x ∂μ := hpair g
    _ ≤ K * (eLpNorm Sf p μ * (C * 1)) := by
        gcongr
        -- Hölder's inequality and the bound on `S'` at the exponent `q` for `g`.
        exact (lintegral_mul_le_eLpNorm_mul_eLpNorm hSf (hS' g)).trans
          (by gcongr; exact (hC g).trans (by gcongr))
    _ = K * C * eLpNorm Sf p μ := by ring

/-- **The reverse square function inequality by duality.** On any measure space, let `Bᵢ` be
countably many bounded operators on `L²(μ, F)` with square function
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}`, and let `W i` be finite windows, each with at most `L` elements, such
that every index lies in at most `L` of them and `⟪Bᵢ f, g⟫ = ∑_{k ∈ W i} ⟪Bᵢ f, Bₖ g⟫`. Let `p`
and `q` be Hölder conjugate. If `‖S g‖_q ≤ C ‖g‖_q` for every `g ∈ L²` and the partial sums
`∑_{i ∈ t N} Bᵢ f` tend to `f`, then

`‖f‖_p ≤ L C ‖S f‖_p`.

Neither side is assumed finite. -/
theorem eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow [DecidableEq ι] [Countable ι]
    (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (W : ι → Finset ι) {L : ℕ} (hWL : ∀ i, (W i).card ≤ L)
    (hWL' : ∀ (s : Finset ι) (k : ι), (s.filter (k ∈ W ·)).card ≤ L)
    (hW : ∀ i f g, ⟪B i f, g⟫_𝕜 = ∑ k ∈ W i, ⟪B i f, B k g⟫_𝕜) {p q : ℝ≥0∞}
    [p.HolderConjugate q] {C : ℝ≥0∞}
    (hC : ∀ g : Lp F 2 μ,
      eLpNorm (fun x ↦ (∑' i, ‖B i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q μ ≤ C * eLpNorm g q μ)
    {f : Lp F 2 μ} (t : ℕ → Finset ι)
    (ht : Tendsto (fun N ↦ ∑ i ∈ t N, B i f) atTop (𝓝 f)) :
    eLpNorm f p μ ≤ L * C * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hS : ∀ f : Lp F 2 μ, AEMeasurable (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    fun f ↦ (AEMeasurable.tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  -- The pairing is the limit of the pairings of the partial sums of `f`.
  exact eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le _ (hS f) hS hC fun g ↦
    le_of_tendsto' ((continuous_eNorm.tendsto _).comp (ht.inner tendsto_const_nhds))
      fun N ↦ enorm_inner_sum_le_mul_lintegral_tsum_enorm_sq_rpow B W hWL hWL' hW (t N) f g

/-! ### Two families of operators -/

/-- **The pairing bound for two finite families of functions.** For almost everywhere strongly
measurable `uᵢ, vᵢ : α → F` and a finite set `t` of indices,
`|∑_{i ∈ t} ∫ ⟪uᵢ, vᵢ⟫| ≤ ∫ (∑_{i ∈ t} ‖uᵢ‖²)^{1/2} (∑_{i ∈ t} ‖vᵢ‖²)^{1/2}`. -/
theorem enorm_sum_integral_inner_le_lintegral_sum_enorm_sq_rpow_mul {u v : ι → α → F}
    {t : Finset ι} (hu : ∀ i ∈ t, AEStronglyMeasurable (u i) μ)
    (hv : ∀ i ∈ t, AEStronglyMeasurable (v i) μ) :
    ‖∑ i ∈ t, ∫ x, ⟪u i x, v i x⟫_𝕜 ∂μ‖ₑ ≤
      ∫⁻ x, (∑ i ∈ t, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ t, ‖v i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
  calc ‖∑ i ∈ t, ∫ x, ⟪u i x, v i x⟫_𝕜 ∂μ‖ₑ
      ≤ ∑ i ∈ t, ∫⁻ x, ‖u i x‖ₑ * ‖v i x‖ₑ ∂μ :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          (eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_mono fun x ↦ eNorm_inner_le_eNorm _ _))
    _ = ∫⁻ x, ∑ i ∈ t, ‖u i x‖ₑ * ‖v i x‖ₑ ∂μ :=
        (lintegral_finsetSum' _ fun i hi ↦ (hu i hi).eNorm.mul (hv i hi).eNorm).symm
    _ ≤ _ := lintegral_mono fun x ↦ by
        -- Cauchy–Schwarz on `t` at every point.
        have h := ENNReal.inner_le_Lp_mul_Lq t (fun i ↦ ‖u i x‖ₑ) (fun i ↦ ‖v i x‖ₑ)
          Real.HolderConjugate.two_two
        simpa only [ENNReal.rpow_two, one_div] using h

/-- **The pairing bound for two finite families.** For `uᵢ, vᵢ ∈ L²(μ, F)` and a finite set `t`
of indices, `|∑_{i ∈ t} ⟪uᵢ, vᵢ⟫| ≤ ∫ (∑_{i ∈ t} ‖uᵢ‖²)^{1/2} (∑_{i ∈ t} ‖vᵢ‖²)^{1/2}`. -/
theorem enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul (u v : ι → Lp F 2 μ) (t : Finset ι) :
    ‖∑ i ∈ t, ⟪u i, v i⟫_𝕜‖ₑ ≤
      ∫⁻ x, (∑ i ∈ t, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑ i ∈ t, ‖v i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
  simp only [L2.inner_def]
  exact enorm_sum_integral_inner_le_lintegral_sum_enorm_sq_rpow_mul
    (fun i _ ↦ Lp.aestronglyMeasurable (u i)) fun i _ ↦ Lp.aestronglyMeasurable (v i)

/-- **The pairing bound for two families of operators.** For bounded operators `Bᵢ` and `B'ᵢ` on
`L²(μ, F)` and a finite set `t` of indices, `|∑_{i ∈ t} ⟪Bᵢ f, B'ᵢ g⟫| ≤ ∫ S f · S' g`, where
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` and `S' g = (∑ᵢ ‖B'ᵢ g‖²)^{1/2}`. -/
theorem enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul (B B' : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ)
    (t : Finset ι) (f g : Lp F 2 μ) :
    ‖∑ i ∈ t, ⟪B i f, B' i g⟫_𝕜‖ₑ ≤
      ∫⁻ x, (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) * (∑' i, ‖B' i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ :=
  -- Each finite sum of squares is at most the full series.
  (enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul (fun i ↦ B i f) (fun i ↦ B' i g) t).trans
    (lintegral_mono fun x ↦ by gcongr <;> exact _root_.sum_le_tsum t)

/-- **The reverse square function inequality by duality, for two families.** On any measure space,
let `Bᵢ` and `B'ᵢ` be countably many bounded operators on `L²(μ, F)`, with square functions
`S f = (∑ᵢ ‖Bᵢ f‖²)^{1/2}` and `S' g = (∑ᵢ ‖B'ᵢ g‖²)^{1/2}`, and let `p` and `q` be Hölder
conjugate. If `‖S' g‖_q ≤ C ‖g‖_q` for every `g ∈ L²`, and the pairings `⟪f, g⟫` are the limits of
the partial sums `∑_{i ∈ t N} ⟪Bᵢ f, B'ᵢ g⟫`, as when `∑ᵢ B'ᵢ† Bᵢ = 1`, then

`‖f‖_p ≤ C ‖S f‖_p`.

Neither side is assumed finite. For `B' = B` with `∑ᵢ Bᵢ† Bᵢ = 1` this is the reverse square
function inequality; a second family allows weights on the blocks, as in the Littlewood–Paley
characterization of the Bessel-potential spaces. -/
theorem eLpNorm_le_mul_eLpNorm_tsum_enorm_sq_rpow_of_tendsto [Countable ι]
    (B B' : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) {p q : ℝ≥0∞} [p.HolderConjugate q] {C : ℝ≥0∞}
    (hC : ∀ g : Lp F 2 μ,
      eLpNorm (fun x ↦ (∑' i, ‖B' i g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) q μ ≤ C * eLpNorm g q μ)
    {f : Lp F 2 μ} (t : ℕ → Finset ι)
    (ht : ∀ g : Lp F 2 μ,
      Tendsto (fun N ↦ ∑ i ∈ t N, ⟪B i f, B' i g⟫_𝕜) atTop (𝓝 ⟪f, g⟫_𝕜)) :
    eLpNorm f p μ ≤ C * eLpNorm (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ := by
  have hS : ∀ (B : ι → Lp F 2 μ →L[𝕜] Lp F 2 μ) (f : Lp F 2 μ),
      AEMeasurable (fun x ↦ (∑' i, ‖B i f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    fun B f ↦ (AEMeasurable.tsum fun i ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  -- The pairing is the limit of the partial sums of the paired blocks.
  simpa only [one_mul] using eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le (K := 1) _ (hS B f)
    (hS B') hC fun g ↦ by
      rw [one_mul]
      exact le_of_tendsto' ((continuous_eNorm.tendsto _).comp (ht g))
        fun N ↦ enorm_sum_inner_le_lintegral_tsum_enorm_sq_rpow_mul B B' (t N) f g

/-! ### Convergence of series with a finite square function -/

/-- **The tails of a finite square function vanish.** Let `p < ∞` and let `gᵢ` be countably many
functions whose square function `(∑ᵢ ‖gᵢ‖²)^{1/2}` has finite `Lᵖ` seminorm. Then the `Lᵖ` seminorm
of the square function of the `gᵢ` with `i ∉ s` tends to zero as the finite set `s` increases. -/
theorem tendsto_eLpNorm_tsum_compl_enorm_sq_rpow_atTop_zero [Countable ι] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {g : ι → α → ε}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) {p : ℝ≥0∞} (hp_top : p ≠ ∞)
    (hfin : eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≠ ∞) :
    Tendsto (fun s : Finset ι ↦
      eLpNorm (fun x ↦ (∑' i : {i // i ∉ s}, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ) atTop (𝓝 0) := by
  have hm (s : Finset ι) :
      AEMeasurable (fun x ↦ (∑' i : {i // i ∉ s}, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    (AEMeasurable.tsum fun i : {i // i ∉ s} ↦ (hg i).eNorm.pow_const 2).pow_const _
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero (hm _).aestronglyMeasurable]
  have h := tendsto_eLpNorm_of_ae_tendsto (l := atTop) (g := fun _ ↦ 0) hp_top hm hfin.lt_top
    (fun s ↦ .of_forall fun x ↦ by
      gcongr
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun i ↦ ‖g i x‖ₑ ^ 2) ?_
  · simpa using h
  · -- The square function is finite almost everywhere, and there its tails tend to zero.
    have hmem := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hfin.lt_top
    filter_upwards [hmem.ae_enorm_lt_top hp0] with x hx
    have hx' : ∑' i, ‖g i x‖ₑ ^ 2 ≠ ∞ := fun h ↦ by simp [h] at hx
    simpa [Function.comp_def] using ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp
      (ENNReal.tendsto_tsum_compl_atTop_zero hx')

/-- **Unconditional convergence from a square function bound.** Let `1 ≤ p < ∞` and let `gᵢ` be
countably many elements of `Lᵖ(μ, E)` whose finite sums satisfy
`‖∑_{i ∈ t} gᵢ‖_p ≤ C ‖(∑_{i ∈ t} ‖gᵢ‖²)^{1/2}‖_p`. If the square function `(∑ᵢ ‖gᵢ‖²)^{1/2}` has
finite `Lᵖ` seminorm, then `∑ᵢ gᵢ` converges unconditionally in `Lᵖ(μ, E)`. -/
theorem summable_of_forall_eLpNorm_sum_le_mul_eLpNorm_sum_enorm_sq_rpow [Countable ι]
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {g : ι → Lp E p μ} {C : ℝ≥0}
    (hC : ∀ t : Finset ι, eLpNorm (∑ i ∈ t, g i : Lp E p μ) p μ ≤
      C * eLpNorm (fun x ↦ (∑ i ∈ t, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ)
    (hfin : eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ ≠ ∞) :
    Summable g := by
  classical
  have hg (i : ι) : AEStronglyMeasurable (g i) μ := Lp.aestronglyMeasurable (g i)
  have hlim := ENNReal.Tendsto.const_mul (a := C)
    (tendsto_eLpNorm_tsum_compl_enorm_sq_rpow_atTop_zero hg hp_top hfin) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hlim
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨s, fun t ht ↦ ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, Lp.eNorm_def]
  refine ((hC t).trans ?_).trans_lt hs
  gcongr
  refine eLpNorm_mono_eNorm_ae
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hg i).eNorm.pow_const 2).pow_const
      _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simp only [eNorm_eq_self]
  gcongr
  -- The indices in `t` are among those outside `s`.
  rw [← Finset.sum_subtype_of_mem (p := (· ∉ s)) (fun i ↦ ‖g i x‖ₑ ^ 2)
    fun i hi ↦ Finset.disjoint_left.1 ht hi]
  exact _root_.sum_le_tsum _

/-! ### Failure of the reverse inequality at `p = ∞` for lacunary data -/

section Lacunary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The square function of a sum of lacunary pieces `∑_{i < N} gᵢ` is bounded by
`(N M)^{1/2} b` in `L^∞`, when each piece only has nonzero `Bⱼ gᵢ` for `j` in a window `s i` of at
most `M` indices, the windows are disjoint, and `‖Bⱼ gᵢ‖_∞ ≤ b` there: at almost every point
at most `N M` terms of the square sum are nonzero, each of size at most `b`. -/
theorem eLpNorm_top_tsum_enorm_sq_rpow_sum_le [Countable ι] (B : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ)
    (g : ℕ → Lp E 2 μ) (s : ℕ → Finset ι) {M : ℕ} {b : ℝ≥0∞} (hsM : ∀ i, (s i).card ≤ M)
    (hs : Pairwise fun i i' ↦ Disjoint (s i) (s i'))
    (hB : ∀ i, ∀ j ∈ s i, eLpNorm (B j (g i)) ∞ μ ≤ b)
    (hB₀ : ∀ i j, j ∉ s i → B j (g i) = 0) (N : ℕ) :
    eLpNorm (fun x ↦ (∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ μ ≤
      (N * M * b ^ 2) ^ (2⁻¹ : ℝ) := by
  classical
  set T := (Finset.range N).biUnion s
  -- Each block of the sum is one block of one piece, or zero off the windows.
  have hj : ∀ j, ∀ᵐ x ∂μ, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ≤ if j ∈ T then b else 0 := by
    intro j
    by_cases hjT : j ∈ T
    · obtain ⟨i₀, hi₀, hji₀⟩ := Finset.mem_biUnion.1 hjT
      have hsum : B j (∑ i ∈ Finset.range N, g i) = B j (g i₀) := by
        rw [map_sum, Finset.sum_eq_single i₀ (fun i _ hne ↦ hB₀ i j fun hji ↦
          Finset.disjoint_left.1 (hs hne) hji hji₀) (fun h ↦ absurd hi₀ h)]
      simp only [hsum, hjT, ↓reduceIte]
      exact ae_le_eLpNormEssSup.mono fun x hx ↦
        hx.trans (eLpNormEssSup_le_eLpNorm_top.trans (hB i₀ j hji₀))
    · have hsum : B j (∑ i ∈ Finset.range N, g i) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun i hi ↦
          hB₀ i j fun hji ↦ hjT (Finset.mem_biUnion.2 ⟨i, hi, hji⟩)
      simp only [hsum, hjT, ↓reduceIte, nonpos_iff_eq_zero, eNorm_eq_zero]
      exact Lp.coeFn_zero E 2 μ
  have hT : (T.card : ℝ≥0∞) ≤ N * M := by
    exact_mod_cast (Finset.card_biUnion_le_card_mul _ s M fun i _ ↦ hsM i).trans_eq
      (by rw [Finset.card_range])
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ :=
    ((AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_all_iff.2 hj] with x hx
  rw [eNorm_eq_self]
  gcongr
  calc ∑' j, ‖B j (∑ i ∈ Finset.range N, g i) x‖ₑ ^ 2
      ≤ ∑' j, (if j ∈ T then b else 0) ^ 2 := tsum_le_tsum fun j ↦ by gcongr; exact hx j
    _ = ∑ j ∈ T, b ^ 2 := by
        rw [tsum_eq_sum (s := T) fun j hj ↦ by simp [hj]]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    _ ≤ N * M * b ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr

/-- **Lacunary data defeat the reverse square function inequality at `p = ∞`.** Let `Bⱼ` be
bounded operators on `L²(μ, E)` and let `gᵢ ∈ L²`, `i ∈ ℕ`, be pieces such that

* the partial sums grow linearly in `L^∞`: `N c ≤ ‖∑_{i < N} gᵢ‖_∞` with `c > 0`;
* `Bⱼ gᵢ = 0` unless `j` lies in a window `s i` of at most `M` indices, the windows being
  pairwise disjoint;
* `‖Bⱼ gᵢ‖_∞ ≤ b < ∞` for `j ∈ s i`.

Then no constant `C` satisfies `‖f‖_∞ ≤ C ‖S f‖_∞` for all `f ∈ L²`, where
`S f = (∑ⱼ ‖Bⱼ f‖²)^{1/2}`: the square function of `∑_{i < N} gᵢ` only grows like `√N`
(`TauCeti.eLpNorm_top_tsum_enorm_sq_rpow_sum_le`). For Littlewood–Paley blocks the pieces are
functions of comparable size whose frequencies lie in well-separated dyadic shells and which all
peak at one point, as in a lacunary Fourier series. -/
theorem not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow [Countable ι]
    (B : ι → Lp E 2 μ →L[𝕜] Lp E 2 μ) (g : ℕ → Lp E 2 μ) (s : ℕ → Finset ι) {M : ℕ}
    {c : ℝ≥0} (hc : 0 < c) {b : ℝ≥0∞} (hb : b ≠ ∞) (hsM : ∀ i, (s i).card ≤ M)
    (hs : Pairwise fun i i' ↦ Disjoint (s i) (s i'))
    (hg : ∀ N : ℕ, N * (c : ℝ≥0∞) ≤ eLpNorm (∑ i ∈ Finset.range N, g i : Lp E 2 μ) ∞ μ)
    (hB : ∀ i, ∀ j ∈ s i, eLpNorm (B j (g i)) ∞ μ ≤ b)
    (hB₀ : ∀ i j, j ∉ s i → B j (g i) = 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp E 2 μ,
      eLpNorm f ∞ μ ≤ C * eLpNorm (fun x ↦ (∑' j, ‖B j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ μ := by
  rintro ⟨C, hC⟩
  lift b to ℝ≥0 using hb
  -- For every `N`, `N c ≤ C (N M b²)^{1/2}`, which fails for large `N`.
  have key : ∀ N : ℕ, (N : ℝ) * c ≤ C * ((N : ℝ) * M * b ^ 2) ^ (2⁻¹ : ℝ) := by
    intro N
    have h := (hg N).trans ((hC _).trans (mul_le_mul_of_nonneg_left
      (eLpNorm_top_tsum_enorm_sq_rpow_sum_le B g s hsM hs hB hB₀ N) zero_le))
    have h2 : ((N * c : ℝ≥0) : ℝ≥0∞) ≤ ((C * (N * M * b ^ 2) ^ (2⁻¹ : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      push_cast
      exact h
    exact_mod_cast NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) ^ 2 * M * b ^ 2 / (c : ℝ) ^ 2)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hk := key N
  have hsq : ((N : ℝ) * c) ^ 2 ≤ (C : ℝ) ^ 2 * (N * M * b ^ 2) := by
    calc ((N : ℝ) * c) ^ 2 ≤ (C * ((N : ℝ) * M * b ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 := by
          gcongr
      _ = (C : ℝ) ^ 2 * (N * M * b ^ 2) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (2⁻¹ : ℝ)), ← Real.rpow_mul (by positivity)]
          norm_num
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

end Lacunary

end TauCeti
