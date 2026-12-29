/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Slope
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.InfinitelyDivisible.ScaledRoot

/-!
# Small-time behaviour of a Lévy process

Let `X` be a Lévy process in law whose law at time `1` has the Lévy–Khintchine triplet `T`, with
exponent `ψ` and Lévy measure `ν`. For small `t > 0` the law `μ_t` of `X t` is close to `δ₀`,
and what it puts away from the origin is, to first order in `t`, `t ν`: for every bounded
continuous `f` vanishing on a neighbourhood of `0`,

`t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0`.

So the Lévy measure is the limiting rate, per unit time, at which the increments of the process
land away from the origin: for a set `s` bounded away from the origin with `ν`-null frontier,
`t⁻¹ P(X t ∈ s) → ν s`. This is a statement about laws only; reading `ν` as the rate of the
jumps of the paths needs a càdlàg version of the process. It is the bridge from the triplet to
such path properties: estimates of the increments `X_{k/n} - X_{(k-1)/n}` over a grid of mesh
`1/n` go through `n P(X_{1/n} ∈ s) → ν s`. In particular the probability
`(1 - P(X_{1/n} ∈ s))ⁿ` that none of the `n` increments over the grid in `[0, 1]` lies in `s` tends
to `exp (-ν s)`.

The characteristic function of `μ_t` is `exp (t ψ)`, so `t⁻¹ (φ_{μ_t} - 1) → ψ`, the derivative
of `t ↦ exp (t ψ)` at `0`. The compound Poisson laws with rate `t⁻¹` and jump law `μ_t` therefore
converge to the law of `X 1`, and their Lévy measures `t⁻¹ μ_t` (off the origin) converge to `ν`
away from the origin (`TauCeti.LevyTriplet.tendstoAwayFromZero_smul_of_tendsto`). This is first
proved along sequences `t n ↓ 0`, as convergence of measures away from the origin
(`TauCeti.TendstoAwayFromZero`), and then along the filter `𝓝[>] 0`.

## Main results

* `TauCeti.IsLevyProcessInLaw.tendstoAwayFromZero_smul_map`: along every sequence `t n ↓ 0`,
  `t n⁻¹ μ_{t n} → ν` away from the origin.
* `TauCeti.IsLevyProcessInLaw.tendsto_integral_div`: `t⁻¹ E f(X t) → ∫ f dν` as `t ↓ 0`, for
  every bounded continuous `f` vanishing on a neighbourhood of `0`, with the version
  `TauCeti.IsLevyProcessInLaw.tendsto_integral_div_complex` for complex-valued `f`.
* `TauCeti.IsLevyProcessInLaw.tendsto_measureReal_preimage_div`: `t⁻¹ P(X t ∈ s) → ν s` as
  `t ↓ 0`, for every set `s` bounded away from the origin whose frontier is `ν`-null.
* `TauCeti.IsLevyProcessInLaw.tendsto_measureReal_forall_sub_notMem`: for such `s`, the
  probability that no increment over the grid of mesh `1 / n` in `[0, 1]` lies in `s` tends to
  `exp (-ν s)`.
* `TauCeti.IsLevyProcessInLaw.lintegral_min_one_abs_le_of_frequently` and
  `TauCeti.IsLevyProcessInLaw.gaussVar_eq_zero_of_frequently`: if `E min (|X_s|, 1) ≤ K s` for
  arbitrarily small `s > 0`, then `∫ min (1, |x|) dν ≤ K` and `X` has no Gaussian part.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Corollary 8.9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.4,
  p. 150, and Theorem 7.7, p. 152.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti.IsLevyProcessInLaw

/-- **The Lévy measure as the small-time limit, along sequences.** If the law of `X 1` has the
triplet `T`, then for every sequence of times `t n ↓ 0`, `t n > 0`, the measures `t n⁻¹ μ_{t n}`,
with `μ_t` the law of `X t`, converge to the Lévy measure of `T` away from the origin. -/
theorem tendstoAwayFromZero_smul_map (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop (𝓝[>] 0)) :
    TendstoAwayFromZero (fun n ↦ (t n)⁻¹ • P.map (X (t n))) T.levyMeasure := by
  have := hX.isProbabilityMeasure
  -- As reals, the times tend to `0` without taking the value `0`.
  have ht' : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (tendsto_nhds_of_tendsto_nhdsWithin ht),
      (ht.eventually self_mem_nhdsWithin).mono fun n hn ↦ by simpa using hn.ne'⟩
  -- `t⁻¹ (exp (t ψ(u)) - 1) → ψ(u)`, the derivative of `t ↦ exp (t ψ(u))` at `0`.
  refine T.tendstoAwayFromZero_smul_of_tendsto fun u ↦
    ((tendsto_inv_smul_exp_mul_ofReal_sub_one (T.exponent u)).comp ht').congr fun n ↦ ?_
  simp only [Function.comp_apply, hX.charFun_map hT, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.real_smul, mul_comm]

/-- **Small-time behaviour** (Sato, Corollary 8.9). If the law of `X 1` has the triplet `T`, then
for every bounded continuous `f` vanishing on a neighbourhood of `0`, `t⁻¹ E f(X t)` tends to the
integral of `f` against the Lévy measure of `T` as `t ↓ 0`. -/
theorem tendsto_integral_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (f : ℝ →ᵇ ℝ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P) / t) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂T.levyMeasure)) := by
  refine tendsto_iff_seq_tendsto.2 fun t ht ↦
    (tendstoAwayFromZero_iff.1 (hX.tendstoAwayFromZero_smul_map hT ht) f hf).congr fun n ↦ ?_
  rw [integral_smul_nnreal_measure,
    integral_map (hX.measurable _).aemeasurable f.continuous.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, inv_mul_eq_div, Function.comp_apply]

/-- **Small-time behaviour, for complex-valued functions.** If the law of `X 1` has the triplet `T`,
then for every bounded continuous `f : ℝ → ℂ` vanishing on a neighbourhood of `0`, `t⁻¹ E f(X t)`
tends to the integral of `f` against the Lévy measure of `T` as `t ↓ 0`. -/
theorem tendsto_integral_div_complex (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (f : ℝ →ᵇ ℂ) (hf : ∃ ε > 0, ∀ x, |x| < ε → f x = 0) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P) / (t : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂T.levyMeasure)) := by
  have := hX.isProbabilityMeasure
  obtain ⟨ε, hε, h0⟩ := hf
  let fr : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ (f x).re) (by fun_prop) ‖f‖
    fun x ↦ (Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm x)
  let fi : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ (f x).im) (by fun_prop) ‖f‖
    fun x ↦ (Complex.abs_im_le_norm _).trans (f.norm_coe_le_norm x)
  have hlr := hX.tendsto_integral_div hT fr ⟨ε, hε, fun x hx ↦ by simp [fr, h0 x hx]⟩
  have hli := hX.tendsto_integral_div hT fi ⟨ε, hε, fun x hx ↦ by simp [fi, h0 x hx]⟩
  have hlim := (Complex.continuous_ofReal.tendsto _ |>.comp hlr).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp hli).mul_const Complex.I)
  have hintν : Integrable f T.levyMeasure :=
    T.integrable_of_norm_le f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
      (NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.2 ⟨ε, hε, fun x hx ↦ h0 x hx⟩)
  have hintP (t : ℝ≥0) : Integrable (fun ω ↦ f (X t ω)) P :=
    .of_bound (f.continuous.measurable.comp (hX.measurable t)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
  have hν := integral_re_add_im hintν
  simp only [Complex.coe_algebraMap, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
    RCLike.I_to_complex] at hν
  rw [← hν]
  refine hlim.congr fun t ↦ ?_
  have hP := integral_re_add_im (hintP t)
  simp only [Complex.coe_algebraMap, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
    RCLike.I_to_complex] at hP
  rw [← hP]
  simp only [Function.comp_apply, fr, fi, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  push_cast
  ring

/-- A set `s` that stays away from the origin and whose frontier is `ν`-null lies between two
measurable sets with the same properties and the same `ν`-measure: its interior and its closure. -/
private theorem exists_measurableSet_subset_subset {ν : Measure ℝ} {s : Set ℝ} {ρ : ℝ}
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : ν (frontier s) = 0) :
    ∃ u v, u ⊆ s ∧ s ⊆ v ∧
      (MeasurableSet u ∧ u ⊆ {x | ρ ≤ |x|} ∧ ν (frontier u) = 0 ∧ ν.real u = ν.real s) ∧
      MeasurableSet v ∧ v ⊆ {x | ρ ≤ |x|} ∧ ν (frontier v) = 0 ∧ ν.real v = ν.real s :=
  ⟨interior s, closure s, interior_subset, subset_closure,
    ⟨isOpen_interior.measurableSet, interior_subset.trans hsρ,
      measure_mono_null frontier_interior_subset hfr,
      measureReal_congr (interior_ae_eq_of_null_frontier hfr)⟩,
    isClosed_closure.measurableSet,
    closure_minimal hsρ (isClosed_le continuous_const continuous_abs),
    measure_mono_null frontier_closure_subset hfr,
    measureReal_congr (closure_ae_eq_of_null_frontier hfr)⟩

/-- The small-time behaviour of the tails, for a measurable set. -/
private theorem tendsto_measureReal_preimage_div_of_measurableSet (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ} (hs : MeasurableSet s) {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun t : ℝ≥0 ↦ P.real (X t ⁻¹' s) / t) (𝓝[>] 0) (𝓝 (T.levyMeasure.real s)) := by
  have := hX.isProbabilityMeasure
  refine tendsto_iff_seq_tendsto.2 fun t ht ↦
    ((hX.tendstoAwayFromZero_smul_map hT ht).tendsto_measureReal_of_null_frontier
      (half_pos hρ) (half_lt_self hρ) (fun n ↦ measure_ne_top _ _)
      (T.measure_abs_ge_lt_top (half_pos hρ)).ne hs hsρ hfr).congr fun n ↦ ?_
  rw [measureReal_nnreal_smul_apply, map_measureReal_apply (hX.measurable _) hs, NNReal.coe_inv,
    inv_mul_eq_div, Function.comp_apply]

/-- **Small-time behaviour of the tails.** If the law of `X 1` has the triplet `T`, with Lévy
measure `ν`, then `t⁻¹ P(X t ∈ s) → ν s` as `t ↓ 0`, for every set `s` that stays away from the
origin and whose frontier is `ν`-null. -/
theorem tendsto_measureReal_preimage_div (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun t : ℝ≥0 ↦ P.real (X t ⁻¹' s) / t) (𝓝[>] 0) (𝓝 (T.levyMeasure.real s)) := by
  have := hX.isProbabilityMeasure
  obtain ⟨u, v, hus, hsv, ⟨hu, huρ, hufr, hueq⟩, hv, hvρ, hvfr, hveq⟩ :=
    exists_measurableSet_subset_subset hsρ hfr
  have hlu := hX.tendsto_measureReal_preimage_div_of_measurableSet hT hu hρ huρ hufr
  have hlv := hX.tendsto_measureReal_preimage_div_of_measurableSet hT hv hρ hvρ hvfr
  rw [hueq] at hlu
  rw [hveq] at hlv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlu hlv (fun t ↦ ?_) fun t ↦ ?_
  · exact div_le_div_of_nonneg_right (measureReal_mono (preimage_mono hus)) t.coe_nonneg
  · exact div_le_div_of_nonneg_right (measureReal_mono (preimage_mono hsv)) t.coe_nonneg

/-- The increments over the grid of mesh `1 / n`, for a measurable set. -/
private theorem tendsto_measureReal_forall_sub_notMem_of_measurableSet
    (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ}
    (hs : MeasurableSet s) {ρ : ℝ} (hρ : 0 < ρ) (hsρ : s ⊆ {x | ρ ≤ |x|})
    (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i < n, X ((i + 1) / n) ω - X (i / n) ω ∉ s}) atTop
      (𝓝 (Real.exp (-T.levyMeasure.real s))) := by
  have := hX.isProbabilityMeasure
  -- With `p n = P(X (1 / n) ∈ s)`, the probability is `(1 - p n) ^ n`, and `n * p n → ν s`.
  have hprob (n : ℕ) : P.real {ω | ∀ i < n, X ((i + 1) / n) ω - X (i / n) ω ∉ s} =
      (1 + -P.real (X (n : ℝ≥0)⁻¹ ⁻¹' s)) ^ n := by
    have h := hX.hasIndepIncrements.measure_forall_sub_mem (h := (n : ℝ≥0)⁻¹) zero_le
      (fun s ↦ hX.identDistrib_eval_add_sub s _) n hs.compl
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv, mem_compl_iff] at h
    rw [measureReal_def, h, ENNReal.toReal_pow, ← measureReal_def, preimage_compl,
      probReal_compl_eq_one_sub (hX.measurable _ hs), sub_eq_add_neg]
  simp_rw [hprob]
  refine Real.tendsto_one_add_pow_exp_of_tendsto ?_
  have hmesh : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ((hX.tendsto_measureReal_preimage_div hT hρ hsρ hfr).comp hmesh).neg.congr fun n ↦ ?_
  simp [mul_comm]

/-- **Increments over fine grids.** If the law of `X 1` has the triplet `T`, with Lévy measure
`ν`, then the probability that none of the increments of `X` over the `n` intervals
`[i / n, (i + 1) / n]` lies in `s` tends to `exp (-ν s)`, for every set `s` that stays away from
the origin and whose frontier is `ν`-null. -/
theorem tendsto_measureReal_forall_sub_notMem (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {s : Set ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsρ : s ⊆ {x | ρ ≤ |x|}) (hfr : T.levyMeasure (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i < n, X ((i + 1) / n) ω - X (i / n) ω ∉ s}) atTop
      (𝓝 (Real.exp (-T.levyMeasure.real s))) := by
  have := hX.isProbabilityMeasure
  obtain ⟨u, v, hus, hsv, ⟨hu, huρ, hufr, hueq⟩, hv, hvρ, hvfr, hveq⟩ :=
    exists_measurableSet_subset_subset hsρ hfr
  have hlu := hX.tendsto_measureReal_forall_sub_notMem_of_measurableSet hT hu hρ huρ hufr
  have hlv := hX.tendsto_measureReal_forall_sub_notMem_of_measurableSet hT hv hρ hvρ hvfr
  rw [hueq] at hlu
  rw [hveq] at hlv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlv hlu
    (fun n ↦ measureReal_mono fun ω hω i hi his ↦ hω i hi (hsv his))
    fun n ↦ measureReal_mono fun ω hω i hi his ↦ hω i hi (hus his)

/-! ### Processes with small increments -/

/-- If `E min (|X_s|, 1) ≤ K s` for arbitrarily small times `s > 0`, then every continuous `g`
with `0 ≤ g ≤ min (1, |x|)` which vanishes near the origin is integrable, with `∫ g dν ≤ K`. -/
private theorem integrable_and_integral_le_of_frequently
    (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hgle : ∀ x, g x ≤ min 1 |x|) {ε : ℝ} (hε : 0 < ε)
    (hgε : ∀ x, |x| < ε → g x = 0) :
    Integrable g T.levyMeasure ∧ ∫ x, g x ∂T.levyMeasure ≤ K := by
  have := hX.isProbabilityMeasure
  have hg1 (x : ℝ) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg0 x)]
    exact (hgle x).trans (min_le_left _ _)
  have hi : Integrable g T.levyMeasure := by
    refine (Measure.integrableOn_of_bounded (M := 1) (T.measure_abs_ge_lt_top hε).ne
      hg.aestronglyMeasurable (ae_of_all _ hg1)).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ hgε x (not_le.1 hx)
  refine ⟨hi, le_of_tendsto_of_frequently (hX.tendsto_integral_div hT
    (.ofNormedAddCommGroup g hg 1 hg1) ⟨ε, hε, hgε⟩) ?_⟩
  refine (hK.and_eventually self_mem_nhdsWithin).mono fun s ⟨hs, hs0⟩ ↦ ?_
  rw [div_le_iff₀ (NNReal.coe_pos.2 hs0)]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  refine (ofReal_integral_eq_lintegral_ofReal (.of_bound
    (hg.measurable.comp (hX.measurable s)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ hg1 _)) (ae_of_all _ fun ω ↦ hg0 _)).trans_le ?_
  refine (lintegral_mono fun ω ↦ ?_).trans (hs.trans_eq ?_)
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, min_comm]
    exact ENNReal.ofReal_le_ofReal (hgle _)
  · rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Lévy measure of a process with small increments.** If `E min (|X_s|, 1) ≤ K s` for arbitrarily
small times `s > 0`, then the Lévy measure `ν` of `X` satisfies `∫ min (1, |x|) dν ≤ K`. -/
theorem lintegral_min_one_abs_le_of_frequently (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) :
    ∫⁻ x, ENNReal.ofReal (min 1 |x|) ∂T.levyMeasure ≤ K := by
  -- The test functions `g k ↑ min (1, |x|)`, which vanish near the origin.
  let g (k : ℕ) (x : ℝ) : ℝ := max (min 1 |x| - 1 / (k + 1)) 0
  have hgc (k : ℕ) : Continuous (g k) := by fun_prop
  have hint (k : ℕ) : Integrable (g k) T.levyMeasure ∧ ∫ x, g k x ∂T.levyMeasure ≤ K :=
    hX.integrable_and_integral_le_of_frequently hT hK (hgc k) (fun x ↦ le_max_right _ _)
      (fun x ↦ max_le (sub_le_self _ (by positivity)) (by positivity))
      (by positivity : (0 : ℝ) < 1 / (k + 1))
      fun x hx ↦ max_eq_right (sub_nonpos.2 ((min_le_right _ _).trans hx.le))
  have hlim (x : ℝ) : Tendsto (fun k ↦ g k x) atTop (𝓝 (min 1 |x|)) := by
    have h := ((tendsto_const_nhds (x := min 1 |x|)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [sub_zero, max_eq_left (by positivity)] at h
  rw [← ENNReal.ofReal_coe_nnreal]
  exact lintegral_ofReal_le_of_tendsto_of_integral_le (.of_forall fun k ↦ (hint k).1)
    (.of_forall fun k ↦ ae_of_all _ fun x ↦ le_max_right _ _) (ae_of_all _ hlim)
    (Frequently.of_forall fun k ↦ (hint k).2)

/-- **Gaussian variance of a process with small increments.** If `E min (|X_s|, 1) ≤ K s` for
arbitrarily small times `s > 0`, then `X` has no Gaussian part: its exponent `ψ` satisfies
`‖ψ(u)‖ ≤ (2 + |u|) K`, while `σ² u² / 2 ≤ -Re ψ(u)`. -/
theorem gaussVar_eq_zero_of_frequently (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) {K : ℝ≥0}
    (hK : ∃ᶠ s : ℝ≥0 in 𝓝[>] 0, ∫⁻ ω, min ‖X s ω‖ₑ 1 ∂P ≤ K * s) : T.gaussVar = 0 := by
  have := hX.isProbabilityMeasure
  have hψ (u : ℝ) : ‖T.exponent u‖ ≤ (2 + |u|) * K := by
    have hcoe : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      (NNReal.map_coe_nhdsGT 0).le.trans (nhdsGT_le_nhdsNE 0)
    refine le_of_tendsto_of_frequently
      ((tendsto_inv_smul_exp_mul_ofReal_sub_one (T.exponent u)).comp hcoe).norm ?_
    refine (hK.and_eventually self_mem_nhdsWithin).mono fun s ⟨hs, hs0⟩ ↦ ?_
    have hs0' : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
    have : IsProbabilityMeasure (P.map (X s)) :=
      (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable s)).2 ‹_›
    have h := (P.map (X s)).eNorm_charFun_sub_charFun_le u 0
    rw [charFun_zero, probReal_univ, Complex.ofReal_one, sub_zero, hX.charFun_map hT,
      lintegral_map (by fun_prop) (hX.measurable s)] at h
    replace h : ‖Complex.exp (s * T.exponent u) - 1‖ₑ ≤
        ENNReal.ofReal ((2 + |u|) * (K * s)) := by
      refine (h.trans (mul_le_mul_right hs _)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul K.coe_nonneg,
        ENNReal.ofReal_add zero_le_two (abs_nonneg u), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs]
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [Function.comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg hs0'.le,
      inv_mul_le_iff₀ hs0', mul_comm (T.exponent u)]
    exact h.trans_eq (by ring)
  by_contra hσ
  have hv : (0 : ℝ) < T.gaussVar := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  -- The quadratic growth of `σ² u² / 2` contradicts the linear bound at `u = 1 + 6 K / σ²`.
  set u : ℝ := 1 + 6 * K / T.gaussVar with hu
  have hu1 : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hvu : T.gaussVar * u = T.gaussVar + 6 * K := by rw [hu]; field_simp
  have h := (T.gaussVar_mul_sq_div_two_le_neg_re_exponent u).trans
    ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hψ u)))
  rw [abs_of_pos (by linarith)] at h
  have h1 : T.gaussVar * u ^ 2 = (T.gaussVar + 6 * K) * u := by rw [← hvu]; ring
  nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.2 hu1), mul_pos hv (by linarith : 0 < u)]

end TauCeti.IsLevyProcessInLaw
