/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Duhamel.Basic
public import TauCeti.Analysis.PDE.Wave.Sobolev.Data
public import TauCeti.Analysis.PDE.Wave.Sobolev.DyadicForcing
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The Cauchy problem for the wave equation with `\dot H^γ` data and square-summable forcing

On a nontrivial real inner product space `E` of dimension `n`, let `D = √(-Δ)` and let `Pⱼ`,
`j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from a bump function `φ`. For data
`f, g ∈ L²(E)` and a forcing `G : ℝ → L²(E)` integrable on `[0, T]`, the Cauchy problem

`∂ₜ²u - Δu = G`, `u(0) = f`, `∂ₜu(0) = g`

is solved by Duhamel's formula (`TauCeti.waveDuhamelSolution`)

`u(t) = cos(tD) f + D⁻¹ sin(tD) g + ∫₀ᵗ D⁻¹ sin((t - s)D) G(s) ds`.

This file treats data in the homogeneous Sobolev spaces `f ∈ \dot H^γ = \dot B^γ_{2,2}` and
`g ∈ \dot H^{γ - 1}` (`TauCeti.HomogeneousBesovSpace`), and a forcing `F(s)` that is a tempered
distribution at every time `s` of `[0, T]`, known only through its blocks `Gⱼ(s) = Pⱼ F(s)`, which
are `L²` functions integrable on `[0, T]` with

`∑ⱼ 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`, `σ = γ + γ₁ - 1`.

Neither the data nor the forcing need be functions, and the candidate solution is the sum of the
dyadic Duhamel series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`,

whose terms are the solutions `waveDuhamelSolution ℂ (f.block j) (g.block j) (G j)`. Let `(q, r)`
and `(q₁, r₁)` be wave-admissible pairs with `r < ∞`, with Hölder conjugates `p₁` and `r₁'` of `q₁`
and `r₁`, and let `γ` and `γ₁` be their scaling-critical regularities. Then the series converges:
there is `U : ℝ → L^r` such that the partial sums converge to `U` in `L^q([0, T]; L^r_x)` along the
finite sets of scales, with

`‖U‖_{L^q([0, T]; L^r_x)} ≤ C (‖f‖_{\dot H^γ} + ‖g‖_{\dot H^{γ - 1}}`
`  + (∑ⱼ 2^{2jσ} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`

and `C` independent of `T`, of the data and of the forcing; and `U(t)` is Duhamel's formula for
almost every `t ∈ [0, T]` when the data are `L²` functions and the forcing is a function integrable
on `[0, T]`. This holds at the pairs `(q, r)` with `2 ≤ q < ∞`, the time exponent `2` in dimension
`n ≥ 4` only (`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block_sq`),
and at the pairs `(∞, r)`, `2 ≤ r < ∞`, with `γ = n / 2 - n / r`
(`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block_sq`).

These are the `ℓ²` counterparts of the theorems of `TauCeti.Analysis.PDE.Wave.CauchyProblem`, where
the data lie in `\dot B^γ_{2,1}` and `\dot B^{γ - 1}_{2,1}` and the dyadic norms of the forcing are
summed in `ℓ¹`. Those classes are contained in the ones here, at the price of `r < ∞`, where the
Littlewood–Paley square function is bounded, and of convergence in mixed norm only. The pairs
`(q, ∞)` are not covered: there the Besov space `\dot B^γ_{2,1}` is the right space for the data.

The sum `U` is a weak solution of the Cauchy problem on `[0, T)` with the data and forcing summed
jointly over the blocks, by
`TauCeti.hasSum_add_setIntegral_mul_inner_of_tendsto_sum_waveDuhamelSolution`, which needs only the
convergence of the partial sums in mixed norm. For `1 < r` it is the only such weak solution in
`L¹([0, T]; L^r_x)`, and so in the Strichartz class `L^q([0, T]; L^r_x)`, by
`TauCeti.ae_eq_of_hasSum_add_setIntegral_smul_inner_of_tendsto_sum_waveDuhamelSolution`.

## The argument

On `[0, T]` the Duhamel term of each solution is the retarded integral of the forcing restricted to
`[0, T]` and extended by zero (`TauCeti.waveDuhamelSolution_eq_setIntegral_Iio`), whose blocks are
those of the restricted forcing `1_{[0, T]} F`. So the partial sums of the series are the sums of
the partial sums of the three series `∑ⱼ cos(tD) Pⱼ f`, `∑ⱼ D⁻¹ sin(tD) Pⱼ g` and
`∑ⱼ ∫_{s < t} D⁻¹ sin((t - s)D) 1_{[0, T]}(s) Gⱼ(s) ds`, each of which converges in mixed norm on
the whole time axis, with its Strichartz estimate
(`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq`,
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq`,
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq` and
their companions at the other pairs). Let `U` be the sum of their limits. At each `t ∈ [0, T]` the
`L^r` distance from `U(t)` to a partial sum is at most the sum of the three distances, which tend to
`0` in `L^q_t`. The triangle inequality in `L^q_t` needs these distances to be measurable in `t`:
along a sequence of finite sets the three series converge at almost every `t`
(`MeasureTheory.exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm`), so the distances are almost
everywhere limits of the measurable distances between partial sums.

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block_sq`: convergence of
  the dyadic Duhamel series on `[0, T]` with `\dot H^γ` data and square-summable forcing, with the
  Strichartz estimate of its sum, at the pairs with `2 ≤ q < ∞`.
* `ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block_sq`: the same
  at the pairs `(∞, r)`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Corollary 1.3.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TauCeti TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- The `L^r` distances from `U(t)` to the values `A s t` of a family of almost everywhere strongly
measurable `L²`-valued functions are almost everywhere measurable on `ρ` when `A (ns k) t → U(t)` in
`L^r` at almost every `t` along a sequence `ns k`. -/
private theorem aemeasurable_eLpNorm_sub_of_ae_tendsto {ι : Type*} {r : ℝ≥0∞} {ρ : Measure ℝ}
    {A : ι → ℝ → Lp ℂ 2 (volume : Measure E)} (hA : ∀ s, AEStronglyMeasurable (A s) ρ)
    {U : ℝ → Lp ℂ r (volume : Measure E)} {ns : ℕ → ι}
    (hae : ∀ᵐ t ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U t) - ⇑(A (ns k) t)) r volume) atTop (𝓝 0))
    (s : ι) : AEMeasurable (fun t ↦ eLpNorm (⇑(U t) - ⇑(A s t)) r volume) ρ := by
  refine ENNReal.aemeasurable_of_tendsto
    (f := fun k t ↦ eLpNorm (⇑(A (ns k) t) - ⇑(A s t)) r volume) (fun k ↦ ?_)
    (by filter_upwards [hae] with t ht using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub ht)
  exact (((hA _).sub (hA s)).aemeasurable_eLpNorm_Lp .rfl r).congr
    (.of_forall fun t ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _))

/-- The `L^r` distance from `u₁ + u₂ + u₃ ∈ L^r` to `a₁ + a₂ + a₃ ∈ L²` is at most the sum of the
distances from `uᵢ` to `aᵢ`. -/
private theorem eLpNorm_add_add_sub_add_add_le {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (u₁ u₂ u₃ : Lp ℂ r (volume : Measure E)) (a₁ a₂ a₃ : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (⇑(u₁ + u₂ + u₃) - ⇑(a₁ + a₂ + a₃)) r volume ≤
      eLpNorm (⇑u₁ - ⇑a₁) r volume + eLpNorm (⇑u₂ - ⇑a₂) r volume +
        eLpNorm (⇑u₃ - ⇑a₃) r volume := by
  have hsplit : ⇑(u₁ + u₂ + u₃) - ⇑(a₁ + a₂ + a₃) =ᵐ[volume]
      (⇑u₁ - ⇑a₁) + (⇑u₂ - ⇑a₂) + (⇑u₃ - ⇑a₃) := by
    filter_upwards [Lp.coeFn_add (u₁ + u₂) u₃, Lp.coeFn_add u₁ u₂, Lp.coeFn_add (a₁ + a₂) a₃,
      Lp.coeFn_add a₁ a₂] with x h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply, Pi.add_apply, h₁, h₂, h₃, h₄]
    abel
  rw [eLpNorm_congr_ae hsplit]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add_left (eLpNorm_add_le Fact.out) _)

/-- If `e i ≤ e₁ i + e₂ i + e₃ i` almost everywhere and `‖eₖ i‖_q → 0` along a countably generated
filter for `k = 1, 2, 3`, then along some sequence `e (ns k) → 0` almost everywhere. -/
private theorem exists_seq_tendsto_ae_zero_of_le_add_add {ι β : Type*} {mβ : MeasurableSpace β}
    {ρ : Measure β} {q : ℝ≥0∞} (hq : q ≠ 0) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {e e₁ e₂ e₃ : ι → β → ℝ≥0∞} (hle : ∀ᵐ b ∂ρ, ∀ i, e i b ≤ e₁ i b + e₂ i b + e₃ i b)
    (h₁ : Tendsto (fun i ↦ eLpNorm (e₁ i) q ρ) l (𝓝 0))
    (h₂ : Tendsto (fun i ↦ eLpNorm (e₂ i) q ρ) l (𝓝 0))
    (h₃ : Tendsto (fun i ↦ eLpNorm (e₃ i) q ρ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, ∀ᵐ b ∂ρ, Tendsto (fun k ↦ e (ns k) b) atTop (𝓝 0) := by
  -- Extract the three almost everywhere convergent subsequences one after the other.
  obtain ⟨n₁, hn₁, hae₁⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hq h₁
  obtain ⟨n₂, hn₂, hae₂⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hq (h₂.comp hn₁)
  obtain ⟨n₃, hn₃, hae₃⟩ :=
    exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hq (h₃.comp (hn₁.comp hn₂))
  refine ⟨fun k ↦ n₁ (n₂ (n₃ k)), ?_⟩
  filter_upwards [hae₁, hae₂, hae₃, hle] with b hb₁ hb₂ hb₃ hb
  have hsum := ((hb₁.comp (hn₂.comp hn₃)).add (hb₂.comp hn₃)).add hb₃
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun k ↦ hb _

/-- If the `e i` are almost everywhere measurable, `e i ≤ e₁ i + e₂ i + e₃ i` almost everywhere
and `‖eₖ i‖_q → 0` for `k = 1, 2, 3`, `1 ≤ q`, then `‖e i‖_q → 0`. -/
private theorem tendsto_eLpNorm_of_le_add_add {ι β : Type*} {mβ : MeasurableSpace β}
    {ρ : Measure β} {q : ℝ≥0∞} (hq : 1 ≤ q) {l : Filter ι} {e e₁ e₂ e₃ : ι → β → ℝ≥0∞}
    (he : ∀ i, AEMeasurable (e i) ρ) (hle : ∀ᵐ b ∂ρ, ∀ i, e i b ≤ e₁ i b + e₂ i b + e₃ i b)
    (h₁ : Tendsto (fun i ↦ eLpNorm (e₁ i) q ρ) l (𝓝 0))
    (h₂ : Tendsto (fun i ↦ eLpNorm (e₂ i) q ρ) l (𝓝 0))
    (h₃ : Tendsto (fun i ↦ eLpNorm (e₃ i) q ρ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (e i) q ρ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁.add h₂).add h₃) (fun _ ↦ zero_le) fun i ↦ ?_
  calc eLpNorm (e i) q ρ ≤ eLpNorm (e₁ i + e₂ i + e₃ i) q ρ :=
        eLpNorm_mono_eNorm_ae (he i).aestronglyMeasurable (by
          filter_upwards [hle] with b hb
          simpa using hb i)
    _ ≤ eLpNorm (e₁ i + e₂ i) q ρ + eLpNorm (e₃ i) q ρ := eLpNorm_add_le hq
    _ ≤ eLpNorm (e₁ i) q ρ + eLpNorm (e₂ i) q ρ + eLpNorm (e₃ i) q ρ := by
        gcongr
        exact eLpNorm_add_le hq

/-- **Adding three series converging in mixed norm.** Let `A s = A₁ s + A₂ s + A₃ s` almost
everywhere on `ρ`, for finite sets `s` of scales, with `A ∅ = 0` and each `A s` almost everywhere
strongly measurable, and let `Aₖ s → Uₖ` in `L^q(ρ; L^r_x)`, `1 ≤ q`. Then `A s → U₁ + U₂ + U₃` in
`L^q(ρ; L^r_x)`, and `‖U₁ + U₂ + U₃‖_{L^q(ρ; L^r_x)}` is at most the sum of the `‖Uₖ‖`. -/
private theorem tendsto_eLpNorm_eLpNorm_add_add_sub {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q)
    {ρ : Measure ℝ} {A A₁ A₂ A₃ : Finset ℤ → ℝ → Lp ℂ 2 (volume : Measure E)}
    (hAm : ∀ s, AEStronglyMeasurable (A s) ρ) (hA₀ : A ∅ = 0)
    (hA : ∀ᵐ t ∂ρ, ∀ s, A s t = A₁ s t + A₂ s t + A₃ s t)
    {U₁ U₂ U₃ : ℝ → Lp ℂ r (volume : Measure E)}
    (h₁ : Tendsto (fun s ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U₁ t) - ⇑(A₁ s t)) r volume) q ρ) atTop
      (𝓝 0))
    (h₂ : Tendsto (fun s ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U₂ t) - ⇑(A₂ s t)) r volume) q ρ) atTop
      (𝓝 0))
    (h₃ : Tendsto (fun s ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U₃ t) - ⇑(A₃ s t)) r volume) q ρ) atTop
      (𝓝 0)) :
    Tendsto (fun s ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U₁ t + U₂ t + U₃ t) - ⇑(A s t)) r volume) q ρ)
        atTop (𝓝 0) ∧
      eLpNorm (fun t ↦ ‖U₁ t + U₂ t + U₃ t‖ₑ) q ρ ≤
        eLpNorm (fun t ↦ ‖U₁ t‖ₑ) q ρ + eLpNorm (fun t ↦ ‖U₂ t‖ₑ) q ρ +
          eLpNorm (fun t ↦ ‖U₃ t‖ₑ) q ρ := by
  have hle : ∀ᵐ t ∂ρ, ∀ s, eLpNorm (⇑(U₁ t + U₂ t + U₃ t) - ⇑(A s t)) r volume ≤
      eLpNorm (⇑(U₁ t) - ⇑(A₁ s t)) r volume + eLpNorm (⇑(U₂ t) - ⇑(A₂ s t)) r volume +
        eLpNorm (⇑(U₃ t) - ⇑(A₃ s t)) r volume := by
    filter_upwards [hA] with t ht s
    rw [ht s]
    exact eLpNorm_add_add_sub_add_add_le _ _ _ _ _ _
  -- Along a sequence of finite sets the partial sums converge at almost every `t`, so the
  -- distances to them and the norms are measurable.
  obtain ⟨ns, hae⟩ := exists_seq_tendsto_ae_zero_of_le_add_add (zero_lt_one.trans_le hq).ne' hle
    h₁ h₂ h₃
  have hem := aemeasurable_eLpNorm_sub_of_ae_tendsto hAm hae
  refine ⟨tendsto_eLpNorm_of_le_add_add hq hem hle h₁ h₂ h₃, ?_⟩
  have hUm : AEMeasurable (fun t ↦ ‖U₁ t + U₂ t + U₃ t‖ₑ) ρ := by
    refine (hem ∅).congr (.of_forall fun t ↦ ?_)
    simp only [hA₀, Pi.zero_apply, Lp.eNorm_def]
    exact eLpNorm_congr_ae (.of_forall fun x ↦ by simp)
  calc eLpNorm (fun t ↦ ‖U₁ t + U₂ t + U₃ t‖ₑ) q ρ
      ≤ eLpNorm ((fun t ↦ ‖U₁ t‖ₑ) + (fun t ↦ ‖U₂ t‖ₑ) + fun t ↦ ‖U₃ t‖ₑ) q ρ :=
        eLpNorm_mono_eNorm hUm.aestronglyMeasurable fun t ↦ by
          simpa only [eNorm_eq_self, Pi.add_apply] using
            (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le (U₁ t) (U₂ t)) _)
    _ ≤ _ := (eLpNorm_add_le hq).trans (by gcongr; exact eLpNorm_add_le hq)

/-- For `G` integrable on `[0, T]`, the retarded integrand
`τ ↦ D⁻¹ sin((t - τ)D) 1_{[0, T]}(τ) G(τ)` of the forcing restricted to `[0, T]` is integrable, at
every time `t`. -/
private theorem integrable_waveSinPropagator_sub_apply_indicator_Icc {T : ℝ}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : IntegrableOn G (Set.Icc 0 T)) (t : ℝ) :
    Integrable fun τ ↦ waveSinPropagator ℂ (t - τ) ((Set.Icc 0 T).indicator G τ) := by
  have hf : Integrable ((Set.Icc 0 T).indicator G) :=
    (integrable_indicator_iff measurableSet_Icc).2 hG
  refine integrable_waveSinPropagator_sub_apply hf ?_ t
  -- `‖D⁻¹ sin(τD)‖ ≤ |τ| ≤ |T|` on `[0, T]`.
  have hm : AEStronglyMeasurable
      (fun τ ↦ waveSinPropagator ℂ τ ((Set.Icc 0 T).indicator G τ)) volume := by
    have := continuous_waveSinPropagator_uncurry.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hf.aestronglyMeasurable)
    exact this
  refine (hf.norm.const_mul |T|).mono' hm (.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Set.Icc 0 T
  · refine ((waveSinPropagator ℂ τ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((norm_waveSinPropagator_le τ).trans ?_) (norm_nonneg _))
    rw [abs_of_nonneg hτ.1, abs_of_nonneg (hτ.1.trans hτ.2)]
    exact hτ.2
  · simp [Set.indicator_of_notMem hτ]

/-- Restricting a forcing to `[0, T]`: if `G(s) = L(F(s))` for `s ∈ [0, T]` and `L 0 = 0`, then
`1_{[0, T]} G = L ∘ 1_{[0, T]} F` at every time. -/
private theorem coe_indicator_Icc_eq {T : ℝ} {L : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)} (hL : L 0 = 0)
    {F : ℝ → 𝓢'(E, ℂ)} {G : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ s ∈ Set.Icc 0 T, (G s : 𝓢'(E, ℂ)) = L (F s)) (s : ℝ) :
    (((Set.Icc 0 T).indicator G s : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      L ((Set.Icc 0 T).indicator F s) := by
  by_cases hs : s ∈ Set.Icc 0 T
  · simp only [Set.indicator_of_mem hs, hG s hs]
  · simp only [Set.indicator_of_notMem hs, Lp.toTemperedDistribution_zero, hL]

/-- If `U₁(t)`, `U₂(t)` and `U₃(t)` are `cos(tD) f₀`, `D⁻¹ sin(tD) g₀` and the retarded integral of
`1_{[0, T]} G₀` at almost every `t`, then `U₁(t) + U₂(t) + U₃(t)` is Duhamel's formula with data
`f₀`, `g₀` and forcing `G₀` at almost every `t ∈ [0, T]`. -/
private theorem ae_restrict_ae_eq_waveDuhamelSolution {r : ℝ≥0∞} {T : ℝ}
    {U₁ U₂ U₃ : ℝ → Lp ℂ r (volume : Measure E)} {f₀ g₀ : Lp ℂ 2 (volume : Measure E)}
    {G₀ : ℝ → Lp ℂ 2 (volume : Measure E)}
    (h₁ : ∀ᵐ t, ⇑(U₁ t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀))
    (h₂ : ∀ᵐ t, ⇑(U₂ t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀))
    (h₃ : ∀ᵐ t, ⇑(U₃ t) =ᵐ[volume]
      ⇑(∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) ((Set.Icc 0 T).indicator G₀ τ))) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ⇑(U₁ t + U₂ t + U₃ t) =ᵐ[volume] ⇑(waveDuhamelSolution ℂ f₀ g₀ G₀ t) := by
  filter_upwards [ae_restrict_of_ae h₁, ae_restrict_of_ae h₂, ae_restrict_of_ae h₃,
    ae_restrict_mem measurableSet_Icc] with t ht₁ ht₂ ht₃ ht
  rw [waveDuhamelSolution_eq_setIntegral_Iio f₀ g₀ G₀ ht.1 ht.2]
  filter_upwards [ht₁, ht₂, ht₃, Lp.coeFn_add (U₁ t + U₂ t) (U₃ t), Lp.coeFn_add (U₁ t) (U₂ t),
    Lp.coeFn_add (waveCosPropagator ℂ t f₀ + waveSinPropagator ℂ t g₀)
      (∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) ((Set.Icc 0 T).indicator G₀ τ)),
    Lp.coeFn_add (waveCosPropagator ℂ t f₀) (waveSinPropagator ℂ t g₀)] with x hx₁ hx₂ hx₃ hx₄ hx₅
      hx₆ hx₇
  simp only [hx₄, Pi.add_apply, hx₅, hx₁, hx₂, hx₃, hx₆, hx₇]

/-- **Assembling the Cauchy problem from its three dyadic series.** If the dyadic series of the
free evolutions `cos(tD)` and `D⁻¹ sin(tD)` of data in `\dot H^γ` and `\dot H^{γ - 1}`, and the
dyadic series of the retarded integrals of forcing terms with square-summable blocks, converge in
`L^q_t L^r_x` on the whole time axis with their Strichartz estimates and agree with the evolutions
of `L²` data and integrable forcing, then so does the dyadic Duhamel series on `[0, T]`. -/
private theorem exists_tendsto_of_exists_tendsto_sum_block_sq {q r p₁ r₁' : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq : 1 ≤ q) {γ σ : ℝ}
    (hcos : ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ γ 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀))
    (hsin : ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ (γ - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀))
    (hforc : ∃ C : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2 ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume) ^ 2) ^ (2⁻¹ : ℝ) ∧
        ∀ f : ℝ → Lp ℂ 2 (volume : Measure E), Integrable f → (∀ s, (f s : 𝓢'(E, ℂ)) = F s) →
          (∀ᵐ t, IntegrableOn (fun τ ↦ waveSinPropagator ℂ (t - τ) (f τ)) (Set.Iio t)) →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (f τ))) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ γ 2 2)
      (g : HomogeneousBesovSpace ℂ φ (γ - 1) 2 2) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) ^ 2 ≠
        ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≤
          C * (‖f‖ₑ + ‖g‖ₑ + (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁
              (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) ∧
        ∀ (f₀ g₀ : Lp ℂ 2 (volume : Measure E)) (G₀ : ℝ → Lp ℂ 2 (volume : Measure E)),
          f.toDistr = f₀ → g.toDistr = g₀ → IntegrableOn G₀ (Set.Icc 0 T) →
          (∀ s ∈ Set.Icc 0 T, (G₀ s : 𝓢'(E, ℂ)) = F s) →
          ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
            ⇑(U t) =ᵐ[volume] ⇑(waveDuhamelSolution ℂ f₀ g₀ G₀ t) := by
  obtain ⟨C₁, h₁⟩ := hcos
  obtain ⟨C₂, h₂⟩ := hsin
  obtain ⟨C₃, h₃⟩ := hforc
  refine ⟨C₁ + C₂ + C₃, fun T f g F G hG hint hS ↦ ?_⟩
  -- The forcing restricted to `[0, T]` and extended by zero.
  set G' : ℤ → ℝ → Lp ℂ 2 (volume : Measure E) := fun j ↦ (Set.Icc 0 T).indicator (G j)
  have hG' (j : ℤ) : eLpNorm (fun s ↦ eLpNorm (G' j s) r₁' volume) p₁ volume =
      eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T)) :=
    eLpNorm_eLpNorm_apply_indicator (T := id) rfl measurableSet_Icc.nullMeasurableSet (G j)
  obtain ⟨U₁, hU₁, hb₁, ha₁⟩ := h₁ f
  obtain ⟨U₂, hU₂, hb₂, ha₂⟩ := h₂ g
  obtain ⟨U₃, hU₃, hb₃, ha₃⟩ := h₃ ((Set.Icc 0 T).indicator F) G'
    (fun j ↦ coe_indicator_Icc_eq (map_zero _) (hG j))
    (fun j ↦ (integrable_indicator_iff measurableSet_Icc).2 (hint j)) (by simpa only [hG'] using hS)
  simp only [hG'] at hb₃
  have hρ {X : Finset ℤ → ℝ → ℝ≥0∞} (hX : Tendsto (fun s ↦ eLpNorm (X s) q volume) atTop (𝓝 0)) :
      Tendsto (fun s ↦ eLpNorm (X s) q (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  -- On `[0, T]` the partial sums of the Duhamel series are the sums of those of the three series.
  obtain ⟨hlim, hle⟩ := tendsto_eLpNorm_eLpNorm_add_add_sub
    (A := fun s t ↦ ∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)
    (A₁ := fun s t ↦ ∑ j ∈ s, waveCosPropagator ℂ t (f.block j))
    (A₂ := fun s t ↦ ∑ j ∈ s, waveSinPropagator ℂ t (g.block j))
    (A₃ := fun s t ↦ ∑ j ∈ s, ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G' j τ)) hq
    (fun s ↦ s.aestronglyMeasurable_fun_sum fun j _ ↦
      aestronglyMeasurable_waveDuhamelSolution_restrict _ _ (hint j).aestronglyMeasurable)
    (by simp only [Finset.sum_empty]; rfl) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht s
      simp only [G', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ waveDuhamelSolution_eq_setIntegral_Iio _ _ _ ht.1 ht.2)
    (hρ hU₁) (hρ hU₂) (hρ hU₃)
  refine ⟨fun t ↦ U₁ t + U₂ t + U₃ t, hlim, hle.trans ?_, fun f₀ g₀ G₀ hf hg hG₀ hFG ↦ ?_⟩
  · -- The Strichartz estimate is the sum of the three estimates.
    refine (add_le_add (add_le_add
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb₁)
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb₂))
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hb₃)).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_add, add_mul, add_mul]
    gcongr
    · exact le_add_right le_self_add
    · exact le_add_right le_add_self
    · exact le_add_self
  -- For `L²` data and integrable forcing, the three limits are the three terms of Duhamel's
  -- formula, the last with the forcing restricted to `[0, T]`.
  exact ae_restrict_ae_eq_waveDuhamelSolution (ha₁ f₀ hf) (ha₂ g₀ hg) (ha₃ _
    ((integrable_indicator_iff measurableSet_Icc).2 hG₀) (coe_indicator_Icc_eq (L := id) rfl hFG)
    (ae_of_all _ fun t ↦ (integrable_waveSinPropagator_sub_apply_indicator_Icc hG₀ t).integrableOn))

variable [Nontrivial E]

/-- **The Cauchy problem with `\dot H^γ` data and square-summable forcing.** Let `E` be nontrivial
of dimension `n`, let `Pⱼ` be the homogeneous Littlewood–Paley blocks built from `φ`, let `(q, r)`
be wave-admissible, `2 / q + (n - 1) / r ≤ (n - 1) / 2`, with `2 ≤ q < ∞` and `r < ∞`, and let
`(q₁, r₁)` be wave-admissible with `2 ≤ q₁ ≤ ∞`, with Hölder conjugates `p₁` and `r₁'`, where
`q = 2` and `q₁ = 2` are allowed only in dimension `n ≥ 4`. Put `γ = n / 2 - n / r - 1 / q` and
`γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that the following holds for every `T`, all data
`f ∈ \dot H^γ = \dot B^γ_{2,2}` and `g ∈ \dot H^{γ - 1}`, and every family `F(s)` of tempered
distributions whose blocks `Gⱼ(s) = Pⱼ F(s)` at the times `s ∈ [0, T]` are `L²` functions,
integrable on `[0, T]`, with `∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`: the
dyadic series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

converges in `L^q([0, T]; L^r_x)` to some `U : ℝ → L^r`, with

`‖U‖_{L^q([0, T]; L^r_x)} ≤ C (‖f‖_{\dot H^γ} + ‖g‖_{\dot H^{γ - 1}}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`,

and if the data are `L²` functions `f₀`, `g₀` and the forcing is a function `G₀ : ℝ → L²(E)`
integrable on `[0, T]`, then `U(t)` is Duhamel's formula `waveDuhamelSolution ℂ f₀ g₀ G₀ t` for
almost every `t ∈ [0, T]`. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveDuhamelSolution_block_sq {q : ℝ≥0}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 2)
      (g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1) 2 2) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) ^ 2 ≠
        ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) q
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q (volume.restrict (Set.Icc 0 T)) ≤
          C * (‖f‖ₑ + ‖g‖ₑ + (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^
            (((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
              ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r₁⁻¹).toReal -
                (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁
              (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) ∧
        ∀ (f₀ g₀ : Lp ℂ 2 (volume : Measure E)) (G₀ : ℝ → Lp ℂ 2 (volume : Measure E)),
          f.toDistr = f₀ → g.toDistr = g₀ → IntegrableOn G₀ (Set.Icc 0 T) →
          (∀ s ∈ Set.Icc 0 T, (G₀ s : 𝓢'(E, ℂ)) = F s) →
          ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
            ⇑(U t) =ᵐ[volume] ⇑(waveDuhamelSolution ℂ f₀ g₀ G₀ t) := by
  -- The retarded estimate is stated with the extended real time exponent `(q : ℝ≥0∞)`.
  have hqinv : (((q : ℝ≥0∞))⁻¹).toReal = (q : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hqr' : 2 * (((q : ℝ≥0∞))⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    rwa [hqinv, ← div_eq_mul_inv]
  have hforc := φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq
    (p₁ := p₁) (r₁' := r₁') (by exact_mod_cast hq) ENNReal.coe_ne_top hr hqr'
    (fun h ↦ hq2 (by exact_mod_cast h)) hq₁ hqr₁ hq₁2
  simp only [hqinv] at hforc
  rcases hq.lt_or_eq with hq | rfl
  · exact φ.exists_tendsto_of_exists_tendsto_sum_block_sq
      (by exact_mod_cast one_le_two.trans hq.le)
      (φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq hq hqr hr)
      (φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq hq hqr hr) hforc
  · -- At `q = 2` the data series converge by the estimates from the endpoint on.
    have hr' : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
        ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
      simpa using hqr
    rw [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hforc ⊢
    exact φ.exists_tendsto_of_exists_tendsto_sum_block_sq one_le_two
      (φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint
        (hq2 rfl) hr' hr)
      (φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq_of_le_endpoint
        (hq2 rfl) hr' hr) hforc

/-- **The Cauchy problem with `\dot H^γ` data and square-summable forcing, at the pairs
`(∞, r)`.** Let `E` be nontrivial of dimension `n`, let `Pⱼ` be the homogeneous Littlewood–Paley
blocks built from `φ`, let `2 ≤ r < ∞` and `γ = n / 2 - n / r`. Let `(q₁, r₁)` be wave-admissible
with `2 ≤ q₁ ≤ ∞` and `2 ≤ r₁`, with Hölder conjugates `p₁` and `r₁'`, where `q₁ = 2` only in
dimension `n ≥ 4`, and put `γ₁ = n / 2 - n / r₁ - 1 / q₁`. There is `C` such that the following
holds for every `T`, all data `f ∈ \dot H^γ = \dot B^γ_{2,2}` and `g ∈ \dot H^{γ - 1}`, and every
family `F(s)` of tempered distributions whose blocks `Gⱼ(s) = Pⱼ F(s)` at the times `s ∈ [0, T]`
are `L²` functions, integrable on `[0, T]`, with
`∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)} < ∞`: the dyadic series

`∑ⱼ (cos(tD) Pⱼ f + D⁻¹ sin(tD) Pⱼ g + ∫₀ᵗ D⁻¹ sin((t - s)D) Gⱼ(s) ds)`

converges in `L^∞([0, T]; L^r_x)` to some `U : ℝ → L^r`, with

`‖U‖_{L^∞([0, T]; L^r_x)} ≤ C (‖f‖_{\dot H^γ} + ‖g‖_{\dot H^{γ - 1}}`
`  + (∑ⱼ 2^{2j(γ + γ₁ - 1)} ‖Gⱼ‖²_{L^{p₁}([0, T]; L^{r₁'}_x)})^{1/2})`,

and if the data are `L²` functions `f₀`, `g₀` and the forcing is a function `G₀ : ℝ → L²(E)`
integrable on `[0, T]`, then `U(t)` is Duhamel's formula `waveDuhamelSolution ℂ f₀ g₀ G₀ t` for
almost every `t ∈ [0, T]`. At `r = 2` this is the energy class, with `γ = 0`. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveDuhamelSolution_block_sq {r : ℝ≥0∞}
    (hr : 2 ≤ r) (hr_top : r ≠ ∞) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁]
    [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 2)
      (g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 2) (F : ℝ → 𝓢'(E, ℂ))
      (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j, ∀ s ∈ Set.Icc 0 T,
        (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, IntegrableOn (G j) (Set.Icc 0 T)) →
      ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ (volume.restrict (Set.Icc 0 T))) ^ 2 ≠
        ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) -
          ⇑(∑ j ∈ s, waveDuhamelSolution ℂ (f.block j) (g.block j) (G j) t)) r volume) ∞
            (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ (volume.restrict (Set.Icc 0 T)) ≤
          C * (‖f‖ₑ + ‖g‖ₑ + (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^
            (((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal) +
              ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r₁⁻¹).toReal -
                (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁
              (volume.restrict (Set.Icc 0 T))) ^ 2) ^ (2⁻¹ : ℝ)) ∧
        ∀ (f₀ g₀ : Lp ℂ 2 (volume : Measure E)) (G₀ : ℝ → Lp ℂ 2 (volume : Measure E)),
          f.toDistr = f₀ → g.toDistr = g₀ → IntegrableOn G₀ (Set.Icc 0 T) →
          (∀ s ∈ Set.Icc 0 T, (G₀ s : 𝓢'(E, ℂ)) = F s) →
          ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
            ⇑(U t) =ᵐ[volume] ⇑(waveDuhamelSolution ℂ f₀ g₀ G₀ t) :=
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr⟩
  φ.exists_tendsto_of_exists_tendsto_sum_block_sq le_top
    (φ.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveCosPropagator_block_sq hr hr_top)
    (φ.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveSinPropagator_block_sq hr hr_top)
    (φ.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub_sq
      (p₁ := p₁) (r₁' := r₁') hr hr_top hq₁ hr₁ hqr₁ hq₁2)

end ContDiffBump
