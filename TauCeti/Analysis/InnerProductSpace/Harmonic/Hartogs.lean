/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Representative
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Integral.SubMeanValue.Compactness

/-!
# Hartogs' lemma for sequences of superharmonic functions

Let `s k` be superharmonic functions on a connected open set `Ω`, locally uniformly bounded
below. Then either `s k → ⊤` locally uniformly on `Ω`, or some subsequence has locally bounded
ball means: every point of `Ω` is the centre of a closed ball in `Ω` over which the means of
the subsequence are eventually bounded above by a real constant
(`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`).

This is the first step of Hartogs' lemma, stated here for superharmonic rather than
subharmonic functions. A subsequence is needed: for the constants `0, 1, 0, 2, 0, 3, …` the means
at any ball are neither bounded nor tending to `⊤`.

The proof follows Hörmander. The points of `Ω` at which some ball has eventually bounded means
form an open set, because the means over smaller balls are controlled by the lower bound. The
set is closed in `Ω`: bounded means give points where the functions are bounded, and the
super-mean-value inequality at those points bounds the means over a ball around a nearby
limit point. Failure of locally uniform divergence to `⊤` supplies the first such point.

The ball means of a superharmonic function are the averages of its real part
(`TauCeti.IsSuperharmonicOn.ballMean_eq_setAverage_toReal`), so a mean at most `C` and a lower
bound `c` on a ball bound the `L¹` norm there by `μ(ball) (C + 2 |c|)`
(`LowerSemicontinuousOn.setLIntegral_eNorm_toReal_ball_le`). Covering a compact set by
finitely many balls, locally bounded means give boundedness in `L¹_loc(Ω)`
(`TauCeti.exists_forall_setLIntegral_eNorm_toReal_le_of_eventually_ballMean_le`), and the
dichotomy takes the form needed for the compactness step of Hartogs' lemma: either `s k → ⊤`
locally uniformly, or a subsequence is bounded in `L¹_loc(Ω)`
(`TauCeti.forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le`).

A sequence of superharmonic functions bounded in `L¹_loc(Ω)` has a subsequence converging in
`L¹_loc(Ω)` to a superharmonic function `t`, with `t x ≤ liminf_j s (φ j) x` at every point of `Ω`
(`TauCeti.exists_strictMono_isSuperharmonicOn_le_liminf_of_setLIntegral_le`). The negatives of the
real parts have the sub-mean-value property, which makes them relatively compact in `L¹_loc(Ω)`
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`). The
super-mean-value property passes to the limit, which then has a superharmonic representative `t`
(`TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`), and `t x`, the limit of the
ball averages of the limit, is at most `liminf_j s (φ j) x` because each `s (φ j) x` dominates the
ball averages of `s (φ j)` (`TauCeti.le_liminf_of_tendsto_setLIntegral_enorm_sub`). The
inequality may be strict, even on a dense set.

Together with the dichotomy this is **Hartogs' lemma**
(`TauCeti.forall_eventually_lt_or_exists_strictMono_isSuperharmonicOn_le_liminf`): either
`s k → ⊤` locally uniformly on `Ω`, or a subsequence converges in `L¹_loc(Ω)` to a superharmonic
function `t` with `t ≤ liminf_j s (φ j)` everywhere on `Ω`. The subharmonic form, for functions
with values in `[-∞, ∞)`, is
`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

section Metric

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {Ω : Set E} {t : ℕ → E → EReal}

/-- If superharmonic functions are bounded below by `c` on `closedBall w R ⊆ Ω`, and eventually
each is at most `M` at some point of `ball w (R / 4)`, then their means over `ball w (R / 4)`
are eventually bounded above. -/
private theorem exists_eventually_ballMean_le_of_eventually_exists_le
    (ht : ∀ j, IsSuperharmonicOn (t j) Ω μ) {w : E} {R c M : ℝ} (hR : 0 < R)
    (hRΩ : closedBall w R ⊆ Ω) (hc : ∀ j, ∀ y ∈ closedBall w R, (c : EReal) ≤ t j y)
    (hz : ∀ᶠ j in atTop, ∃ z ∈ ball w (R / 4), t j z ≤ M) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (t j) w (R / 4) μ ≤ C := by
  refine ⟨c + μ.real (closedBall w R) / μ.real (ball w (R / 4)) * (M - c), ?_⟩
  filter_upwards [hz] with j ⟨z, hzw, hzM⟩
  rw [mem_ball] at hzw
  have hsub : closedBall z (R / 2) ⊆ closedBall w R :=
    closedBall_subset_closedBall' (by linarith)
  have hmean : ballMean (t j) z (R / 2) μ ≤ M :=
    ((ht j).ballMean_le (by positivity) (hsub.trans hRΩ)).trans hzM
  have hcM : c ≤ M :=
    EReal.coe_le_coe_iff.1 ((hc j z (hsub (mem_closedBall_self (by positivity)))).trans hzM)
  refine (ballMean_le_of_ball_subset (by positivity) (fun y hy ↦ hc j y (hsub hy))
    (ball_subset_ball' (by rw [dist_comm]; linarith)) hmean).trans (EReal.coe_le_coe_iff.2 ?_)
  have hμ : μ.real (ball z (R / 2)) ≤ μ.real (closedBall w R) :=
    measureReal_mono (ball_subset_closedBall.trans hsub) measure_closedBall_lt_top.ne
  have := sub_nonneg.2 hcM
  gcongr

/-- The set of points of `Ω` at which some closed ball in `Ω` carries eventually bounded
means is open. -/
private theorem isOpen_setOf_exists_ballMean_le
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ j, ∀ x ∈ K, (c : EReal) ≤ t j x) :
    IsOpen {w | ∃ r > 0, closedBall w r ⊆ Ω ∧
      ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (t j) w r μ ≤ C} := by
  refine Metric.isOpen_iff.2 fun w ⟨r, hr, hrΩ, C, hC⟩ ↦ ⟨r / 2, by positivity, fun y hy ↦ ?_⟩
  rw [mem_ball] at hy
  obtain ⟨c, hc⟩ := hbdd _ hrΩ (isCompact_closedBall w r)
  refine ⟨r / 2, by positivity, (closedBall_subset_closedBall' (by linarith)).trans hrΩ,
    c + μ.real (ball w r) / μ.real (ball y (r / 2)) * (C - c), ?_⟩
  filter_upwards [hC] with j hj
  exact ballMean_le_of_ball_subset (by positivity) (hc j) (ball_subset_ball' (by linarith)) hj

/-- A point `w` in the closure of the set of `isOpen_setOf_exists_ballMean_le`, with a closed
ball `closedBall w R` in `Ω` on which the functions are bounded below, has eventually bounded
means over `ball w (R / 4)`: bounded means at a nearby centre give nearby points where the
functions are bounded above. -/
private theorem exists_eventually_ballMean_le_of_mem_closure
    (ht : ∀ j, IsSuperharmonicOn (t j) Ω μ)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ j, ∀ x ∈ K, (c : EReal) ≤ t j x)
    {w : E} {R c : ℝ} (hR : 0 < R) (hRΩ : closedBall w R ⊆ Ω)
    (hc : ∀ j, ∀ y ∈ closedBall w R, (c : EReal) ≤ t j y)
    (hw : w ∈ closure {w | ∃ r > 0, closedBall w r ⊆ Ω ∧
      ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (t j) w r μ ≤ C}) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (t j) w (R / 4) μ ≤ C := by
  obtain ⟨a, ⟨ρ, hρ, hρΩ, C, hC⟩, hwa⟩ := Metric.mem_closure_iff.1 hw (R / 8) (by positivity)
  obtain ⟨ca, hca⟩ := hbdd _ hρΩ (isCompact_closedBall a ρ)
  -- Shrink the ball at `a` so that it lies close to `w`.
  set ρ' := min (ρ / 2) (R / 16)
  have hρ' : 0 < ρ' := by positivity
  set C' := ca + μ.real (ball a ρ) / μ.real (ball a ρ') * (C - ca)
  refine exists_eventually_ballMean_le_of_eventually_exists_le (M := C' + 1) ht hR hRΩ hc ?_
  filter_upwards [hC] with j hj
  have hmean : ballMean (t j) a ρ' μ < (C' + 1 : ℝ) :=
    (ballMean_le_of_ball_subset hρ' (hca j)
      (ball_subset_ball ((min_le_left _ _).trans (by linarith))) hj).trans_lt
      (EReal.coe_lt_coe_iff.2 (lt_add_one _))
  obtain ⟨z, hz, hzC⟩ := exists_lt_of_ballMean_lt (measure_ball_pos μ a hρ').ne'
    measure_ball_lt_top.ne hmean
  refine ⟨z, mem_ball.2 ?_, hzC.le⟩
  have := mem_closedBall.1 hz
  have : ρ' ≤ R / 16 := min_le_right _ _
  rw [dist_comm] at hwa
  linarith [dist_triangle z a w]

/-- **Hartogs dichotomy.** Let `s k` be superharmonic on a connected open set `Ω` and
uniformly bounded below on each compact subset of `Ω`. Either `s k → ⊤` uniformly on each
compact subset of `Ω`, or there is a subsequence whose ball means are locally bounded: each
point of `Ω` is the centre of a closed ball in `Ω` over which the means of the subsequence are
eventually bounded above by a real constant. -/
theorem forall_eventually_lt_or_exists_strictMono_ballMean_le {s : ℕ → E → EReal}
    (hs : ∀ k, IsSuperharmonicOn (s k) Ω μ) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ k, ∀ x ∈ K, (c : EReal) ≤ s k x) :
    (∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, (M : EReal) < s k x) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
        ∃ C : ℝ, ∀ᶠ j in atTop, ballMean (s (φ j)) x r μ ≤ C := by
  refine or_iff_not_imp_left.2 fun hnot ↦ ?_
  push Not at hnot
  obtain ⟨K, hKΩ, hK, M, hfreq⟩ := hnot
  -- Points of `K` where a subsequence stays below `M`, converging to some `x₀ ∈ K`.
  obtain ⟨φ₁, hφ₁, hx⟩ := extraction_of_frequently_atTop hfreq
  choose x hxK hxM using hx
  obtain ⟨x₀, hx₀K, φ₂, hφ₂, hlim⟩ := hK.tendsto_subseq hxK
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  set t : ℕ → E → EReal := fun j ↦ s ((φ₁ ∘ φ₂) j)
  have ht (j : ℕ) : IsSuperharmonicOn (t j) Ω μ := hs _
  have htbdd : ∀ L ⊆ Ω, IsCompact L → ∃ c : ℝ, ∀ j, ∀ x ∈ L, (c : EReal) ≤ t j x :=
    fun L hLΩ hL ↦ (hbdd L hLΩ hL).imp fun c hc j ↦ hc _
  -- Every point of `Ω` has a closed ball in `Ω` of radius `R` on which the `t j` are
  -- bounded below.
  have hball (w : E) (hw : w ∈ Ω) : ∃ R > 0, closedBall w R ⊆ Ω ∧
      ∃ c : ℝ, ∀ j, ∀ y ∈ closedBall w R, (c : EReal) ≤ t j y := by
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ w hw
    exact ⟨R / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hRΩ,
      htbdd _ ((closedBall_subset_ball (by linarith)).trans hRΩ) (isCompact_closedBall _ _)⟩
  refine fun y hy ↦ hconn.subset_of_closure_inter_subset (isOpen_setOf_exists_ballMean_le htbdd)
    ?_ ?_ hy
  · -- The limit point `x₀` has a ball with eventually bounded means.
    obtain ⟨R, hR, hRΩ, c, hc⟩ := hball x₀ (hKΩ hx₀K)
    refine ⟨x₀, hKΩ hx₀K, R / 4, by positivity, (closedBall_subset_closedBall (by linarith)).trans
      hRΩ, exists_eventually_ballMean_le_of_eventually_exists_le (M := M) ht hR hRΩ hc ?_⟩
    filter_upwards [hlim.eventually (ball_mem_nhds x₀ (by positivity : 0 < R / 4))] with j hj
    exact ⟨_, hj, hxM _⟩
  · -- A point of `Ω` in the closure has a ball with eventually bounded means.
    rintro w ⟨hwcl, hw⟩
    obtain ⟨R, hR, hRΩ, c, hc⟩ := hball w hw
    exact ⟨R / 4, by positivity, (closedBall_subset_closedBall (by linarith)).trans hRΩ,
      exists_eventually_ballMean_le_of_mem_closure ht htbdd hR hRΩ hc hwcl⟩

/-! ### Boundedness in `L¹_loc` -/

/-- **Locally bounded means give boundedness in `L¹_loc`.** Let `s k` be superharmonic on an open
set `Ω`, uniformly bounded below on each compact subset of `Ω`, and suppose every point of `Ω` is
the centre of a closed ball in `Ω` over which the means of `s k` are eventually bounded above.
Then the real parts of the `s k` are bounded in `L¹(K)` for every compact `K ⊆ Ω`, uniformly in
`k`. -/
theorem exists_forall_setLIntegral_eNorm_toReal_le_of_eventually_ballMean_le
    {s : ℕ → E → EReal} (hs : ∀ k, IsSuperharmonicOn (s k) Ω μ) (hΩ : IsOpen Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ k, ∀ x ∈ K, (c : EReal) ≤ s k x)
    (hmean : ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, ballMean (s k) x r μ ≤ C)
    {K : Set E} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ M : ℝ≥0, ∀ k, ∫⁻ x in K, ‖(s k x).toReal‖ₑ ∂μ ≤ M := by
  choose! r hr hrΩ C hC using hmean
  choose! c hc using fun x (hx : x ∈ Ω) ↦ hbdd _ (hrΩ x hx) (isCompact_closedBall x (r x))
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x (hKΩ hx))
  set f : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in K, ‖(s k x).toReal‖ₑ ∂μ
  set B : ℝ≥0∞ := ∑ x ∈ t, ENNReal.ofReal (μ.real (ball x (r x)) * (C x + 2 * |c x|))
  have hfin (k : ℕ) : f k ≠ ⊤ :=
    (((hs k).locallyIntegrableOn hΩ).integrableOn_compact_subset hKΩ hK).2.ne
  -- Cover `K` by the finitely many balls and bound the integral over each by its mean.
  have hev : ∀ᶠ k in atTop, f k ≤ B := by
    filter_upwards [(t.eventually_all).2 fun x hx ↦ hC x (hKΩ (htK x hx))] with k hk
    calc f k ≤ ∫⁻ y in ⋃ x ∈ t, ball x (r x), ‖(s k y).toReal‖ₑ ∂μ := lintegral_mono_set hKt
      _ ≤ ∑ x ∈ t, ∫⁻ y in ball x (r x), ‖(s k y).toReal‖ₑ ∂μ :=
        lintegral_biUnion_finset_le _ _ _
      _ ≤ B := Finset.sum_le_sum fun x hx ↦ by
        have hxΩ := hKΩ (htK x hx)
        exact ((hs k).lowerSemicontinuousOn.mono (hrΩ x hxΩ)).setLIntegral_eNorm_toReal_ball_le
          (hc x hxΩ k) (hk x hx)
  -- Eventually bounded and finite at each `k`, the integrals are bounded.
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  obtain ⟨M, hM⟩ := (isBoundedUnder_of_eventually_le
    (hev.mono fun k hk ↦ ENNReal.toNNReal_mono hB hk)).bddAbove_range
  exact ⟨M, fun k ↦ (ENNReal.coe_toNNReal (hfin k)).symm.trans_le
    (ENNReal.coe_le_coe.2 (hM ⟨k, rfl⟩))⟩

/-- **Hartogs dichotomy in `L¹_loc`.** Let `s k` be superharmonic on a connected open set `Ω` and
uniformly bounded below on each compact subset of `Ω`. Either `s k → ⊤` uniformly on each
compact subset of `Ω`, or there is a subsequence whose real parts are bounded in `L¹(K)` for every
compact `K ⊆ Ω`, uniformly along the subsequence. -/
theorem forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le
    {s : ℕ → E → EReal} (hs : ∀ k, IsSuperharmonicOn (s k) Ω μ) (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ k, ∀ x ∈ K, (c : EReal) ≤ s k x) :
    (∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, (M : EReal) < s k x) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K ⊆ Ω, IsCompact K →
        ∃ M : ℝ≥0, ∀ j, ∫⁻ x in K, ‖(s (φ j) x).toReal‖ₑ ∂μ ≤ M :=
  (forall_eventually_lt_or_exists_strictMono_ballMean_le hs hΩ hconn hbdd).imp_right
    fun ⟨φ, hφ, hmean⟩ ↦ ⟨φ, hφ, fun _ hKΩ hK ↦
      exists_forall_setLIntegral_eNorm_toReal_le_of_eventually_ballMean_le (fun j ↦ hs (φ j)) hΩ
        (fun L hLΩ hL ↦ (hbdd L hLΩ hL).imp fun _ hc j ↦ hc (φ j)) hmean hKΩ hK⟩

end Metric

/-! ### Hartogs' lemma -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

/-- **Compactness of superharmonic functions in `L¹_loc`.** Let `s k` be superharmonic on an open
set `Ω`, with real parts bounded in `L¹(K)` for every compact `K ⊆ Ω`, uniformly in `k`. Then there
are a subsequence `s (φ j)` and a function `t` superharmonic on `Ω` such that the real parts of the
`s (φ j)` converge to that of `t` in `L¹(K)` for every compact `K ⊆ Ω`, and
`t x ≤ liminf_j s (φ j) x` at every point `x ∈ Ω`. -/
theorem exists_strictMono_isSuperharmonicOn_le_liminf_of_setLIntegral_le {s : ℕ → E → EReal}
    (hs : ∀ k, IsSuperharmonicOn (s k) Ω μ) (hΩ : IsOpen Ω)
    (hL : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ≥0, ∀ k, ∫⁻ x in K, ‖(s k x).toReal‖ₑ ∂μ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t : E → EReal, IsSuperharmonicOn t Ω μ ∧
      (∀ K ⊆ Ω, IsCompact K →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖(s (φ j) x).toReal - (t x).toReal‖ₑ ∂μ) atTop (𝓝 0)) ∧
      ∀ x ∈ Ω, t x ≤ liminf (fun j ↦ s (φ j) x) atTop := by
  have hint (k : ℕ) : LocallyIntegrableOn (fun x ↦ (s k x).toReal) Ω μ :=
    (hs k).locallyIntegrableOn hΩ
  -- The negatives of the real parts have the sub-mean-value property, so a subsequence of them
  -- converges in `L¹_loc(Ω)`, to `g` say.
  obtain ⟨g, hg, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball hΩ
      (u := fun k x ↦ -(s k x).toReal) (fun k ↦ (hint k).neg)
      (fun k ↦ by
        filter_upwards [(hs k).ae_setAverage_toReal_le hΩ] with x hx hxΩ r hr hsub
        simpa only [setAverage_eq, integral_neg, smul_neg, neg_le_neg_iff] using hx hxΩ r hr hsub)
      fun K hK hKΩ ↦ by
        obtain ⟨M, hM⟩ := hL K hKΩ hK
        refine ⟨M, fun k ↦ ?_⟩
        simp only [abs_neg, ← Real.norm_eq_abs]
        rw [integral_norm_eq_lintegral_eNorm
          ((hint k).integrableOn_compact_subset hKΩ hK).aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hM k)).trans_eq (ENNReal.coe_toReal M)
  have hlim' : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(s (φ j) x).toReal - -g x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine fun K hK hKΩ ↦ (hlim K hK hKΩ).congr fun j ↦ lintegral_congr fun x ↦ ?_
    rw [← eNorm_neg, neg_sub', neg_neg, sub_neg_eq_add]
  -- The super-mean-value property passes to the limit `-g`, which therefore has a superharmonic
  -- representative `t`, the limit of its ball averages.
  obtain ⟨t, ht, hae, htend, -⟩ := exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le hΩ hg.neg
    (ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub hΩ (fun j ↦ hint (φ j)) hg.neg
      (fun j ↦ (hs (φ j)).ae_setAverage_toReal_le hΩ) hlim')
  refine ⟨φ, hφ, t, ht, fun K hKΩ hK ↦ (hlim' K hK hKΩ).congr fun j ↦ ?_, fun x hx ↦ ?_⟩
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hK.measurableSet] with x hx hxK
    rw [hx (hKΩ hxK), EReal.toReal_coe, Pi.neg_apply]
  -- Each `s k x` dominates the ball averages of the real part of `s k`.
  exact le_liminf_of_tendsto_setLIntegral_enorm_sub (fun j ↦ hint (φ j)) hg.neg hlim'
    (hΩ.mem_nhds hx) (htend x hx) fun j r hr hsub ↦ (hs _).setAverage_toReal_le hΩ hr hsub

/-- **Hartogs' lemma** for superharmonic functions. Let `s k` be superharmonic on a connected open
set `Ω` and uniformly bounded below on each compact subset of `Ω`. Either `s k → ⊤` uniformly on
each compact subset of `Ω`, or there are a subsequence `s (φ j)` and a function `t` superharmonic
on `Ω` such that the real parts of the `s (φ j)` converge to that of `t` in `L¹(K)` for every
compact `K ⊆ Ω`, and `t x ≤ liminf_j s (φ j) x` at every point `x ∈ Ω`. -/
theorem forall_eventually_lt_or_exists_strictMono_isSuperharmonicOn_le_liminf
    {s : ℕ → E → EReal} (hs : ∀ k, IsSuperharmonicOn (s k) Ω μ) (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ c : ℝ, ∀ k, ∀ x ∈ K, (c : EReal) ≤ s k x) :
    (∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, (M : EReal) < s k x) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t : E → EReal, IsSuperharmonicOn t Ω μ ∧
        (∀ K ⊆ Ω, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(s (φ j) x).toReal - (t x).toReal‖ₑ ∂μ) atTop (𝓝 0)) ∧
        ∀ x ∈ Ω, t x ≤ liminf (fun j ↦ s (φ j) x) atTop :=
  (forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le hs hΩ hconn
    hbdd).imp_right fun ⟨φ₁, hφ₁, hL⟩ ↦
      let ⟨φ₂, hφ₂, t, ht⟩ :=
        exists_strictMono_isSuperharmonicOn_le_liminf_of_setLIntegral_le (fun k ↦ hs (φ₁ k)) hΩ hL
      ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, t, ht⟩

end InnerProductSpace

end TauCeti
