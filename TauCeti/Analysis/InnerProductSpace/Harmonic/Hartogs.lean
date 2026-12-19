/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic

/-!
# The Hartogs dichotomy for sequences of superharmonic functions

Let `s k` be superharmonic functions on a connected open set `Ω`, locally uniformly bounded
below. Then either `s k → ⊤` locally uniformly on `Ω`, or some subsequence has locally bounded
ball means: every point of `Ω` is the centre of a closed ball in `Ω` over which the means of
the subsequence are eventually bounded above by a real constant
(`TauCeti.forall_eventually_lt_or_exists_strictMono_ballMean_le`).

This is the first step of Hartogs' lemma, stated here for superharmonic rather than
subharmonic functions. A superharmonic function is locally integrable and its ball means are
its ordinary averages, so bounded means together with the lower bound give a subsequence
bounded in `L¹_loc(Ω)`. A subsequence is needed: for the
constants `0, 1, 0, 2, 0, 3, …` the means at any ball are neither bounded nor tending to `⊤`.

The proof follows Hörmander. The points of `Ω` at which some ball has eventually bounded means
form an open set, because the means over smaller balls are controlled by the lower bound. The
set is closed in `Ω`: bounded means give points where the functions are bounded, and the
super-mean-value inequality at those points bounds the means over a ball around a nearby
limit point. Failure of locally uniform divergence to `⊤` supplies the first such point.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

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
  exact add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ
    measureReal_nonneg) (sub_nonneg.2 hcM)) c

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

end TauCeti
