/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Calculus.Deriv.GridIncrements
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Bulinskaya's lemma

Let `f : ℝ → Ω → ℝ` be a process on a measure space `(Ω, P)`, and suppose that the laws of the
variables `f t`, `t ∈ [a, b]`, have densities bounded by one constant `M < ∞`, in the form
`P.map (f t) ≤ M • volume`. Then, for every level `u`, almost surely there is no `t ∈ [a, b]` at
which the path `s ↦ f s ω` has the value `u` and derivative `0`: the paths have no tangency with
the level `u`. For paths which are differentiable on `[a, b]` this says that almost surely no
`t ∈ [a, b]` has `f t = u` and `f' t = 0`, which is the regularity that makes the upcrossings and
downcrossings of `u` the only level points, as Rice's formula needs.

The event is an uncountable union and need not be measurable; the statement is that its (outer)
measure is zero. The measure `P` need not be finite, and the tangency is tested with the
derivative within `[a, b]`, so that only the values of the process on `[a, b]` enter.

The proof covers the event. Fix `ρ > 0`. On a path with a tangency at `t`, the difference
`f s - u` is `o(s - t)`, so on every sufficiently fine uniform grid with `n + 1` cells the grid
point `s` just left of `t` has `|f s - u| ≤ ρ / (n + 1)`; how fine the grid must be depends on the
path. The set `A n` of the `ω` for which some point of the `n`-th grid has this property has
measure at most `(n + 2) * M * 2 * ρ / (n + 1) ≤ 4 * M * ρ`, and the event lies in the increasing
union over `N` of the sets `⋂ n ≥ N, A n`, whose measure is therefore at most `4 * M * ρ`. Let `ρ`
tend to `0`. Since the fineness may depend on the path, no uniformity of the derivative, and so no
continuity of it, is needed.

Differentiability cannot be dropped from the form with `deriv`: on `Ω = [0, 1]` with Lebesgue
measure, the process `f t ω = ω + t + 1_ℚ(t)` has uniform laws and nowhere continuous paths, so
that `deriv` is its junk value `0` everywhere, and for every irrational `ω` the point `t = 1 - ω`
of `[0, 1]` has `f t ω = 1`.

## Main results

* `TauCeti.measure_exists_eq_and_hasDerivWithinAt_eq_zero`: Bulinskaya's lemma, with the
  tangency stated by `HasDerivWithinAt` and no hypothesis on the paths.
* `TauCeti.measure_exists_eq_and_deriv_eq_zero`: Bulinskaya's lemma for paths almost surely
  differentiable at the points of `[a, b]`, with the tangency stated by `deriv`.
* `IsOpen.ae_forall_deriv_ne_zero_of_hasGaussianLaw`: a family of Gaussian variables with nonzero
  variances and almost surely differentiable paths on an open set almost surely has no tangency
  with a given level.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in
  Mathematics, Springer, 2007, Lemma 11.2.10, p. 277, which under a bounded joint density of
  `(f t, f' t)` gives a variant; the form here needs only the densities of the `f t`.
* E. V. Bulinskaya, *On the mean number of crossings of a level by a stationary Gaussian process*,
  Theory Probab. Appl. 6 (1961), 435–438.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℝ → Ω → ℝ} {a b : ℝ} {M : ℝ≥0∞}

/-- The covering bound in Bulinskaya's lemma: the event of a tangency with the level `u` on
`[a, b]` has measure at most `M * (4 * ρ)`, for every `ρ > 0`. -/
private theorem measure_exists_eq_and_hasDerivWithinAt_le
    (hm : ∀ t ∈ Icc a b, AEMeasurable (f t) P)
    (hdens : ∀ t ∈ Icc a b, P.map (f t) ≤ M • volume) (u : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    P {ω | ∃ t ∈ Icc a b, f t ω = u ∧ HasDerivWithinAt (fun s ↦ f s ω) 0 (Icc a b) t} ≤
      M * ENNReal.ofReal (4 * ρ) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty hba.not_ge]
  set A : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Finset.range (n + 2),
    {ω | |f (a + k * ((b - a) / (n + 1))) ω - u| ≤ ρ / (n + 1)}
  have hPA (n : ℕ) : P (A n) ≤ M * ENNReal.ofReal (4 * ρ) := by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hterm : ∀ k ∈ Finset.range (n + 2),
        P {ω | |f (a + k * ((b - a) / (n + 1))) ω - u| ≤ ρ / (n + 1)} ≤
          M * ENNReal.ofReal (2 * (ρ / (n + 1))) := fun k hk ↦ by
      have hk' : (k : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hmem : a + k * ((b - a) / (n + 1)) ∈ Icc a b := by
        have h0 : 0 ≤ (b - a) / (n + 1) := div_nonneg (sub_nonneg.2 hab) hn1.le
        have h1 : (k : ℝ) * ((b - a) / (n + 1)) ≤ (n + 1) * ((b - a) / (n + 1)) := by gcongr
        rw [mul_div_cancel₀ _ hn1.ne'] at h1
        constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h0]
      have hset : {ω | |f (a + k * ((b - a) / (n + 1))) ω - u| ≤ ρ / (n + 1)} =
          f (a + k * ((b - a) / (n + 1))) ⁻¹' Metric.closedBall u (ρ / (n + 1)) := by
        ext ω
        simp [Real.dist_eq]
      rw [hset, ← Measure.map_apply_of_aemeasurable (hm _ hmem) measurableSet_closedBall,
        ← Real.volume_closedBall]
      exact hdens _ hmem _
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm]
    gcongr
    rw [← ENNReal.ofReal_natCast (n + 2), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn1]
    push_cast
    nlinarith
  have hsub : {ω | ∃ t ∈ Icc a b, f t ω = u ∧
      HasDerivWithinAt (fun s ↦ f s ω) 0 (Icc a b) t} ⊆ ⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n := by
    rintro ω ⟨t, ht, htu, ht'⟩
    obtain ⟨N, hN⟩ := ht'.exists_forall_exists_grid_abs_sub_le ht htu hρ
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn ↦ ?_⟩
    obtain ⟨k, hk, hle⟩ := hN n hn
    exact mem_iUnion₂.2 ⟨k, hk, hle⟩
  have hmono : Monotone fun N ↦ ⋂ n, ⋂ (_ : N ≤ n), A n := fun N N' h ω hω ↦
    mem_iInter₂.2 fun n hn ↦ mem_iInter₂.1 hω n (h.trans hn)
  calc P {ω | ∃ t ∈ Icc a b, f t ω = u ∧ HasDerivWithinAt (fun s ↦ f s ω) 0 (Icc a b) t}
      ≤ P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := measure_mono hsub
    _ = ⨆ N, P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ M * ENNReal.ofReal (4 * ρ) := iSup_le fun N ↦
        (measure_mono (iInter₂_subset N le_rfl)).trans (hPA N)

/-- **Bulinskaya's lemma.** Let the laws of the variables `f t`, `t ∈ [a, b]`, be bounded by
`M • volume` with `M < ∞`. Then the set of `ω` for which the path `s ↦ f s ω` has, at some
`t ∈ [a, b]`, the value `u` and derivative `0` within `[a, b]`, has measure zero. No regularity
of the paths is assumed. -/
theorem measure_exists_eq_and_hasDerivWithinAt_eq_zero
    (hm : ∀ t ∈ Icc a b, AEMeasurable (f t) P) (hM : M ≠ ⊤)
    (hdens : ∀ t ∈ Icc a b, P.map (f t) ≤ M • volume) (u : ℝ) :
    P {ω | ∃ t ∈ Icc a b, f t ω = u ∧ HasDerivWithinAt (fun s ↦ f s ω) 0 (Icc a b) t} = 0 := by
  have hlim : Tendsto (fun ρ : ℝ ↦ M * ENNReal.ofReal (4 * ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ρ : ℝ ↦ 4 * ρ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 4
    have h1 := ENNReal.tendsto_ofReal h0
    have h2 := ENNReal.Tendsto.const_mul (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (Or.inr hM)
    rwa [ENNReal.ofReal_zero, mul_zero] at h2
  exact le_antisymm (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ρ hρ ↦
    measure_exists_eq_and_hasDerivWithinAt_le hm hdens u hρ)) zero_le

/-- **Bulinskaya's lemma** for almost surely differentiable paths: if almost every path
`s ↦ f s ω` is differentiable at the points of `[a, b]` and the laws of the `f t`, `t ∈ [a, b]`,
are bounded by `M • volume` with `M < ∞`, then for every level `u` the set of `ω` for which some
`t ∈ [a, b]` has `f t ω = u` and vanishing derivative of the path at `t` has measure zero. -/
theorem measure_exists_eq_and_deriv_eq_zero (hm : ∀ t ∈ Icc a b, AEMeasurable (f t) P)
    (hd : ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun s ↦ f s ω) t) (hM : M ≠ ⊤)
    (hdens : ∀ t ∈ Icc a b, P.map (f t) ≤ M • volume) (u : ℝ) :
    P {ω | ∃ t ∈ Icc a b, f t ω = u ∧ deriv (fun s ↦ f s ω) t = 0} = 0 := by
  refine measure_mono_null_ae ?_ (measure_exists_eq_and_hasDerivWithinAt_eq_zero hm hM hdens u)
  filter_upwards [hd] with ω hω
  rintro ⟨t, ht, htu, ht'⟩
  exact ⟨t, ht, htu, (ht' ▸ (hω t ht).hasDerivAt).hasDerivWithinAt⟩

end TauCeti

namespace IsOpen

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℝ → Ω → ℝ}

/-- **Bulinskaya's lemma for Gaussian variables.** Let `f t`, for `t` in an open set `U ⊆ ℝ`, be
real Gaussian variables with nonzero variances, and let almost every path `s ↦ f s ω` be
differentiable at the points of `U`. Then for every level `u`, almost surely the path has nonzero
derivative at every `t ∈ U` with `f t ω = u`. The variables need be neither centred nor jointly
Gaussian. The variances must not vanish: for a standard normal `ξ`, every path of `f t = t ^ 2 * ξ`
has value and derivative `0` at `t = 0`. -/
theorem ae_forall_deriv_ne_zero_of_hasGaussianLaw {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ t ∈ U, HasGaussianLaw (f t) P) (hv : ∀ t ∈ U, Var[f t; P] ≠ 0)
    (hd : ∀ᵐ ω ∂P, ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ f s ω) t) (u : ℝ) :
    ∀ᵐ ω ∂P, ∀ t ∈ U, f t ω = u → deriv (fun s ↦ f s ω) t ≠ 0 := by
  -- Paths continuous at `t` make the variance continuous at `t`, so near `t` it is bounded below,
  -- and the densities are bounded above.
  have hloc (t : ℝ) (ht : t ∈ U) : ∃ a b, Icc a b ∈ 𝓝 t ∧ Icc a b ⊆ U ∧
      ∀ s ∈ Icc a b, Var[f t; P] / 2 < Var[f s; P] := by
    have hpos : 0 < Var[f t; P] := (variance_nonneg _ _).lt_of_ne' (hv t ht)
    have hcont : ContinuousAt (fun s ↦ Var[f s; P]) t :=
      (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨t, ht⟩)).1 <|
        tendsto_variance_of_ae_tendsto (fun s ↦ hf s s.property) <| hd.mono fun ω hω ↦
          (hω t ht).continuousAt.tendsto.comp continuousAt_subtypeVal
    obtain ⟨a, b, -, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      ((hcont.eventually_const_lt (half_lt_self hpos)).and (hU.mem_nhds ht))
    exact ⟨a, b, hab, fun s hs ↦ (hsub hs).2, fun s hs ↦ (hsub hs).1⟩
  choose! a b hab hsub hlow using hloc
  obtain ⟨T, hTU, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun t ht ↦ mem_nhdsWithin_of_mem_nhds (hab t ht)
  have hnull : ∀ᵐ ω ∂P, ∀ t ∈ T, ∀ s ∈ Icc (a t) (b t),
      ¬(f s ω = u ∧ deriv (fun r ↦ f r ω) s = 0) := by
    refine (ae_ball_iff hT).2 fun t ht ↦ ?_
    have hpos : 0 < Var[f t; P] := (variance_nonneg _ _).lt_of_ne' (hv t (hTU ht))
    have h := TauCeti.measure_exists_eq_and_deriv_eq_zero
      (M := .ofReal (√(2 * Real.pi * (Var[f t; P] / 2)))⁻¹)
      (fun s hs ↦ (hf s (hsub t (hTU ht) hs)).aemeasurable)
      (hd.mono fun ω hω s hs ↦ hω s (hsub t (hTU ht) hs)) ENNReal.ofReal_ne_top
      (fun s hs ↦ Measure.le_iff'.2 fun A ↦ ?_) u
    · simpa [ae_iff, and_assoc] using h
    · have hs' := hlow t (hTU ht) s hs
      rw [(hf s (hsub t (hTU ht) hs)).map_eq_gaussianReal, smul_apply, smul_eq_mul]
      refine (TauCeti.Probability.gaussianReal_apply_le _
        (by simpa using (half_pos hpos).trans hs') A).trans ?_
      rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
      gcongr
  filter_upwards [hnull] with ω hω t ht htu h0
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hcover ht)
  exact hω s hs t hts ⟨htu, h0⟩

end IsOpen
