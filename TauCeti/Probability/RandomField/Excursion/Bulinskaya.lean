/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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
* `TauCeti.measure_exists_eq_and_deriv_eq_zero`: Bulinskaya's lemma for paths differentiable at
  the points of `[a, b]`, with the tangency stated by `deriv`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in
  Mathematics, Springer, 2007, Lemma 11.2.10, p. 277, which under a bounded joint density of
  `(f t, f' t)` gives a variant; the form here needs only the densities of the `f t`.
* E. V. Bulinskaya, *On the mean number of crossings of a level by a stationary Gaussian process*,
  Theory Probab. Appl. 6 (1961), 435–438.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- A point `t` of `[a, b]` lies less than one mesh width to the right of a point of the uniform
grid with `n + 1` cells. -/
private theorem exists_grid_point {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (n : ℕ) :
    ∃ k ∈ Finset.range (n + 2), a + k * ((b - a) / (n + 1)) ∈ Icc a t ∧
      t - (a + k * ((b - a) / (n + 1))) < (b - a) / (n + 1) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hh0 : 0 < (b - a) / (n + 1) := div_pos (sub_pos.2 hab) hn1
  have hta : 0 ≤ (t - a) / ((b - a) / (n + 1)) := div_nonneg (sub_nonneg.2 ht.1) hh0.le
  have hk1 := (le_div_iff₀ hh0).1 (Nat.floor_le hta)
  have hk2 := (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one ((t - a) / ((b - a) / (n + 1))))
  have hkn : ⌊(t - a) / ((b - a) / (n + 1))⌋₊ ≤ n + 1 := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hh0, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hn1.ne']
    linarith [ht.2]
  refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le hkn), ⟨?_, ?_⟩, ?_⟩
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊(t - a) / ((b - a) / (n + 1))⌋₊) hh0.le
    linarith
  · linarith
  · linarith

/-- If `g` has the value `u` and derivative `0` within `[a, b]` at a point of `[a, b]`, then on
every sufficiently fine uniform grid of `[a, b]` some grid point has a value within `ρ` times the
reciprocal of the number of cells of `u`. -/
private theorem exists_forall_exists_abs_sub_le {g : ℝ → ℝ} {a b t u : ℝ} (ht : t ∈ Icc a b)
    (hgt : g t = u) (hg : HasDerivWithinAt g 0 (Icc a b) t) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ k ∈ Finset.range (n + 2),
      |g (a + k * ((b - a) / (n + 1))) - u| ≤ ρ / (n + 1) := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hab
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact ⟨0, fun n _ ↦ ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by
      simpa [hgt] using div_nonneg hρ.le (by positivity : (0 : ℝ) ≤ n + 1)⟩⟩
  have hL : 0 < b - a := sub_pos.2 hab
  -- Near `t` in `[a, b]`, `|g s - g t| ≤ ρ / (b - a) * |s - t|`.
  obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 hg).def (div_pos hρ hL))
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hhδ : (b - a) / (n + 1) < δ := by
    rw [div_lt_iff₀ hδ] at hN
    rw [div_lt_iff₀ hn1]
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨k, hk, hs, hts⟩ := exists_grid_point hab ht n
  refine ⟨k, hk, ?_⟩
  have hmem : a + k * ((b - a) / (n + 1)) ∈ Metric.ball t δ ∩ Icc a b :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
        linarith, hs.1, hs.2.trans ht.2⟩
  have hle : ‖g (a + k * ((b - a) / (n + 1))) - g t - (a + k * ((b - a) / (n + 1)) - t) • 0‖ ≤
      ρ / (b - a) * ‖a + k * ((b - a) / (n + 1)) - t‖ := hδg hmem
  rw [smul_zero, sub_zero, hgt, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm _ t, abs_of_nonneg (sub_nonneg.2 hs.2)] at hle
  refine hle.trans ?_
  calc ρ / (b - a) * (t - (a + k * ((b - a) / (n + 1))))
      ≤ ρ / (b - a) * ((b - a) / (n + 1)) := by gcongr
    _ = ρ / (n + 1) := by field_simp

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
    obtain ⟨N, hN⟩ := exists_forall_exists_abs_sub_le ht htu ht' hρ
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

/-- **Bulinskaya's lemma** for differentiable paths: if the paths `s ↦ f s ω` are differentiable
at the points of `[a, b]` and the laws of the `f t`, `t ∈ [a, b]`, are bounded by `M • volume`
with `M < ∞`, then for every level `u` the set of `ω` for which some `t ∈ [a, b]` has `f t ω = u`
and vanishing derivative of the path at `t` has measure zero. -/
theorem measure_exists_eq_and_deriv_eq_zero (hm : ∀ t ∈ Icc a b, AEMeasurable (f t) P)
    (hd : ∀ ω, ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun s ↦ f s ω) t) (hM : M ≠ ⊤)
    (hdens : ∀ t ∈ Icc a b, P.map (f t) ≤ M • volume) (u : ℝ) :
    P {ω | ∃ t ∈ Icc a b, f t ω = u ∧ deriv (fun s ↦ f s ω) t = 0} = 0 := by
  refine measure_mono_null ?_ (measure_exists_eq_and_hasDerivWithinAt_eq_zero hm hM hdens u)
  rintro ω ⟨t, ht, htu, ht'⟩
  exact ⟨t, ht, htu, (ht' ▸ (hd ω t ht).hasDerivAt).hasDerivWithinAt⟩

end TauCeti
