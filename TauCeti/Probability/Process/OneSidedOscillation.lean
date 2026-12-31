/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.ENNReal
import TauCeti.Algebra.Order.Floor.GridComparison

/-!
# Oscillations of rescaled sequences from their rises

Let `X i` be random real sequences, with time scales `a i` and space scales `c i > 0`. Suppose that
rapid rises of `X i` are unlikely: the probability that `X i` rises by `δ c i` within `x a i` steps,
from some time at most `T a i`, has upper limit tending to `0` as `x ↓ 0`. Suppose also that, for
arbitrarily small `x`, the increments of `X i` over the grid of mesh `x a i` are at most `δ c i`
with high probability. Then rapid descents of `X i` are unlikely too
(`TauCeti.tendsto_limsup_measure_exists_le_abs_sub`): a rapid descent between two times of the grid
would have to be followed by a rapid rise. The increments over the grid are controlled when the
rescaled sequences converge at fixed times to a process with continuous paths.

This is the reduction at the start of the proof of the tightness of the rescaled height processes of
Galton–Watson forests, whose rises, unlike their descents, are controlled by regeneration.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), proof of Theorem 2.3.1, (2.30)–(2.32), pp. 53–54.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **Rapid descents are unlikely if rapid rises are.** Let `X i` be random real sequences, with
time scales `a i` and space scales `c i > 0`. Suppose that for all `T` and `δ > 0`,

* the probability that `X i` rises by `δ c i` within `x a i` steps after some time `j ≤ T a i` has
  upper limit tending to `0` as `x ↓ 0`;
* the probability that an increment of `X i` between two successive times `⌊r x a i⌋₊`, `r x ≤ T`,
  is at least `δ c i` in absolute value has arbitrarily small upper limit for arbitrarily small `x`.

Then for all `T` and `δ > 0` the probability that `X i` moves by at least `δ c i` within `x a i`
steps after some time `j ≤ T a i` has upper limit tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_measure_exists_le_abs_sub {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, ℕ → Ω i → ℝ} {a c : ι → ℝ}
    (hc : ∀ᶠ i in l, 0 < c i)
    (hrise : ∀ T : ℝ, ∀ δ > (0 : ℝ), Tendsto (fun x : ℝ ↦ limsup (fun i ↦ μ i {ω | ∃ j k : ℕ,
      j ≤ T * a i ∧ k ≤ x * a i ∧ X i j ω + δ * c i ≤ X i (j + k) ω}) l) (𝓝[>] 0) (𝓝 0))
    (hgrid : ∀ T : ℝ, ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ᶠ x : ℝ in 𝓝[>] 0,
      limsup (fun i ↦ μ i {ω | ∃ r : ℕ, r * x ≤ T ∧
        δ * c i ≤ |X i ⌊(r + 1 : ℕ) * (x * a i)⌋₊ ω - X i ⌊r * (x * a i)⌋₊ ω|}) l ≤ ε)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun i ↦ μ i {ω | ∃ j k : ℕ,
      j ≤ T * a i ∧ k ≤ x * a i ∧ δ * c i ≤ |X i (j + k) ω - X i j ω|}) l) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- Rises within `3 x a i` steps and increments over the grid of mesh `x a i`, by `(δ / 8) c i`.
  have h3 : Tendsto (fun x : ℝ ↦ 3 * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (by simpa using (continuous_const_mul (3 : ℝ)).tendsto 0 :
        Tendsto (fun x : ℝ ↦ 3 * x) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos three_pos hx
  have hev := (ENNReal.tendsto_nhds_zero.1 ((hrise (T + 1) (δ / 8) (by positivity)).comp h3)
    _ hε2).and ((Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)))
  obtain ⟨x, hgx, hrx, hx0, hx1⟩ :=
    ((hgrid (T + 2) (δ / 8) (by positivity) _ hε2).and_eventually hev).exists
  filter_upwards [Ioo_mem_nhdsGT hx0] with x' hx'
  refine (limsup_le_limsup (v := fun i ↦ _ + _) (hc.mono fun i hci ↦ (measure_mono ?_).trans
    (measure_union_le _ _))).trans ((ENNReal.limsup_add_le _ _).trans
      ((add_le_add hrx hgx).trans_eq (ENNReal.add_halves ε)))
  rintro ω ⟨j, k, hj, hk, hX⟩
  by_contra hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hω
  obtain ⟨hω1, hω2⟩ := hω
  -- There is no move without a step, so `a i > 0`.
  have ha : 0 < a i := by
    rcases k.eq_zero_or_pos with rfl | hk0
    · rw [add_zero, sub_self, abs_zero] at hX
      exact absurd hX (not_le.2 (by positivity))
    · exact pos_of_mul_pos_right ((Nat.cast_pos.2 hk0).trans_le hk) hx'.1.le
  have hkx : (k : ℝ) ≤ x * a i := hk.trans (by gcongr; exact hx'.2.le)
  have hjk : ((j + k : ℕ) : ℝ) ≤ (T + x) * a i := by push_cast; linarith
  have h := abs_sub_le_of_abs_floor_succ_sub_le (f := fun n ↦ X i n ω) (y := x * a i)
    (K := j + k) (r := δ / 8 * c i) (u := δ / 8 * c i) (by positivity) (fun i' l' hil hi hl ↦ ?_)
    (fun r hr ↦ ?_) (Nat.le_add_right j k) le_rfl (by push_cast; gcongr)
  · have := mul_pos hδ hci
    rw [two_nsmul] at h
    linarith
  · have hi' : (i' : ℝ) ≤ (j + k : ℕ) := Nat.cast_le.2 hi
    have h := hω1 i' (l' - i') (hi'.trans (hjk.trans (by gcongr)))
      (by rw [Nat.cast_sub hil]; linarith)
    rw [Nat.add_sub_cancel' hil] at h
    exact h.le
  · refine (hω2 r (le_of_mul_le_mul_right ?_ ha)).le
    calc r * x * a i ≤ (T + x) * a i + x * a i := by linarith
      _ ≤ (T + 2) * a i := by nlinarith

end TauCeti
