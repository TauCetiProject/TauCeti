/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.PackingNumber

/-!
# Nets of bounded multiplicity at all larger scales

Let `μ` be a measure on a pseudometric space, and let `A` be a set at whose points the ball of a
fixed small radius `h` has measure at least `a h ^ d`. If balls of every radius `σ` between `h` and
`σ₀` have measure at most `b σ ^ d`, then a maximal `2 h`-separated subset of `A` is a net of `A`,
and a ball of radius `σ` contains at most `b / a * (2 σ / h) ^ d` of its points: the balls of radius
`h` about these points are disjoint and lie in the ball of radius `2 σ`. So at every scale between
`h` and `σ₀ / 2` the net is no more crowded than a net of a `d`-dimensional set.

Compare `TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall`, which bounds the total number
of points of the net.

## Main results

* `TauCeti.exists_finset_cover_forall_card_filter_dist_le`: the net and its multiplicity bound.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {A : Set X}

/-- **Nets with polynomial multiplicity.** Suppose that `μ (closedBall x h) ≥ a h ^ d` for every
`x ∈ A`, that `μ (closedBall x σ) ≤ b σ ^ d` for every `x` and every `h ≤ σ ≤ σ₀`, and that the
closed `h`-thickening of `A` has finite measure. Then `A` is covered by the closed balls of radius
`2 h` about finitely many points of `A`, of which every closed ball of radius `σ`, for
`h ≤ σ ≤ σ₀ / 2`, contains at most `b / a * (2 σ / h) ^ d`. -/
theorem exists_finset_cover_forall_card_filter_dist_le {a b h σ₀ : ℝ} {d : ℕ}
    (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 < h) (hfin : μ (cthickening h A) ≠ ∞)
    (hlower : ∀ x ∈ A, ENNReal.ofReal (a * h ^ d) ≤ μ (closedBall x h))
    (hupper : ∀ (x : X) (σ : ℝ), h ≤ σ → σ ≤ σ₀ → μ (closedBall x σ) ≤ ENNReal.ofReal (b * σ ^ d)) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ A ⊆ ⋃ c ∈ S, closedBall c (2 * h) ∧
      ∀ (x : X) (σ : ℝ), h ≤ σ → 2 * σ ≤ σ₀ →
        ((S.filter (dist · x ≤ σ)).card : ℝ) ≤ b / a * (2 * σ / h) ^ d := by
  have hhalf : (((2 * h).toNNReal : ℝ≥0) : ℝ) / 2 = h := by
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  obtain ⟨S, hSA, hcover, hdisj, -⟩ :=
    exists_finset_isCover_pairwiseDisjoint_closedBall (μ := μ) (A := A) (ε := (2 * h).toNNReal)
      (m := ENNReal.ofReal (a * h ^ d)) (by simpa only [hhalf] using hlower)
      (ENNReal.ofReal_pos.2 (by positivity)).ne' (by simpa only [hhalf] using hfin)
  simp only [hhalf] at hdisj
  refine ⟨S, hSA, fun x hx ↦ ?_, fun x σ hσ hσ₀ ↦ ?_⟩
  · obtain ⟨c, hc, hxc⟩ := hcover hx
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_closedBall, ← Real.coe_toNNReal (2 * h) (by positivity)]
    exact edist_le_coe.1 hxc
  have hσ0 : 0 < σ := hh.trans_le hσ
  -- The disjoint balls of radius `h` about the points counted lie in the ball of radius `2 σ`.
  have hle : ((S.filter (dist · x ≤ σ)).card : ℝ≥0∞) * ENNReal.ofReal (a * h ^ d) ≤
      ENNReal.ofReal (b * (2 * σ) ^ d) :=
    calc _ = ∑ _c ∈ S.filter (dist · x ≤ σ), ENNReal.ofReal (a * h ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S.filter (dist · x ≤ σ), μ (closedBall c h) :=
        Finset.sum_le_sum fun c hc ↦ hlower c (hSA (Finset.mem_filter.1 hc).1)
      _ = μ (⋃ c ∈ S.filter (dist · x ≤ σ), closedBall c h) :=
        (measure_biUnion_finset (hdisj.subset fun c hc ↦ (Finset.mem_filter.1 hc).1)
          fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ μ (closedBall x (2 * σ)) := measure_mono <| iUnion₂_subset fun c hc ↦
        closedBall_subset_closedBall' (by linarith [(Finset.mem_filter.1 hc).2])
      _ ≤ _ := hupper x _ (by linarith) hσ₀
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

end TauCeti
