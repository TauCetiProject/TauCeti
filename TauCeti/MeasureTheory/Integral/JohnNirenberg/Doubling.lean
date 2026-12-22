/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Ball-comparison, stopping-radius, and Vitali covering lemmas for John–Nirenberg

Let `(X, μ)` be a pseudometric space equipped with a doubling measure `μ` with doubling constant
`D` (`TauCeti.IsDoubling μ D`), and let `f : X → F` be a function into a real normed space `F`
with `bmoSeminorm f μ ≤ M`.

This file provides the ball-comparison, stopping-radius, Vitali covering, and single-ball level
shift lemmas for the John–Nirenberg inequality on spaces of homogeneous type:

* `TauCeti.setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, for `y ∈ B(x₀, r₀)` and `r₀ / 4 ≤ r ≤ 2 r₀`, the mean deviation of `f`
  on `B(y, r)` from `f_{B(x₀, r₀)}` is at most `D³ (1 + D²) M`.
* `TauCeti.exists_radius_setLAverage_gt_and_forall_le`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, at a point `y ∈ B(x₀, r₀)` where some ball `B(y, r)` with
  `r ∈ (0, 2 r₀]` exceeds a threshold `β ≥ D³ (1 + D²) M`, there exists `r ∈ (0, r₀ / 4)` where
  the mean deviation on `B(y, r)` exceeds `β` while on `B(y, r')` it is at most `β` for every
  `2 r ≤ r' ≤ 2 r₀`.
* `TauCeti.exists_vitali_ball_cover_measure_sum_le`: on a `D`-doubling space with
  `bmoSeminorm f μ ≤ M`, Vitali `4B` covering of a subset `E' ⊆ B(x₀, r₀)` with positive stopping
  radii `rfun y ∈ (0, r₀ / 3)` where the mean deviation from `f_{B(x₀, r₀)}` exceeds `β`,
  yielding a countable pairwise-disjoint subfamily `u ⊆ E'` with
  `β * ∑' y : u, μ (ball y (rfun y)) ≤ D (1 + D) M * μ (ball x₀ r₀)`.
* `TauCeti.measure_inter_ball_two_pow_mul_le_of_isDoubling`: for a complete normed space `F` and
  an a.e. strongly measurable `f` on a `D`-doubling space, single-ball level-shift step reducing
  level `(N + 1) β` relative to `c₀` on `B(y, 2 ^ k * r)` to level `N β` relative to
  `f_{B(y, 2 ^ k * r)}`, yielding `μ (E' ∩ B(y, 2 ^ k * r)) ≤ C * D ^ k * μ (B(y, r))`.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
* S. M. Buckley, *Inequalities of John–Nirenberg type in doubling spaces*, J. Anal. Math. **79**
  (1999), 215–240.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {D : ℝ≥0}

/-- On a `D`-doubling space, if `bmoSeminorm f μ ≤ M`, then for `y ∈ B(x₀, r₀)` and
`r₀ / 4 ≤ r ≤ 2 r₀`, the mean deviation of `f` from `f_{B(x₀, r₀)}` on `B(y, r)` is at most
`D³ (1 + D²) M`. -/
theorem setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge (hD : IsDoubling μ D) {f : X → F}
    {M : ℝ≥0∞} {x₀ y : X} {r₀ r : ℝ} (hfM : bmoSeminorm f μ ≤ M) (hy : y ∈ ball x₀ r₀)
    (hr1 : r₀ / 4 ≤ r) (hr2 : r ≤ 2 * r₀) :
    ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by
  have hμr : μ (ball y (2 * r₀)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball y r) :=
    (measure_mono (ball_subset_ball (by linarith))).trans (hD.measure_ball_two_pow_mul_le y r 3)
  by_cases htop : μ (ball y (2 * r₀)) = ∞
  · have hrtop : μ (ball y r) = ∞ := by
      by_contra h
      exact ENNReal.mul_ne_top (by simp) h (top_le_iff.1 (htop ▸ hμr))
    simp [setLAverage_eq, hrtop]
  have hsub₀₂ : ball x₀ r₀ ⊆ ball y (2 * r₀) := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z x₀ y, dist_comm x₀ y]
  have hsub₂₄ : ball y (2 * r₀) ⊆ ball x₀ (2 ^ 2 * r₀) := fun z hz ↦ by
    rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z y x₀]
  have hB₂ : ⨍⁻ z in ball y (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤
      (1 + (D : ℝ≥0∞) ^ 2) * M :=
    (setLAverage_enorm_sub_setAverage_le_of_subset hsub₀₂
      ((measure_mono hsub₂₄).trans (hD.measure_ball_two_pow_mul_le x₀ r₀ 2))).trans <|
      mul_le_mul_right
        ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y (2 * r₀)).trans hfM) _
  calc ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ
      ≤ μ (ball y (2 * r₀)) / μ (ball y r) *
          ⨍⁻ z in ball y (2 * r₀), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (ball_subset_ball hr2) htop
    _ ≤ (D : ℝ≥0∞) ^ 3 * ((1 + (D : ℝ≥0∞) ^ 2) * M) :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hμr) hB₂
    _ = (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M := by ring

/-- On a `D`-doubling space, if `bmoSeminorm f μ ≤ M` and `D³ (1 + D²) M ≤ β`, then at a point
`y ∈ B(x₀, r₀)` where `⨍⁻_{B(y, r)} ‖f - f_{B(x₀, r₀)}‖ₑ > β` for some `r ∈ (0, 2 r₀]`, there
exists `r ∈ (0, r₀ / 4)` where the average over `B(y, r)` exceeds `β` while on `B(y, r')` it is
at most `β` for every `2 r ≤ r' ≤ 2 r₀`. -/
theorem exists_radius_setLAverage_gt_and_forall_le (hD : IsDoubling μ D) {f : X → F}
    {M β : ℝ≥0∞} {x₀ y : X} {r₀ : ℝ} (hfM : bmoSeminorm f μ ≤ M)
    (hβ : (D : ℝ≥0∞) ^ 3 * (1 + (D : ℝ≥0∞) ^ 2) * M ≤ β) (hy : y ∈ ball x₀ r₀)
    (hSne : {r ∈ Ioc 0 (2 * r₀) | β <
      ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ}.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ r < r₀ / 4 ∧
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ∧
      ∀ r', 2 * r ≤ r' → r' ≤ 2 * r₀ →
        ⨍⁻ z in ball y r', ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β := by
  have hge : ∀ r, r₀ / 4 ≤ r → r ≤ 2 * r₀ →
      ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ ≤ β := fun r hr1 hr2 ↦
    (setLAverage_enorm_sub_setAverage_ball_le_of_radius_ge hD hfM hy hr1 hr2).trans hβ
  have hne : ∃ r, 0 < r ∧ r ≤ r₀ / 4 ∧
      β < ⨍⁻ z in ball y r, ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ := by
    obtain ⟨r, ⟨hr0, hr2⟩, hgt⟩ := hSne
    refine ⟨r, hr0, ?_, hgt⟩
    by_contra! hlt
    exact hgt.not_ge (hge r hlt.le hr2)
  obtain ⟨r, ⟨hr0, hrle, hgt⟩, hstop⟩ :=
    Real.exists_lt_and_forall_mul_le one_lt_two hne (fun r hr1 hr2 ↦ hge r hr1.le hr2)
  have hrlt : r < r₀ / 4 := hrle.lt_of_ne fun h ↦
    hgt.not_ge (hge r h.ge (by linarith))
  exact ⟨r, hr0, hrlt, hgt, hstop⟩

/-- On a `D`-doubling space (`IsDoubling μ D`) with `bmoSeminorm f μ ≤ M`, a Vitali `4B`
covering of a subset `E' ⊆ B(x₀, r₀)` with positive stopping radii `0 < rfun y < r₀ / 3` where
the mean deviation from `f_{B(x₀, r₀)}` exceeds `β`, yielding a countable pairwise-disjoint
subfamily `u ⊆ E'` whose `4`-enlargements cover `E'` and satisfy
`β * ∑' y : u, μ (ball y (rfun y)) ≤ D (1 + D) M * μ (ball x₀ r₀)`. -/
theorem exists_vitali_ball_cover_measure_sum_le [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F}
    {M β : ℝ≥0∞} (hfM : bmoSeminorm f μ ≤ M) {x₀ : X} {r₀ : ℝ} {E' : Set X}
    (hE'B : E' ⊆ ball x₀ r₀) {rfun : X → ℝ} (hpos : ∀ y ∈ E', 0 < rfun y)
    (hlt : ∀ y ∈ E', rfun y < r₀ / 3)
    (hgt : ∀ y ∈ E', β < ⨍⁻ z in ball y (rfun y), ‖f z - ⨍ w in ball x₀ r₀, f w ∂μ‖ₑ ∂μ) :
    ∃ u ⊆ E', u.Countable ∧ E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) ∧
      β * ∑' y : u, μ (ball (y : X) (rfun y)) ≤
        (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by
  by_cases hr₀ : 0 < r₀
  · set c₀ := ⨍ w in ball x₀ r₀, f w ∂μ
    have hne : ∀ y ∈ E', (ball y (rfun y)).Nonempty := fun y hy ↦ ⟨y, mem_ball_self (hpos y hy)⟩
    -- Extract a pairwise-disjoint Vitali subfamily whose `4`-enlargements cover `E'`.
    obtain ⟨u, huE', hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun y ↦ ball y (rfun y)) E' rfun (3 / 2) (by norm_num)
      (fun y hy ↦ (hpos y hy).le) (r₀ / 3) (fun y hy ↦ (hlt y hy).le) hne
    have hE'sub : E' ⊆ ⋃ y ∈ u, ball y (4 * rfun y) := fun x hx ↦ by
      obtain ⟨y, hy, ⟨w, hw1, hw2⟩, hδ⟩ := hcov x hx
      refine mem_biUnion hy (mem_ball.2 ?_)
      simp only [mem_ball] at hw1 hw2
      linarith [dist_triangle x w y, dist_comm x w, hpos y (huE' hy)]
    -- Bound `β * ∑' y : u, μ (ball y (rfun y))` via the integral of `‖f - c₀‖ₑ` over `B(x₀, 2 r₀)`.
    have hsum : β * ∑' y : u, μ (ball (y : X) (rfun y)) ≤
        (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by
      rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
      refine iSup_le fun s ↦ ?_
      rw [Finset.mul_sum]
      have hsub2 (y : u) : ball (y : X) (rfun y) ⊆ ball x₀ (2 * r₀) := fun z hz ↦ by
        have hyB : (y : X) ∈ ball x₀ r₀ := hE'B (huE' y.property)
        have hylt : rfun y < r₀ / 3 := hlt y (huE' y.property)
        rw [mem_ball] at hyB hz ⊢; linarith [dist_triangle z y x₀]
      calc ∑ y ∈ s, β * μ (ball (y : X) (rfun y))
          ≤ ∑ y ∈ s, ∫⁻ z in ball (y : X) (rfun y), ‖f z - c₀‖ₑ ∂μ := Finset.sum_le_sum fun y _ ↦
            mul_measure_le_setLIntegral_of_le_setLAverage (hgt y (huE' y.property)).le
        _ = ∫⁻ z in ⋃ y ∈ s, ball (y : X) (rfun y), ‖f z - c₀‖ₑ ∂μ :=
            (lintegral_biUnion_finset (t := fun y : u ↦ ball (y : X) (rfun y))
              (fun a _ b _ hab ↦ hdisj a.property b.property (Subtype.coe_injective.ne hab))
              (fun _ _ ↦ measurableSet_ball) _).symm
        _ ≤ ∫⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ :=
            lintegral_mono_set (iUnion₂_subset fun y _ ↦ hsub2 y)
        _ = μ (ball x₀ (2 * r₀)) * ⨍⁻ z in ball x₀ (2 * r₀), ‖f z - c₀‖ₑ ∂μ :=
            (measure_mul_setLAverage _ (hD.measure_ball_ne_top _ _)).symm
        _ ≤ (D * μ (ball x₀ r₀)) * ((1 + (D : ℝ≥0∞)) * M) := mul_le_mul'
            (hD.measure_ball_two_mul_le x₀ r₀) ((setLAverage_enorm_sub_setAverage_le_of_subset
              (ball_subset_ball (by linarith)) (hD.measure_ball_two_mul_le x₀ r₀)).trans
              (mul_le_mul_right ((setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ x₀ _).trans
                hfM) _))
        _ = (D : ℝ≥0∞) * (1 + (D : ℝ≥0∞)) * M * μ (ball x₀ r₀) := by ring
    have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
    exact ⟨u, huE', hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun y hy ↦ hne y (huE' hy)), hE'sub, hsum⟩
  · have hE' : E' = ∅ := subset_empty_iff.1 (hE'B.trans (by simp [ball_eq_empty.2 (not_lt.1 hr₀)]))
    exact ⟨∅, empty_subset _, countable_empty, by simp [hE'], by simp⟩

/-- Single-ball level-shift step for the John–Nirenberg induction on a `D`-doubling space: for a
complete normed space `F` and an a.e. strongly measurable `f`, on `B(y, 2 ^ k * r)` where
`⨍⁻_{B(y, 2 ^ k * r)} ‖f - c₀‖ₑ ≤ β`, level `(N + 1) β` relative to `c₀` reduces to level `N β`
relative to `f_{B(y, 2 ^ k * r)}`, yielding
`μ (E' ∩ B(y, 2 ^ k * r)) ≤ C * D ^ k * μ (B(y, r))`. -/
theorem measure_inter_ball_two_pow_mul_le_of_isDoubling [CompleteSpace F] [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) {f : X → F} (hf : AEStronglyMeasurable f μ) {β C : ℝ≥0∞} {c₀ : F}
    {N k : ℕ} {y : X} {r : ℝ} {E' : Set X}
    (hE' : ∀ z ∈ E', ((N + 1 : ℕ) : ℝ≥0∞) * β < ‖f z - c₀‖ₑ)
    (hle : ⨍⁻ z in ball y (2 ^ k * r), ‖f z - c₀‖ₑ ∂μ ≤ β)
    (hIH : μ {z ∈ ball y (2 ^ k * r) |
      (N : ℝ≥0∞) * β < ‖f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ‖ₑ} ≤
        C * μ (ball y (2 ^ k * r))) :
    μ (E' ∩ ball y (2 ^ k * r)) ≤ C * (D : ℝ≥0∞) ^ k * μ (ball y r) := by
  rcases eq_or_ne (μ (ball y (2 ^ k * r))) 0 with h0 | hpos
  · exact (measure_mono inter_subset_right).trans (by simp [h0])
  rcases eq_or_ne β ∞ with rfl | hβ
  · have hE'empty : E' = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ by
      have h := hE' z hz
      rw [ENNReal.mul_top (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N))] at h
      exact not_top_lt h
    simp [hE'empty]
  have hdrift : ‖(⨍ w in ball y (2 ^ k * r), f w ∂μ) - c₀‖ₑ ≤ β :=
    (enorm_setAverage_sub_le_setLAverage hf.restrict hpos
      (hD.measure_ball_ne_top _ _) c₀).trans hle
  have hsub : E' ∩ ball y (2 ^ k * r) ⊆
      {z ∈ ball y (2 ^ k * r) |
        (N : ℝ≥0∞) * β < ‖f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ‖ₑ} := by
    rintro z ⟨hzE', hzB⟩
    have htri : ‖f z - c₀‖ₑ ≤ ‖f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ‖ₑ +
        ‖(⨍ w in ball y (2 ^ k * r), f w ∂μ) - c₀‖ₑ := by
      simpa [sub_add_sub_cancel] using
        eNorm_add_le (f z - ⨍ w in ball y (2 ^ k * r), f w ∂μ)
          ((⨍ w in ball y (2 ^ k * r), f w ∂μ) - c₀)
    refine ⟨hzB, (ENNReal.add_lt_add_iff_right hβ).1 (lt_of_lt_of_le ?_
      (htri.trans (add_le_add_right hdrift _)))⟩
    convert hE' z hzE' using 1; simp [add_mul]
  calc μ (E' ∩ ball y (2 ^ k * r)) ≤ C * μ (ball y (2 ^ k * r)) :=
        (measure_mono hsub).trans hIH
    _ ≤ C * ((D : ℝ≥0∞) ^ k * μ (ball y r)) := by
        gcongr
        exact hD.measure_ball_two_pow_mul_le y r k
    _ = C * (D : ℝ≥0∞) ^ k * μ (ball y r) := by ring

end TauCeti
