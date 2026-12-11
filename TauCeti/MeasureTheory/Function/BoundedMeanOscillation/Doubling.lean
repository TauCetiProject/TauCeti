/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# The VMO modulus at comparable radii

On a finite-dimensional real normed space with an additive Haar measure, the VMO modulus
`η_f(r) = sup_{B = B(c, s), s ≤ r} ⨍_B ‖f - f_B‖` of `TauCeti.vmoModulus` is comparable at
comparable radii: for every `k ≥ 0` there is a constant `C`, depending only on `k`, the space and
the measure, with

`η_f(k r) ≤ C η_f(r)`

for every almost everywhere strongly measurable `f` and every `r`
(`TauCeti.exists_vmoModulus_mul_le_mul`). Hence estimates stated
through the modulus at a fixed multiple of the radius, such as the small-radius commutator
estimate, can be stated through `η_f(r)` itself.

The basic comparison is `TauCeti.enorm_setAverage_ball_sub_setAverage_ball_le_of_subset`: if
`B(x, R) ⊆ B(c, ρ)` with `ρ ≤ k R`, the averages of `f` over the two balls differ by at most
`kⁿ η_f(ρ)`, in dimension `n`.

The proof covers a ball `B(c, 2 ρ)` by a bounded number of balls `B(cᵢ, ρ)` with centres in
the closed ball of radius `2 ρ` about `c`: the number is that of a cover of the closed ball of
radius `2` about `0` by unit balls, which is finite by compactness, and translation and dilation
carry such a cover to every ball. The averages of `f`
over two balls of radius `ρ` whose centres are at distance at most `ρ` both lie within
`2ⁿ η_f(ρ)` of the average over the ball of radius `ρ / 2` about the midpoint of the centres, so
the average over each `B(cᵢ, ρ)` lies within `4 · 2ⁿ η_f(ρ)` of the average over `B(c, ρ)`.
Comparing `f` with this last average on each `B(cᵢ, ρ)` then bounds the mean oscillation of `f`
on `B(c, 2 ρ)` by a multiple of `η_f(ρ)`, and iterating the doubling gives every factor `k`.

## References

* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Section 3.1.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Averages over nested balls of comparable radii.** If `B(x, R) ⊆ B(c, ρ)` with `ρ ≤ k R`,
the averages of `f` over the two balls differ by at most `kⁿ η_f(ρ)`, in dimension `n`. -/
theorem enorm_setAverage_ball_sub_setAverage_ball_le_of_subset (hf : AEStronglyMeasurable f μ)
    {c x : E} {ρ R k : ℝ} (hR : 0 < R) (hsub : ball x R ⊆ ball c ρ) (hρ : ρ ≤ k * R) :
    ‖(⨍ y in ball c ρ, f y ∂μ) - ⨍ y in ball x R, f y ∂μ‖ₑ ≤
      ENNReal.ofReal k ^ finrank ℝ E * vmoModulus f μ ρ := by
  have hk : 0 < k := by
    have := pos_of_mem_ball (hsub (mem_ball_self hR))
    nlinarith
  rw [eNorm_sub_rev]
  refine (enorm_setAverage_sub_le_of_subset hsub (measure_ball_pos μ x hR).ne'
    measure_ball_lt_top.ne hf.restrict _).trans ?_
  have hmeas : μ (ball c ρ) ≤ ENNReal.ofReal k ^ finrank ℝ E * μ (ball x R) := by
    calc μ (ball c ρ) ≤ μ (ball x (k * R)) := by
          rw [μ.addHaar_ball_center c, μ.addHaar_ball_center x]
          exact measure_mono (ball_subset_ball hρ)
      _ = ENNReal.ofReal k ^ finrank ℝ E * μ (ball x R) := by
          rw [μ.addHaar_ball_mul_of_pos x hk, ← μ.addHaar_ball_center x, ENNReal.ofReal_pow hk.le]
  exact mul_le_mul' (ENNReal.div_le_of_le_mul hmeas)
    (setLAverage_enorm_sub_setAverage_le_vmoModulus f μ c le_rfl)

/-- The averages of `f` over two balls of radius `r` whose centres are at distance at most `r`
differ by at most `2 · 2ⁿ η_f(r)`: both lie within `2ⁿ η_f(r)` of the average over the ball of
radius `r / 2` about the midpoint of the centres, which lies in both. -/
private theorem enorm_setAverage_ball_sub_setAverage_ball_le_of_dist_le
    (hf : AEStronglyMeasurable f μ) {y z : E} {r : ℝ} (hr : 0 < r) (hyz : dist y z ≤ r) :
    ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ ≤
      2 * 2 ^ finrank ℝ E * vmoModulus f μ r := by
  set m := midpoint ℝ y z
  -- The average over the ball of radius `r / 2` about `m` is within `2ⁿ η_f(r)` of the average
  -- over each ball of radius `r` about a point within `r / 2` of `m`.
  have hside (w : E) (hw : dist m w ≤ r / 2) :
      ‖(⨍ x in ball w r, f x ∂μ) - ⨍ x in ball m (r / 2), f x ∂μ‖ₑ ≤
        2 ^ finrank ℝ E * vmoModulus f μ r :=
    (enorm_setAverage_ball_sub_setAverage_ball_le_of_subset hf (half_pos hr)
      (ball_subset_ball' (by linarith)) (by linarith : r ≤ 2 * (r / 2))).trans_eq
      (by rw [ENNReal.ofReal_ofNat])
  have hmy : dist m y ≤ r / 2 := by
    rw [dist_midpoint_left, Real.norm_two]
    linarith
  have hmz : dist m z ≤ r / 2 := by
    rw [dist_midpoint_right, Real.norm_two]
    linarith
  calc ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ
      ≤ ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball m (r / 2), f x ∂μ‖ₑ +
          ‖(⨍ x in ball m (r / 2), f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ :=
        eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ ≤ 2 ^ finrank ℝ E * vmoModulus f μ r + 2 ^ finrank ℝ E * vmoModulus f μ r := by
        rw [eNorm_sub_rev (⨍ x in ball m (r / 2), f x ∂μ)]
        exact add_le_add (hside y hmy) (hside z hmz)
    _ = 2 * 2 ^ finrank ℝ E * vmoModulus f μ r := by ring

/-- The averages of `f` over two balls of radius `r` whose centres are at distance at most `2 r`
differ by at most `4 · 2ⁿ η_f(r)`, through the ball of radius `r` about the midpoint. -/
private theorem enorm_setAverage_ball_sub_setAverage_ball_le_of_dist_le_two_mul
    (hf : AEStronglyMeasurable f μ) {y z : E} {r : ℝ} (hr : 0 < r) (hyz : dist y z ≤ 2 * r) :
    ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ ≤
      4 * 2 ^ finrank ℝ E * vmoModulus f μ r := by
  set m := midpoint ℝ y z
  have hym : dist y m ≤ r := by
    rw [dist_left_midpoint, Real.norm_two]
    linarith
  have hmz : dist m z ≤ r := by
    rw [dist_midpoint_right, Real.norm_two]
    linarith
  calc ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ
      ≤ ‖(⨍ x in ball y r, f x ∂μ) - ⨍ x in ball m r, f x ∂μ‖ₑ +
          ‖(⨍ x in ball m r, f x ∂μ) - ⨍ x in ball z r, f x ∂μ‖ₑ :=
        eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ ≤ 2 * 2 ^ finrank ℝ E * vmoModulus f μ r + 2 * 2 ^ finrank ℝ E * vmoModulus f μ r :=
        add_le_add (enorm_setAverage_ball_sub_setAverage_ball_le_of_dist_le hf hr hym)
          (enorm_setAverage_ball_sub_setAverage_ball_le_of_dist_le hf hr hmz)
    _ = 4 * 2 ^ finrank ℝ E * vmoModulus f μ r := by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- If the unit balls about the points of `t` cover `closedBall 0 2`, then the balls
`B(c + ρ s, ρ)`, `s ∈ t`, cover `B(c, 2 ρ)`. -/
private theorem ball_two_mul_subset_iUnion_ball {t : Finset E}
    (hcover : closedBall (0 : E) 2 ⊆ ⋃ s ∈ t, ball s 1) (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ball c (2 * ρ) ⊆ ⋃ s ∈ t, ball (c + ρ • s) ρ := fun p hp => by
  have hq : ρ⁻¹ • (p - c) ∈ closedBall (0 : E) 2 := by
    have hpc : ‖p - c‖ < 2 * ρ := by simpa [dist_eq_norm] using hp
    simp [norm_smul, abs_of_pos hρ, inv_mul_le_iff₀ hρ]
    linarith
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 (hcover hq)
  refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
  rw [mem_ball, dist_eq_norm] at hqs ⊢
  have : p - (c + ρ • s) = ρ • (ρ⁻¹ • (p - c) - s) := by
    rw [smul_sub, smul_inv_smul₀ hρ.ne']
    abel
  simpa [this, norm_smul, abs_of_pos hρ] using mul_lt_of_lt_one_right hρ hqs

/-- On a ball of radius `ρ` whose centre is within `2 ρ` of `c`, the mean distance of `f` from its
average over `B(c, ρ)` is at most `(1 + 4 · 2ⁿ) η_f(ρ)`. -/
private theorem setLIntegral_enorm_sub_setAverage_ball_le (hf : AEStronglyMeasurable f μ)
    {c d : E} {ρ : ℝ} (hρ : 0 < ρ) (hdc : dist d c ≤ 2 * ρ) :
    ∫⁻ x in ball d ρ, ‖f x - ⨍ y in ball c ρ, f y ∂μ‖ₑ ∂μ ≤
      μ (ball c ρ) * ((1 + 4 * 2 ^ finrank ℝ E) * vmoModulus f μ ρ) := by
  set D := ball d ρ
  set a := ⨍ y in ball c ρ, f y ∂μ
  calc ∫⁻ x in D, ‖f x - a‖ₑ ∂μ
      ≤ ∫⁻ x in D, (‖f x - ⨍ y in D, f y ∂μ‖ₑ + ‖(⨍ y in D, f y ∂μ) - a‖ₑ) ∂μ :=
        lintegral_mono fun x => eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
    _ = μ D * ⨍⁻ x in D, ‖f x - ⨍ y in D, f y ∂μ‖ₑ ∂μ + μ D * ‖(⨍ y in D, f y ∂μ) - a‖ₑ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          measure_mul_setLAverage _ measure_ball_lt_top.ne, mul_comm]
    _ ≤ μ D * vmoModulus f μ ρ + μ D * (4 * 2 ^ finrank ℝ E * vmoModulus f μ ρ) := by
        gcongr
        · exact setLAverage_enorm_sub_setAverage_le_vmoModulus f μ _ le_rfl
        · exact enorm_setAverage_ball_sub_setAverage_ball_le_of_dist_le_two_mul hf hρ hdc
    _ = μ (ball c ρ) * ((1 + 4 * 2 ^ finrank ℝ E) * vmoModulus f μ ρ) := by
        rw [μ.addHaar_ball_center d, ← μ.addHaar_ball_center c]
        ring

/-- **The mean oscillation on a ball through the modulus at half its radius.** If the unit balls
about the points of a finite set `t ⊆ closedBall 0 2` cover `closedBall 0 2`, then the mean
oscillation of `f` on every ball `B(c, 2 ρ)` is at most `2 #t (1 + 4 · 2ⁿ) η_f(ρ)`. -/
private theorem setLAverage_enorm_sub_setAverage_ball_two_mul_le (hf : AEStronglyMeasurable f μ)
    {t : Finset E} (ht : ∀ s ∈ t, ‖s‖ ≤ 2) (hcover : closedBall (0 : E) 2 ⊆ ⋃ s ∈ t, ball s 1)
    (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍⁻ x in ball c (2 * ρ), ‖f x - ⨍ y in ball c (2 * ρ), f y ∂μ‖ₑ ∂μ ≤
      2 * t.card * (1 + 4 * 2 ^ finrank ℝ E) * vmoModulus f μ ρ := by
  set B := ball c (2 * ρ)
  set a := ⨍ y in ball c ρ, f y ∂μ
  set K : ℝ≥0∞ := 1 + 4 * 2 ^ finrank ℝ E
  have hcB : μ (ball c ρ) ≤ μ B := measure_mono (ball_subset_ball (by linarith))
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in B, ‖f x - ⨍ y in B, f y ∂μ‖ₑ ∂μ
      ≤ 2 * ∫⁻ x in B, ‖f x - a‖ₑ ∂μ :=
        setLIntegral_enorm_sub_setAverage_le_two_mul measure_ball_lt_top.ne hf.restrict a
    _ ≤ 2 * ∫⁻ x in ⋃ s ∈ t, ball (c + ρ • s) ρ, ‖f x - a‖ₑ ∂μ := by
        gcongr
        exact ball_two_mul_subset_iUnion_ball hcover c hρ
    _ ≤ 2 * ∑ s ∈ t, ∫⁻ x in ball (c + ρ • s) ρ, ‖f x - a‖ₑ ∂μ := by
        gcongr
        rw [← Finset.set_biUnion_coe, ← Finset.tsum_subtype]
        exact (lintegral_mono' (Measure.restrict_biUnion_le t.countable_toSet) le_rfl).trans_eq
          (lintegral_sum_measure _ _)
    _ ≤ 2 * ∑ _s ∈ t, μ B * (K * vmoModulus f μ ρ) := by
        gcongr with s hs
        refine (setLIntegral_enorm_sub_setAverage_ball_le hf hρ ?_).trans (by gcongr)
        simp [dist_eq_norm, norm_smul, abs_of_pos hρ]
        nlinarith [ht s hs]
    _ = 2 * t.card * K * vmoModulus f μ ρ * μ B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **The VMO modulus at twice the radius.** There is a constant `C` with `η_f(2 r) ≤ C η_f(r)`
for every almost everywhere strongly measurable `f` and every `r`. -/
private theorem exists_vmoModulus_two_mul_le_mul :
    ∃ C : ℝ≥0, ∀ f : E → F, AEStronglyMeasurable f μ → ∀ r : ℝ,
      vmoModulus f μ (2 * r) ≤ C * vmoModulus f μ r := by
  obtain ⟨t, hts, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : E) 2) one_pos
  set C' : ℝ≥0 := 2 * htfin.toFinset.card * (1 + 4 * 2 ^ finrank ℝ E)
  refine ⟨max 1 C', fun f hf r => vmoModulus_le fun c s hs => ?_⟩
  rcases le_or_gt s r with hsr | hrs
  · exact (setLAverage_enorm_sub_setAverage_le_vmoModulus f μ c hsr).trans
      (le_mul_of_one_le_left' (by exact_mod_cast le_max_left 1 C'))
  have hs0 : 0 < s / 2 := by linarith
  rw [show s = 2 * (s / 2) by ring]
  refine (setLAverage_enorm_sub_setAverage_ball_two_mul_le hf (t := htfin.toFinset)
    (fun s hs => mem_closedBall_zero_iff.1 (hts (htfin.mem_toFinset.1 hs)))
    (by simpa using hcover) c hs0).trans ?_
  calc 2 * (htfin.toFinset.card : ℝ≥0∞) * (1 + 4 * 2 ^ finrank ℝ E) * vmoModulus f μ (s / 2)
      = C' * vmoModulus f μ (s / 2) := by simp [C']
    _ ≤ max 1 C' * vmoModulus f μ r := by
        gcongr
        · exact_mod_cast le_max_right 1 C'
        · exact monotone_vmoModulus f μ (by linarith)

/-- **The VMO modulus at comparable radii.** On a finite-dimensional real normed space with an
additive Haar measure, for every `k ≥ 0` there is a constant `C` with

`η_f(k r) ≤ C η_f(r)`

for every almost everywhere strongly measurable `f` and every `r`, where `η_f` is the VMO modulus
of `f`. -/
theorem exists_vmoModulus_mul_le_mul {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ≥0, ∀ f : E → F, AEStronglyMeasurable f μ → ∀ r : ℝ,
      vmoModulus f μ (k * r) ≤ C * vmoModulus f μ r := by
  obtain ⟨C, hC⟩ := exists_vmoModulus_two_mul_le_mul (μ := μ) (F := F)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt k one_lt_two
  refine ⟨C ^ m, fun f hf r => ?_⟩
  -- Doubling `m` times: `η_f(2ᵐ r) ≤ Cᵐ η_f(r)`.
  have hpow (j : ℕ) : vmoModulus f μ (2 ^ j * r) ≤ (C ^ j : ℝ≥0) * vmoModulus f μ r := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc vmoModulus f μ (2 ^ (j + 1) * r) = vmoModulus f μ (2 * (2 ^ j * r)) := by ring_nf
        _ ≤ C * vmoModulus f μ (2 ^ j * r) := hC f hf _
        _ ≤ C * ((C ^ j : ℝ≥0) * vmoModulus f μ r) := by gcongr
        _ = (C ^ (j + 1) : ℝ≥0) * vmoModulus f μ r := by push_cast; ring
  rcases le_or_gt 0 r with hr | hr
  · exact (monotone_vmoModulus f μ (by gcongr)).trans (hpow m)
  · rw [vmoModulus_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk hr.le)]
    exact zero_le

end TauCeti
