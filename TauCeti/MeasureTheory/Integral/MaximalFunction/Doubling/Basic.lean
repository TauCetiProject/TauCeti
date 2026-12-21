/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# The maximal function for doubling measures: pointwise comparison and weak type `(1, 1)`

Let `μ` be a doubling measure with constant `D` on a pseudometric space (`TauCeti.IsDoubling`). The
uncentred maximal function `M_u f` (`TauCeti.uncenteredMaximalFunction`) and the centred one `M_c f`
(`TauCeti.maximalFunction`) are comparable at every point,

`M_c f ≤ M_u f ≤ D² M_c f`,

where the first inequality holds for every measure
(`TauCeti.maximalFunction_le_uncenteredMaximalFunction`). For `D = 0` every ball is null and
`M_u f = 0`. If open sets are measurable, `M_u` is of weak type `(1, 1)`:

`t μ({M_u f > t}) ≤ D² ‖f‖₁`

for every `t` and every `f`. No finiteness, positivity or separability of `μ` is assumed, and `f`
need not be measurable.

## Main results

* `TauCeti.uncenteredMaximalFunction_le_mul_maximalFunction`: the comparison `M_u f ≤ D² M_c f`.
* `TauCeti.uncenteredMaximalFunction_eq_zero_of_isDoubling_zero`: `M_u f = 0` if `D = 0`.
* `TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`: the weak type `(1, 1)` bound.
* `TauCeti.ae_enorm_le_maximalFunction_of_isDoubling` and
  `TauCeti.ae_enorm_le_uncenteredMaximalFunction_of_isDoubling`: on a space of homogeneous type
  (Borel, locally finite, open-positive doubling measure), `‖f‖ₑ ≤ M_c f ≤ M_u f` almost
  everywhere for any function with a.e. measurable `‖f‖ₑ`.

## Proof of the weak type bound

The proof follows the covering argument for spaces of homogeneous type. A ball `B` on which the
average of `‖f‖ₑ` exceeds `t` has `0 < μ(B) < ∞` and `t μ(B) ≤ ∫_B ‖f‖ₑ`. Among those of radius at
most `R`, Vitali's lemma with enlargement factor `3 / 2` selects a disjoint subfamily such that
each ball of the family lies in `4B'` for a selected ball `B'`. The selected balls have total
measure at most `t⁻¹ ‖f‖₁`, so there are countably many, and
`μ(4B') ≤ D² μ(B')`. Letting `R → ∞` gives the bound.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III, Théorème 2.1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {μ : Measure X}
  {D : ℝ≥0} {f : X → F} {t : ℝ≥0∞}

/-- **Centred and uncentred maximal functions** for a doubling measure:
`M_u f ≤ D² M_c f`, with `M_c` the centred maximal function `TauCeti.maximalFunction`. A ball
`B(y, r)` containing `x` lies in `B(x, 2r)`, which lies in `B(y, 4r)`, of measure at most
`D² μ(B(y, r))`. -/
theorem uncenteredMaximalFunction_le_mul_maximalFunction (hD : IsDoubling μ D)
    (f : X → F) (x : X) :
    uncenteredMaximalFunction μ f x ≤ D ^ 2 * maximalFunction μ f x := by
  refine uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  rw [mem_ball] at hx
  have hsub : ball y r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x, dist_comm y x]
  have hsub' : ball x (2 * r) ⊆ ball y (2 ^ 2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z x y]
  have hμ : μ (ball x (2 * r)) ≤ D ^ 2 * μ (ball y r) :=
    (measure_mono hsub').trans (hD.measure_ball_two_pow_mul_le y r 2)
  refine le_trans ?_ (mul_le_mul_right (setLAverage_le_maximalFunction μ f x
    (mul_pos two_pos hr)) _)
  rcases eq_or_ne (μ (ball y r)) ∞ with hmy | hmy
  · rw [setLAverage_eq, hmy, ENNReal.div_top]
    exact zero_le
  have hmx : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hmy) hμ
  simpa only [ENNReal.rpow_one] using
    rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun z ↦ ‖f z‖ₑ) zero_le_one hsub hmx hμ

/-- For a doubling measure with constant `0` every ball is null, so the maximal function
vanishes. -/
theorem uncenteredMaximalFunction_eq_zero_of_isDoubling_zero (hD : IsDoubling μ 0)
    (f : X → F) : uncenteredMaximalFunction μ f = 0 := by
  funext x
  exact le_antisymm (by simpa using uncenteredMaximalFunction_le_mul_maximalFunction hD f x)
    zero_le

/-- Vitali selection: among the balls of radius at most `R` on which the average of `‖f‖ₑ`
exceeds `t`, a disjoint subfamily whose quadruples cover all of them. -/
private lemma exists_disjoint_subfamily_ball_four_mul (f : X → F) (t : ℝ≥0∞) (R : ℝ) :
    ∃ u : Set (X × ℝ), (∀ b ∈ u, t < ⨍⁻ z in ball b.1 b.2, ‖f z‖ₑ ∂μ) ∧
      u.PairwiseDisjoint (fun p ↦ ball p.1 p.2) ∧
      {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ⊆
        ⋃ b ∈ u, ball b.1 (4 * b.2) := by
  set B : X × ℝ → Set X := fun p ↦ ball p.1 p.2
  set T : Set (X × ℝ) := {p | p.2 ≤ R ∧ t < ⨍⁻ z in B p, ‖f z‖ₑ ∂μ}
  have hne (p : X × ℝ) (hp : p ∈ T) : (B p).Nonempty :=
    nonempty_of_measure_ne_zero (measure_pos_of_lt_setLAverage hp.2).ne'
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B T
    (fun p ↦ p.2) (3 / 2) (by norm_num) (fun p hp ↦ (nonempty_ball.1 (hne p hp)).le) R
    (fun p hp ↦ hp.1) hne
  refine ⟨u, fun b hb ↦ (huT hb).2, hdisj, ?_⟩
  -- every ball of the family lies in the quadruple of a selected ball
  rintro x ⟨y, r, hr, hx, ht⟩
  obtain ⟨b, hb, ⟨w, hw₁, hw₂⟩, hδ⟩ := hcov (y, r) ⟨hr, ht⟩
  refine mem_biUnion hb (mem_ball.2 ?_)
  simp only [B, mem_ball] at hx hw₁ hw₂ hδ
  linarith [dist_triangle4 x y w b.1, dist_comm y w]

/-- The weak type `(1, 1)` bound for the balls of radius at most `R`. -/
private lemma mul_measure_le_of_radius_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    (f : X → F) (t : ℝ≥0∞) (R : ℝ) :
    t * μ {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} ≤
      D ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  set B : X × ℝ → Set X := fun p ↦ ball p.1 p.2
  obtain ⟨u, hu, hdisj, hsub⟩ := exists_disjoint_subfamily_ball_four_mul (μ := μ) f t R
  have hT (b : u) : t * μ (B b) ≤ ∫⁻ z in B b, ‖f z‖ₑ ∂μ ∧ 0 < μ (B b) :=
    ⟨mul_measure_le_setLIntegral_of_le_setLAverage (hu b b.property).le,
      measure_pos_of_lt_setLAverage (hu b b.property)⟩
  -- the selected balls have total measure at most `t⁻¹ ‖f‖₁`
  have hsum : t * ∑' b : u, μ (B b) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun s ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ b ∈ s, t * μ (B b) ≤ ∑ b ∈ s, ∫⁻ x in B b, ‖f x‖ₑ ∂μ :=
          Finset.sum_le_sum fun b _ ↦ (hT b).1
      _ = ∫⁻ x in ⋃ b ∈ s, B b, ‖f x‖ₑ ∂μ :=
          (lintegral_biUnion_finset (t := fun b : u ↦ B b) (fun b _ c _ hbc ↦
            hdisj b.property c.property (Subtype.coe_injective.ne hbc))
            (fun _ _ ↦ measurableSet_ball) _).symm
      _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ∂μ) ∞ with hI | hI
  · rcases eq_or_ne D 0 with rfl | hD0
    · -- for `D = 0` every ball is null, so no average exceeds `t`
      convert (zero_le : (0 : ℝ≥0∞) ≤ _)
      refine mul_eq_zero_of_right _ (measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := μ)))
      obtain ⟨y, r, -, -, hlt⟩ := hx
      have h2 := hD.measure_ball_two_mul_le y (r / 2)
      rw [mul_div_cancel₀ r two_ne_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at h2
      exact ((measure_pos_of_lt_setLAverage hlt).ne' h2).elim
    · rw [hI, ENNReal.mul_top (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hD0))]
      exact le_top
  have hfin : ∑' b : u, μ (B b) ≠ ∞ := fun h ↦ hI (top_unique (hsum.trans' (by
    rw [h, ENNReal.mul_top ht0])))
  have hu : u.Countable := by
    have hc := Summable.countable_support_ennreal hfin
    rw [Function.support_eq_univ fun b : u ↦ (hT b).2.ne'] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  calc t * μ {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ}
      ≤ t * ∑' b : u, μ (ball (b : X × ℝ).1 (2 ^ 2 * (b : X × ℝ).2)) := by
        gcongr
        refine (measure_mono hsub).trans ((measure_biUnion_le μ hu _).trans_eq ?_)
        norm_num
    _ ≤ t * ∑' b : u, D ^ 2 * μ (B b) := by
        gcongr with b
        exact_mod_cast hD.measure_ball_two_pow_mul_le _ _ 2
    _ = D ^ 2 * (t * ∑' b : u, μ (B b)) := by rw [ENNReal.tsum_mul_left]; ring
    _ ≤ D ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by gcongr

/-- **The weak type `(1, 1)` bound of the uncentred maximal function.** For a doubling measure `μ`
with constant `D` on a pseudometric space, every function `f` and every `t`,
`t μ({M_u f > t}) ≤ D² ∫ ‖f‖`. -/
theorem mul_meas_lt_uncenteredMaximalFunction_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ D ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hU : {x | t < uncenteredMaximalFunction μ f x} =
      ⋃ n : ℕ, {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, r, hx, ht⟩ := lt_uncenteredMaximalFunction_iff.1 hx
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, y, r, hn, hx, ht⟩
    · obtain ⟨-, y, r, -, hx, ht⟩ := mem_iUnion.1 hx
      exact lt_uncenteredMaximalFunction_iff.2 ⟨y, r, hx, ht⟩
  have hmono : Monotone fun n : ℕ ↦
      {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} :=
    fun m n hmn x ⟨y, r, hr, hx, ht⟩ ↦ ⟨y, r, hr.trans (by exact_mod_cast hmn), hx, ht⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ mul_measure_le_of_radius_le hD f t n

/-- **The centred maximal function dominates the function on a space of homogeneous type:**
`‖f x‖ₑ ≤ M_c f x` for almost every `x`, by Lebesgue's differentiation theorem applied to the
truncations `min ‖f‖ₑ k`. No integrability of `f` is needed. -/
theorem ae_enorm_le_maximalFunction_of_isDoubling [BorelSpace X] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ maximalFunction μ f x := by
  have : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_isDoubling hD
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have htrunc (k : ℕ) : ∀ᵐ x ∂μ, min ‖f x‖ₑ k ≤ maximalFunction μ f x := by
    have := μ.isLocallyFiniteMeasure_smul (ENNReal.natCast_ne_top k)
    have : IsLocallyFiniteMeasure (μ.withDensity fun y ↦ min ‖f y‖ₑ k) :=
      Measure.isLocallyFiniteMeasure_of_le
        ((withDensity_mono (.of_forall fun _ ↦ min_le_right _ _)).trans (withDensity_const _).le)
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_ball μ
      (f := fun y ↦ min ‖f y‖ₑ k) (hf.min aemeasurable_const)] with x hx
    refine le_of_tendsto hx (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
    exact (setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_left _ _)).trans
      (setLAverage_le_maximalFunction μ f x hr)
  filter_upwards [ae_all_iff.2 htrunc] with x hx
  by_contra! hlt
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hlt.ne_top
  exact (lt_min hlt hk).not_ge (hx k)

/-- **The uncentred maximal function dominates the function on a space of homogeneous type:**
`‖f x‖ₑ ≤ M_u f x` for almost every `x`. -/
theorem ae_enorm_le_uncenteredMaximalFunction_of_isDoubling [BorelSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ uncenteredMaximalFunction μ f x := by
  filter_upwards [ae_enorm_le_maximalFunction_of_isDoubling hD hf] with x hx
  exact hx.trans (maximalFunction_le_uncenteredMaximalFunction μ f x)

end TauCeti
