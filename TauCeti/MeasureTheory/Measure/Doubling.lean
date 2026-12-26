/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Doubling
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Doubling measures

A measure `μ` on a pseudometric space is **doubling** with constant `D` (`TauCeti.IsDoubling`) if
`μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open ball. Together with local finiteness and positivity on
open sets, this is the defining property of a space of homogeneous type.

## Main results

* `TauCeti.IsDoubling.measure_ball_two_pow_mul_le`: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`.
* `TauCeti.IsDoubling.sigmaFinite_of_measure_ball_ne_top`: a doubling measure that is finite on one
  ball of positive radius is σ-finite.
* `TauCeti.IsDoubling.measure_ball_le_mul_div_rpow_logb_mul`: the growth bound
  `μ(B(x, R)) ≤ D (R / r) ^ (log₂ D) μ(B(x, r))` for `0 < r ≤ R`.
* `TauCeti.IsDoubling.measure_ball_le_sq_mul_div_rpow_logb_mul_of_mem_closedBall`: the growth bound
  `μ(B(x, R)) ≤ D² (R / r) ^ (log₂ D) μ(B(y, r))` for `0 < r ≤ R` and
  `dist y x ≤ R`.
* `TauCeti.IsDoubling.isOpenPosMeasure`: a nonzero doubling measure is positive on nonempty open
  sets.
* `TauCeti.IsDoubling.isLocallyFiniteMeasure_of_measure_ball_ne_top`: a doubling measure that is
  finite on one ball of positive radius is locally finite.
* `TauCeti.IsDoubling.measure_ball_ne_top`: a locally finite doubling measure is finite on balls.
* `TauCeti.IsDoubling.encard_le_of_ball_subset_of_subset_ball`: **packing bound**. If `μ` is
  doubling, locally finite and positive on nonempty open sets, the sets `E i`, `i ∈ S`, are
  measurable, pairwise disjoint and contained in `ball x A`, and each contains `ball (f i) ρ` for a
  point `f i` of `closedBall x R`, where `0 < ρ ≤ A + R`, then `S` has at most
  `D ((A + R) / ρ) ^ (log₂ D)` elements.
* `TauCeti.IsDoubling.encard_le_of_le_dist_of_subset_closedBall`: **metric doubling**. If open sets
  are measurable and `μ` is doubling, locally finite and positive on nonempty open sets, then points
  of `closedBall x R` at mutual distance at least `r > 0` are at most `D (1 + 4 R / r) ^ (log₂ D)`
  in number.
* `TauCeti.IsDoubling.finite_of_le_dist_of_subset_closedBall`: under the same hypotheses, there are
  finitely many such points.
* `TauCeti.isUnifLocDoublingMeasure_of_isDoubling`: a doubling measure is uniformly locally
  doubling in Mathlib's sense (`IsUnifLocDoublingMeasure`).
* `TauCeti.IsDoubling.one_le`: a nonzero locally finite doubling measure has `1 ≤ D`.
* `TauCeti.secondCountableTopology_of_isDoubling`: a space of homogeneous type is second
  countable, by `TauCeti.secondCountableTopology_of_measure_ball_ne_top`.
* `TauCeti.measure_univ_lt_top_iff_isBounded`: on a space of homogeneous type, `μ(X) < ∞` exactly
  when `X` is bounded. If `X` is unbounded, a point `y` far from `x` has a ball `B(y, d(x, y)/2)`
  outside `B(x, R)` whose measure is at least `D⁻² μ(B(x, 1))`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.

The statement of the metric doubling bound for an indexed family follows
`TauCeti.encard_le_of_le_dist_of_subset_closedBall` in `Analysis/Normed/Module/CoveringNumber.lean`,
the volumetric bound in finite-dimensional normed spaces.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- A measure `μ` is **doubling** with constant `D` if `μ(B(x, 2r)) ≤ D μ(B(x, r))` for every open
ball `B(x, r)`. -/
def IsDoubling (μ : Measure X) (D : ℝ≥0) : Prop :=
  ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- The defining property of `TauCeti.IsDoubling`. -/
theorem isDoubling_iff :
    IsDoubling μ D ↔ ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  Iff.rfl

namespace IsDoubling

/-- The doubling inequality `μ(B(x, 2r)) ≤ D μ(B(x, r))`. -/
theorem measure_ball_two_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x (2 * r)) ≤ D * μ (ball x r) :=
  hD x r

/-- A doubling measure is doubling with every larger constant. -/
theorem mono (hD : IsDoubling μ D) {D' : ℝ≥0} (h : D ≤ D') : IsDoubling μ D' := fun x r ↦
  (hD x r).trans (by gcongr)

/-- Iterated doubling: `μ(B(x, 2ᵏ r)) ≤ Dᵏ μ(B(x, r))`. -/
theorem measure_ball_two_pow_mul_le (hD : IsDoubling μ D) (x : X) (r : ℝ) (k : ℕ) :
    μ (ball x (2 ^ k * r)) ≤ D ^ k * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x (2 ^ (k + 1) * r)) = μ (ball x (2 * (2 ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ D * μ (ball x (2 ^ k * r)) := hD x _
      _ ≤ D * (D ^ k * μ (ball x r)) := by gcongr
      _ = D ^ (k + 1) * μ (ball x r) := by rw [pow_succ']; ring

/-- A nonzero doubling measure is positive on every nonempty open set. -/
theorem isOpenPosMeasure (hD : IsDoubling μ D) (hμ : μ ≠ 0) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 ↦ hμ (Measure.measure_univ_eq_zero.1 ?_)⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  refine measure_mono_null (fun y _ ↦ ?_) (measure_iUnion_null fun k : ℕ ↦ nonpos_iff_eq_zero.1 <|
    (hD.measure_ball_two_pow_mul_le x ε k).trans (by simp [measure_mono_null hεU h0]))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y x / ε) one_lt_two
  exact mem_iUnion.2 ⟨k, (div_lt_iff₀ hε).1 hk⟩

/-- A doubling measure that is finite on one ball of positive radius is locally finite. -/
theorem isLocallyFiniteMeasure_of_measure_ball_ne_top (hD : IsDoubling μ D) {x : X} {r : ℝ}
    (hr : 0 < r) (h : μ (ball x r) ≠ ∞) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y x / r) one_lt_two
  exact ⟨ball x (2 ^ k * r), isOpen_ball.mem_nhds ((div_lt_iff₀ hr).1 hk),
    (hD.measure_ball_two_pow_mul_le x r k).trans_lt (ENNReal.mul_lt_top (by simp) h.lt_top)⟩

/-- A doubling measure with constant `D < 1` assigns measure `0` or `∞` to every ball. -/
theorem measure_ball_eq_zero_or_top_of_lt_one (hD : IsDoubling μ D) (hD1 : D < 1) (x : X)
    (r : ℝ) : μ (ball x r) = 0 ∨ μ (ball x r) = ∞ := by
  rcases le_or_gt r 0 with hr | hr
  · exact Or.inl (by rw [ball_eq_empty.2 hr, measure_empty])
  refine or_iff_not_imp_right.2 fun hfin ↦ by_contra fun h0 ↦ ?_
  have hlt := ENNReal.mul_lt_mul_right h0 hfin (ENNReal.coe_lt_one_iff.2 hD1)
  rw [mul_one, mul_comm] at hlt
  exact hlt.not_ge ((measure_mono (ball_subset_ball (by linarith))).trans (hD x r))

/-- A doubling measure that is finite on one ball of positive radius is σ-finite. -/
theorem sigmaFinite_of_measure_ball_ne_top (hD : IsDoubling μ D) {x : X} {r : ℝ} (hr : 0 < r)
    (h : μ (ball x r) ≠ ∞) : SigmaFinite μ :=
  ⟨⟨{ set := fun n ↦ ball x (2 ^ n * r)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ (hD.measure_ball_two_pow_mul_le x r n).trans_lt
        (ENNReal.mul_lt_top (by simp) h.lt_top)
      spanning := iUnion_eq_univ_iff.2 fun y ↦
        (pow_unbounded_of_one_lt (dist y x / r) one_lt_two).imp fun _ h ↦ (div_lt_iff₀ hr).1 h }⟩⟩

/-- **Growth bound.** For a doubling measure with constant `D` and `0 < r ≤ R`,
`μ(B(x, R)) ≤ D (R / r) ^ (log₂ D) μ(B(x, r))`. No finiteness or positivity hypothesis on `μ`
and no lower bound on `D` is needed. -/
theorem measure_ball_le_mul_div_rpow_logb_mul (hD : IsDoubling μ D) (x : X) {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    μ (ball x R) ≤ ENNReal.ofReal (D * (R / r) ^ Real.logb 2 D) * μ (ball x r) := by
  rcases eq_or_ne D 0 with rfl | hD0
  · simpa [mul_div_cancel₀ R two_ne_zero] using hD x (R / 2)
  have hD0' : (0 : ℝ) < D := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)
  have hq : 1 ≤ R / r := (one_le_div hr).2 hR
  set k := ⌈Real.logb 2 (R / r)⌉₊
  have hRk : R ≤ 2 ^ k * r := by
    rw [← div_le_iff₀ hr, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    exact Nat.le_ceil _
  have hgrowth := (measure_mono (ball_subset_ball hRk)).trans (hD.measure_ball_two_pow_mul_le x r k)
  rcases le_or_gt 1 D with hD1 | hD1
  · -- `Dᵏ ≤ D ^ (log₂ (R / r) + 1) = D (R / r) ^ log₂ D`, using `q ^ log₂ D = D ^ log₂ q`.
    refine hgrowth.trans ?_
    gcongr ?_ * _
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, ← Real.rpow_natCast]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1)
      (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hq)).le).trans_eq ?_)
    rw [Real.rpow_add_one hD0'.ne', Real.rpow_logb_comm hD0' (by linarith)]
    ring
  rcases hD.measure_ball_eq_zero_or_top_of_lt_one hD1 x r with h0 | htop
  · exact hgrowth.trans (by simp [h0])
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top

/-- **Growth bound for balls with different centres.** For a doubling measure with constant `D`,
`0 < r ≤ R` and `dist y x ≤ R`, `μ(B(x, R)) ≤ D² (R / r) ^ (log₂ D) μ(B(y, r))`. -/
theorem measure_ball_le_sq_mul_div_rpow_logb_mul_of_mem_closedBall (hD : IsDoubling μ D)
    {x y : X} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (hy : y ∈ closedBall x R) :
    μ (ball x R) ≤ ENNReal.ofReal (D ^ 2 * (R / r) ^ Real.logb 2 D) * μ (ball y r) :=
  calc μ (ball x R) ≤ μ (ball y (2 * R)) :=
        measure_mono (ball_subset_ball' (by linarith [mem_closedBall'.1 hy]))
    _ ≤ D * (ENNReal.ofReal (D * (R / r) ^ Real.logb 2 D) * μ (ball y r)) :=
        (hD y R).trans (by gcongr; exact hD.measure_ball_le_mul_div_rpow_logb_mul y hr hR)
    _ = ENNReal.ofReal (D ^ 2 * (R / r) ^ Real.logb 2 D) * μ (ball y r) := by
        simp only [sq, mul_assoc, ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- A locally finite doubling measure is finite on every ball. -/
theorem measure_ball_ne_top [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (x : X) (r : ℝ) :
    μ (ball x r) ≠ ∞ := by
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  have hr : r ≤ 2 ^ k * ε := by rw [div_lt_iff₀ hε] at hk; exact hk.le
  refine ne_top_of_le_ne_top ?_ ((measure_mono (ball_subset_ball hr)).trans
    (hD.measure_ball_two_pow_mul_le x ε k))
  exact ENNReal.mul_ne_top (by simp) (measure_mono hεs |>.trans_lt hμs).ne

/-- **Packing bound.** Let `μ` be a locally finite measure that is positive on nonempty open sets
and doubling with constant `D`. If the sets `E i`, `i ∈ S`, are measurable, pairwise disjoint and
contained in `ball x A`, and each contains `ball (f i) ρ` for a point `f i` of `closedBall x R`,
where `0 < ρ ≤ A + R`, then `S` has at most `D ((A + R) / ρ) ^ (log₂ D)` elements. -/
theorem encard_le_of_ball_subset_of_subset_ball [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {I : Type*} {f : I → X} {E : I → Set X} {S : Set I} {x : X} {ρ A R : ℝ}
    (hρ : 0 < ρ) (hρA : ρ ≤ A + R) (hdisj : S.PairwiseDisjoint E)
    (hmeas : ∀ i ∈ S, MeasurableSet (E i)) (hsub : ∀ i ∈ S, ball (f i) ρ ⊆ E i)
    (hA : ∀ i ∈ S, E i ⊆ ball x A) (hball : ∀ i ∈ S, f i ∈ closedBall x R) :
    S.encard ≤ ENNReal.ofReal (D * ((A + R) / ρ) ^ Real.logb 2 D) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hA0 : 0 < A := pos_of_mem_ball (hA i₀ hi₀ (hsub i₀ hi₀ (mem_ball_self hρ)))
  set C := ENNReal.ofReal (D * ((A + R) / ρ) ^ Real.logb 2 D)
  -- By the growth bound at `f i`, each `E i` has at least the measure of `B(x, A)` over `C`.
  have hle (i : S) : μ (ball x A) ≤ C * μ (E i) :=
    calc μ (ball x A) ≤ μ (ball (f i) (A + R)) := measure_mono (ball_subset_ball'
          (by linarith [mem_closedBall'.1 (hball i i.property)]))
      _ ≤ C * μ (ball (f i) ρ) := hD.measure_ball_le_mul_div_rpow_logb_mul (f i) hρ hρA
      _ ≤ C * μ (E i) := by gcongr; exact hsub i i.property
  have key : S.encard * μ (ball x A) ≤ C * μ (ball x A) :=
    calc S.encard * μ (ball x A) = ∑' _ : S, μ (ball x A) := by
          rw [ENNReal.tsum_const, ENat.card_coe_set_eq]
      _ ≤ ∑' i : S, C * μ (E i) := tsum_le_tsum hle
      _ = C * ∑' i : S, μ (E i) := ENNReal.tsum_mul_left
      _ ≤ C * μ (ball x A) := by
          gcongr
          exact (tsum_meas_le_meas_iUnion_of_disjoint μ (fun i : S ↦ hmeas i i.property)
            fun i j hij ↦ hdisj i.property j.property (Subtype.coe_injective.ne hij)).trans
            (measure_mono (iUnion_subset fun i ↦ hA i i.property))
  exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ x hA0).ne'
    (hD.measure_ball_ne_top x _)).1 key

/-- **Metric doubling.** Let `μ` be a locally finite measure that is positive on nonempty open sets
and doubling with constant `D`, on a space whose open sets are measurable. If the points `f i`,
`i ∈ S`, lie in `closedBall x R` and are at mutual distance at least `r > 0`, then `S` has at most
`D (1 + 4 R / r) ^ (log₂ D)` elements. -/
theorem encard_le_of_le_dist_of_subset_closedBall [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {I : Type*} {f : I → X}
    {S : Set I} {x : X} {r R : ℝ} (hr : 0 < r) (hf : S.Pairwise fun i j ↦ r ≤ dist (f i) (f j))
    (hball : ∀ i ∈ S, f i ∈ closedBall x R) :
    S.encard ≤ ENNReal.ofReal (D * (1 + 4 * R / r) ^ Real.logb 2 D) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hR := nonneg_of_mem_closedBall (hball i₀ hi₀)
  -- The balls `B(f i, r / 2)` are disjoint and lie in `B(x, R + r / 2)`.
  have h := hD.encard_le_of_ball_subset_of_subset_ball (E := fun i ↦ ball (f i) (r / 2))
    (A := R + r / 2) (half_pos hr) (by linarith)
    (fun i hi j hj hij ↦ ball_disjoint_ball ((add_halves r).trans_le (hf hi hj hij)))
    (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ Subset.rfl)
    (fun i hi ↦ ball_subset_ball' (by linarith [mem_closedBall.1 (hball i hi)])) hball
  rwa [show (R + r / 2 + R) / (r / 2) = 1 + 4 * R / r by field_simp; ring] at h

/-- Let `μ` be a locally finite measure that is positive on nonempty open sets and doubling, on a
space whose open sets are measurable. If the points `f i`, `i ∈ S`, lie in `closedBall x R` and are
at mutual distance at least `r > 0`, then `S` is finite. -/
theorem finite_of_le_dist_of_subset_closedBall [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D) {I : Type*} {f : I → X}
    {S : Set I} {x : X} {r R : ℝ} (hr : 0 < r) (hf : S.Pairwise fun i j ↦ r ≤ dist (f i) (f j))
    (hball : ∀ i ∈ S, f i ∈ closedBall x R) : S.Finite :=
  encard_lt_top_iff.1 <| ENat.toENNReal_lt_top.1 <|
    (hD.encard_le_of_le_dist_of_subset_closedBall hr hf hball).trans_lt ENNReal.ofReal_lt_top

end IsDoubling

/-- **Local doubling.** A doubling measure is uniformly locally doubling
(`IsUnifLocDoublingMeasure`). -/
theorem isUnifLocDoublingMeasure_of_isDoubling (hD : IsDoubling μ D) :
    IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨D ^ 2, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) x ↦ ?_⟩⟩
  calc μ (closedBall x (2 * ε)) ≤ μ (ball x (2 ^ 2 * ε)) :=
        measure_mono (closedBall_subset_ball (by nlinarith))
    _ ≤ D ^ 2 * μ (ball x ε) := by
        simpa using hD.measure_ball_two_pow_mul_le x ε 2
    _ ≤ D ^ 2 * μ (closedBall x ε) := by gcongr; exact ball_subset_closedBall

/-- The constant of a nonzero locally finite doubling measure is at least `1`. -/
theorem IsDoubling.one_le [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) (hμ : μ ≠ 0) :
    1 ≤ D := by
  refine not_lt.1 fun hD1 ↦ hμ ?_
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x⟩⟩
  · exact μ.eq_zero_of_isEmpty
  rw [← Measure.measure_univ_eq_zero, ← iUnion_ball_nat x]
  exact measure_iUnion_null fun n ↦
    (hD.measure_ball_eq_zero_or_top_of_lt_one hD1 x n).resolve_right (hD.measure_ball_ne_top x n)

/-- **Separability.** A space of homogeneous type is second countable. -/
theorem secondCountableTopology_of_isDoubling [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] : SecondCountableTopology X :=
  secondCountableTopology_of_measure_ball_ne_top (μ := μ) hD.measure_ball_ne_top

/-- **Bounded and unbounded spaces.** On a space of homogeneous type, `μ(X) < ∞` exactly when `X`
is bounded. -/
theorem measure_univ_lt_top_iff_isBounded [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    μ univ < ⊤ ↔ Bornology.IsBounded (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · simp [univ_eq_empty_iff.2 hX]
  constructor
  · intro hfin
    by_contra hunb
    -- every complement of a ball carries at least `D⁻² μ(B(x, 1))`
    have key (R : ℝ) : μ (ball x 1) ≤ D ^ 2 * μ (ball x R)ᶜ := by
      obtain ⟨y, hy⟩ : ∃ y, max (2 * R) 1 < dist y x := by
        by_contra! hle
        exact hunb ((isBounded_iff_subset_closedBall x).2 ⟨_, fun y _ ↦ hle y⟩)
      set ρ := dist y x
      have h1 : 1 < ρ := (le_max_right _ _).trans_lt hy
      have h2 : 2 * R < ρ := (le_max_left _ _).trans_lt hy
      calc μ (ball x 1) ≤ μ (ball y (2 ^ 2 * (ρ / 2))) := measure_mono fun z hz ↦ by
            rw [mem_ball] at hz ⊢
            linarith [dist_triangle z x y, dist_comm x y]
        _ ≤ D ^ 2 * μ (ball y (ρ / 2)) := by simpa using hD.measure_ball_two_pow_mul_le y _ 2
        _ ≤ D ^ 2 * μ (ball x R)ᶜ := by
            gcongr
            intro z hz hzx
            rw [mem_ball] at hz hzx
            linarith [dist_triangle y z x, dist_comm y z]
    have hlim : Tendsto (fun n : ℕ ↦ μ (ball x n)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ ↦ (ball x n)ᶜ)
        (fun _ ↦ measurableSet_ball.compl.nullMeasurableSet)
        (fun m n hmn ↦ compl_subset_compl.2 (ball_subset_ball (by exact_mod_cast hmn)))
        ⟨0, ne_top_of_le_ne_top hfin.ne (measure_mono (subset_univ _))⟩
      rwa [← compl_iUnion, iUnion_ball_nat, compl_univ, measure_empty] at h
    have hlim' := ENNReal.Tendsto.const_mul (a := (D : ℝ≥0∞) ^ 2) hlim
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    rw [mul_zero] at hlim'
    exact (measure_ball_pos μ x one_pos).ne'
      (le_antisymm (ge_of_tendsto' hlim' fun n ↦ key n) zero_le)
  · intro hb
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball x).1 hb
    exact (measure_mono hR).trans_lt (hD.measure_ball_ne_top x R).lt_top

end TauCeti
