/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Dynamics.Flow.DynamicalDistance
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Dynamics.Flow.Orbit.Integral

/-!
# The Bowen property of potentials for flows

A potential `F` has the Bowen property for a real flow `g` when, for some `ε > 0`, the orbit
integrals `∫ t in 0..T, F (g t x)` and `∫ t in 0..T, F (g t y)` of two orbit segments that stay
`ε`-close differ by at most a constant independent of the length `T ≥ 0`
(`TauCeti.HasFlowBowenProperty`). It is the version for flows of `TauCeti.HasBowenProperty`, and
the regularity hypothesis on the potential in the uniqueness theorem for equilibrium states of
expansive flows with specification.

Among continuous potentials, the property is closed under the linear operations and does not change
when a constant and a continuous flow coboundary of a bounded function are added. For every
potential it is invariant under time reversal and under time changes by a nonzero factor. For the
identity flow it says that the potential is constant on the balls of some uniform radius.

A bounded Hölder potential has the Bowen property when, for close orbit segments of `x` and `y`,
some orbit follows that of a point `g v x`, with a bounded phase `v`, exponentially well in forward
time, and that of `y` exponentially well in backward time from the end of the segment
(`HolderWith.hasFlowBowenProperty_of_exp_tracking`).

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202, Appendix, Lemma A.2.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §2.4.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- The Bowen property of a potential `F` for a flow `g`: for some `ε > 0`, the orbit integrals of
`F` along two orbit segments that stay `ε`-close differ by a bounded amount, independent of the
length of the segments. -/
def HasFlowBowenProperty (g : Flow ℝ X) (F : X → ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
    (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
      |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t y)| ≤ K

variable {g : Flow ℝ X} {F G : X → ℝ}

/-- The defining property of `HasFlowBowenProperty`, for use in importing modules, which do not see
the unexposed body of the definition. -/
theorem hasFlowBowenProperty_iff :
    HasFlowBowenProperty g F ↔ ∃ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
        |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t y)| ≤ K :=
  Iff.rfl

/-- The Bowen property in terms of the closed Bowen entourages
`Flow.flowBowenEntourage g {p | dist p.1 p.2 ≤ ε} T` used by the pressure of flows. -/
theorem hasFlowBowenProperty_iff_flowBowenEntourage :
    HasFlowBowenProperty g F ↔ ∃ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      (x, y) ∈ Flow.flowBowenEntourage g {p | dist p.1 p.2 ≤ ε} T →
        |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t y)| ≤ K := by
  simp only [Flow.mem_flowBowenEntourage_iff, mem_ofPred_eq, hasFlowBowenProperty_iff]

/-- The Bowen property in terms of the dynamical distances of the flow. -/
theorem hasFlowBowenProperty_iff_dynamicalDistance :
    HasFlowBowenProperty g F ↔ ∃ ε > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄,
      g.dynamicalDistance T x y ≤ ε →
        |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t y)| ≤ K := by
  refine exists_congr fun ε ↦ and_congr_right fun hε ↦ ?_
  simp only [Flow.dynamicalDistance_le_iff g hε.le]

/-- A constant potential has the Bowen property. -/
@[simp]
theorem hasFlowBowenProperty_const (g : Flow ℝ X) (c : ℝ) : HasFlowBowenProperty g fun _ ↦ c :=
  ⟨1, one_pos, 0, le_rfl, fun T _ x y _ ↦ by simp⟩

/-- For the identity flow, exactly the potentials that are constant on the balls of some uniform
radius have the Bowen property: the orbit integral over `[0, T]` is `T * F x`. -/
theorem hasFlowBowenProperty_id_iff :
    HasFlowBowenProperty (Flow.id ℝ X) F ↔ ∃ ε > (0 : ℝ), ∀ x y, dist x y ≤ ε → F x = F y := by
  refine ⟨fun ⟨ε, hε, K, hK, h⟩ ↦ ⟨ε, hε, fun x y hxy ↦ ?_⟩, fun ⟨ε, hε, h⟩ ↦
    ⟨ε, hε, 0, le_rfl, fun T hT x y hxy ↦ ?_⟩⟩
  · -- the time `(K + 1) / |F x - F y|` contradicts the bound
    by_contra hne
    have hpos : 0 < |F x - F y| := abs_pos.2 (sub_ne_zero.2 hne)
    have hT : 0 ≤ (K + 1) / |F x - F y| := by positivity
    have := h hT (x := x) (y := y) fun t _ ↦ by simpa using hxy
    simp only [Flow.id_apply, id_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_nonneg hT, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  · simp [h x y (by simpa using hxy 0 ⟨le_rfl, hT⟩)]

namespace HasFlowBowenProperty

/-- The sum of two continuous potentials with the Bowen property has the Bowen property. -/
theorem add (hF : HasFlowBowenProperty g F) (hG : HasFlowBowenProperty g G) (hFc : Continuous F)
    (hGc : Continuous G) : HasFlowBowenProperty g (F + G) := by
  obtain ⟨ε₁, hε₁, K₁, hK₁, h₁⟩ := hF
  obtain ⟨ε₂, hε₂, K₂, hK₂, h₂⟩ := hG
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, K₁ + K₂, add_nonneg hK₁ hK₂, fun T hT x y hxy ↦ ?_⟩
  have hadd (z : X) : ∫ t in 0..T, (F + G) (g t z) =
      (∫ t in 0..T, F (g t z)) + ∫ t in 0..T, G (g t z) :=
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hadd, hadd, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add
    (h₁ hT fun t ht ↦ (hxy t ht).trans (min_le_left _ _))
    (h₂ hT fun t ht ↦ (hxy t ht).trans (min_le_right _ _)))

/-- A scalar multiple of a potential with the Bowen property has the Bowen property. -/
theorem const_smul (hF : HasFlowBowenProperty g F) (c : ℝ) : HasFlowBowenProperty g (c • F) := by
  obtain ⟨ε, hε, K, hK, h⟩ := hF
  refine ⟨ε, hε, |c| * K, by positivity, fun T hT x y hxy ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h hT hxy) (abs_nonneg c)

/-- The negation of a potential with the Bowen property has the Bowen property. -/
theorem neg (hF : HasFlowBowenProperty g F) : HasFlowBowenProperty g (-F) := by
  simpa only [neg_one_smul] using hF.const_smul (-1)

/-- The difference of two continuous potentials with the Bowen property has the Bowen property. -/
theorem sub (hF : HasFlowBowenProperty g F) (hG : HasFlowBowenProperty g G) (hFc : Continuous F)
    (hGc : Continuous G) : HasFlowBowenProperty g (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg hFc hGc.neg

/-- A potential with the Bowen property for a flow has it for the reversed flow. -/
protected theorem reverse (hF : HasFlowBowenProperty g F) : HasFlowBowenProperty g.reverse F := by
  obtain ⟨ε, hε, K, hK, h⟩ := hF
  refine ⟨ε, hε, K, hK, fun T hT x y hxy ↦ ?_⟩
  -- the reversed orbit segment of `z` is the orbit segment of `g (-T) z`, run backwards
  have key (z : X) : ∫ t in 0..T, F (g.reverse t z) = ∫ t in 0..T, F (g t (g (-T) z)) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      (fun t ↦ F (g t (g (-T) z))) T
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Flow.reverse_apply, ← g.map_add]
    ring_nf
  rw [key, key]
  refine h hT fun t ht ↦ ?_
  have := hxy (T - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  rwa [Flow.reverse_apply, Flow.reverse_apply, neg_sub, sub_eq_add_neg, g.map_add, g.map_add]
    at this

/-- The case of a positive factor of `HasFlowBowenProperty.timeChange`. -/
private theorem timeChange_of_pos (hF : HasFlowBowenProperty g F) {a : ℝ} (ha : 0 < a) :
    HasFlowBowenProperty (g.timeChange a) F := by
  obtain ⟨ε, hε, K, hK, h⟩ := hF
  refine ⟨ε, hε, a⁻¹ * K, by positivity, fun T hT x y hxy ↦ ?_⟩
  have key (z : X) : ∫ t in 0..T, F (g.timeChange a t z) = a⁻¹ * ∫ t in 0..a * T, F (g t z) := by
    simpa only [Flow.timeChange_apply, mul_zero, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_left (a := 0) (b := T) (fun t ↦ F (g t z)) ha.ne'
  rw [key, key, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 ha)]
  gcongr
  refine h (by positivity) fun t ht ↦ ?_
  have := hxy (t / a) ⟨div_nonneg ht.1 ha.le, (div_le_iff₀' ha).2 ht.2⟩
  rwa [Flow.timeChange_apply, mul_div_cancel₀ t ha.ne'] at this

/-- A potential with the Bowen property for a flow has it for the time change of the flow by a
nonzero factor. -/
protected theorem timeChange (hF : HasFlowBowenProperty g F) {a : ℝ} (ha : a ≠ 0) :
    HasFlowBowenProperty (g.timeChange a) F := by
  rcases ha.lt_or_gt with ha | ha
  · have h := hF.reverse.timeChange_of_pos (neg_pos.2 ha)
    rwa [← Flow.timeChange_neg, neg_neg] at h
  · exact hF.timeChange_of_pos ha

end HasFlowBowenProperty

/-- A potential has the Bowen property if and only if its negation does. -/
@[simp]
theorem hasFlowBowenProperty_neg_iff :
    HasFlowBowenProperty g (-F) ↔ HasFlowBowenProperty g F :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, .neg⟩

/-- A potential has the Bowen property for a flow if and only if it has it for the time change of
the flow by a nonzero factor. -/
@[simp]
theorem hasFlowBowenProperty_timeChange_iff {a : ℝ} (ha : a ≠ 0) :
    HasFlowBowenProperty (g.timeChange a) F ↔ HasFlowBowenProperty g F :=
  ⟨fun h ↦ by
    simpa only [Flow.timeChange_timeChange, mul_inv_cancel₀ ha, Flow.timeChange_one] using
      h.timeChange (inv_ne_zero ha), fun h ↦ h.timeChange ha⟩

/-- A potential has the Bowen property for a flow if and only if it has it for the reversed
flow. -/
@[simp]
theorem hasFlowBowenProperty_reverse_iff :
    HasFlowBowenProperty g.reverse F ↔ HasFlowBowenProperty g F :=
  ⟨fun h ↦ by simpa only [Flow.reverse_reverse] using h.reverse, .reverse⟩

/-- A flow coboundary `G`, whose orbit integrals are the increments of a bounded function `u`, has
the Bowen property. -/
theorem hasFlowBowenProperty_of_sub_eq_intervalIntegral {u : X → ℝ} {M : ℝ}
    (hu : ∀ (t : ℝ) (x : X), u (g t x) - u x = ∫ s in 0..t, G (g s x)) (hM : ∀ x, |u x| ≤ M) :
    HasFlowBowenProperty g G := by
  refine ⟨1, one_pos, 4 * |M|, by positivity, fun T _ x y _ ↦ ?_⟩
  have h (z : X) := abs_le.1 ((hM z).trans (le_abs_self M))
  rw [← hu, ← hu]
  exact abs_le.2 ⟨by linarith [(h (g T x)).1, (h x).2, (h (g T y)).2, (h y).1],
    by linarith [(h (g T x)).2, (h x).1, (h (g T y)).1, (h y).2]⟩

/-- Adding to a continuous potential `F` a constant and a continuous flow coboundary `G` of a
bounded function `u` does not change the Bowen property. -/
theorem hasFlowBowenProperty_add_coboundary_add_const_iff (hF : Continuous F) (hG : Continuous G)
    {u : X → ℝ} {M : ℝ} (hu : ∀ (t : ℝ) (x : X), u (g t x) - u x = ∫ s in 0..t, G (g s x))
    (hM : ∀ x, |u x| ≤ M) (c : ℝ) :
    HasFlowBowenProperty g (F + G + fun _ ↦ c) ↔ HasFlowBowenProperty g F := by
  have hGc : Continuous (G + fun _ ↦ c) := hG.add continuous_const
  have h := (hasFlowBowenProperty_of_sub_eq_intervalIntegral hu hM).add
    (hasFlowBowenProperty_const g c) hG continuous_const
  rw [add_assoc]
  exact ⟨fun hFG ↦ by simpa only [add_sub_cancel_right] using hFG.sub h (hF.add hGc) hGc,
    fun hF' ↦ hF'.add h hF hGc⟩

/-- The effect on an orbit integral of a phase shift by at most `L`, as a bound that is nonnegative
even on an empty space. -/
private theorem abs_sub_intervalIntegral_phase_le_of_abs_le (hF : Continuous F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) {v L : ℝ} (hv : |v| ≤ L) (x : X) (T : ℝ) :
    |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t (g v x))| ≤ 2 * |M| * |L| := by
  rw [abs_sub_comm]
  exact (g.abs_sub_intervalIntegral_phase_le hF hM x T v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self M) zero_le_two)
      (hv.trans (le_abs_self L)) (abs_nonneg v) (by positivity))

/-- If close points lie on one orbit, at a bounded phase `v` from each other, then every bounded
continuous potential has the Bowen property. -/
theorem hasFlowBowenProperty_of_exists_apply_eq (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M)
    {ε L : ℝ} (hε : 0 < ε) (h : ∀ ⦃x y : X⦄, dist x y ≤ ε → ∃ v : ℝ, |v| ≤ L ∧ g v x = y) :
    HasFlowBowenProperty g F := by
  refine ⟨ε, hε, 2 * |M| * |L|, by positivity, fun T hT x y hxy ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := h (by simpa only [g.map_zero_apply] using hxy 0 ⟨le_rfl, hT⟩)
  exact abs_sub_intervalIntegral_phase_le_of_abs_le hF hM hv x T

end TauCeti

namespace HolderWith

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X} {F : X → ℝ} {C θ : ℝ≥0} {B κ : ℝ}

/-- If the orbit of `z` follows the orbit of `x` exponentially well in forward time, and that of `y`
exponentially well in backward time from the end of the segment, then the orbit integrals of a
Hölder potential along `x` and `y` differ by a bounded amount, independent of the length of the
segment. -/
theorem abs_intervalIntegral_sub_le_of_exp_tracking (hF : HolderWith C θ F) (hθ : 0 < θ)
    (hκ : 0 < κ) {T : ℝ} (hT : 0 ≤ T) {x y z : X}
    (hx : ∀ t ∈ Icc 0 T, dist (g t x) (g t z) ≤ B * Real.exp (-(κ * t)))
    (hy : ∀ t ∈ Icc 0 T, dist (g t z) (g t y) ≤ B * Real.exp (-(κ * (T - t)))) :
    |(∫ t in 0..T, F (g t x)) - ∫ t in 0..T, F (g t y)| ≤
      2 * C * B ^ (θ : ℝ) / (κ * θ) := by
  have hB : 0 ≤ B := by simpa using dist_nonneg.trans (hx 0 ⟨le_rfl, hT⟩)
  have hFc := hF.continuous hθ
  have hpow (s : ℝ) : C * (B * Real.exp (-(κ * s))) ^ (θ : ℝ) =
      C * B ^ (θ : ℝ) * Real.exp (-(κ * θ * s)) := by
    rw [Real.mul_rpow hB (Real.exp_nonneg _), ← Real.exp_mul, ← mul_assoc]
    ring_nf
  have hsub (p q : X) : (∫ t in 0..T, F (g t p)) - ∫ t in 0..T, F (g t q) =
      ∫ t in 0..T, (F (g t p) - F (g t q)) :=
    (intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hκθ : 0 < κ * θ := by positivity
  refine (abs_sub_le _ (∫ t in 0..T, F (g t z)) _).trans ?_
  rw [hsub, hsub, ← Real.norm_eq_abs, ← Real.norm_eq_abs, show 2 * C * B ^ (θ : ℝ) / (κ * θ) =
    C * B ^ (θ : ℝ) / (κ * θ) + C * B ^ (θ : ℝ) / (κ * θ) by ring]
  refine add_le_add (norm_integral_le_of_exp_bound hκθ hT fun t ht ↦ ?_)
    (norm_integral_le_of_exp_terminal_bound hκθ hT fun t ht ↦ ?_)
  · rw [← dist_eq_norm, ← hpow]
    exact hF.dist_le_of_le (hx t ht)
  · rw [← dist_eq_norm, ← hpow]
    exact hF.dist_le_of_le (hy t ht)

/-- **Exponential tracking gives the Bowen property.** A bounded Hölder potential has the Bowen
property when, for any two `ε`-close orbit segments of `x` and `y`, the orbit of some `z` follows
that of `g v x`, for a bounded phase `v`, exponentially well in forward time, and that of `y`
exponentially well in backward time from the end of the segment. -/
theorem hasFlowBowenProperty_of_exp_tracking (hF : HolderWith C θ F) (hθ : 0 < θ) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (hκ : 0 < κ) {ε L : ℝ} (hε : 0 < ε)
    (h : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ ⦃x y : X⦄, (∀ t ∈ Icc 0 T, dist (g t x) (g t y) ≤ ε) →
      ∃ (v : ℝ) (z : X), |v| ≤ L ∧
        (∀ t ∈ Icc 0 T, dist (g t (g v x)) (g t z) ≤ B * Real.exp (-(κ * t))) ∧
          ∀ t ∈ Icc 0 T, dist (g t z) (g t y) ≤ B * Real.exp (-(κ * (T - t)))) :
    HasFlowBowenProperty g F := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact hasFlowBowenProperty_iff.2 ⟨1, one_pos, 0, le_rfl, fun _ _ x ↦ isEmptyElim x⟩
  have hB : 0 ≤ B := by
    obtain ⟨v, z, -, hx, -⟩ := h le_rfl (x := x₀) (y := x₀) fun t _ ↦ by rw [dist_self]; exact hε.le
    simpa using dist_nonneg.trans (hx 0 ⟨le_rfl, le_rfl⟩)
  refine hasFlowBowenProperty_iff.2 ⟨ε, hε, 2 * |M| * |L| + 2 * C * B ^ (θ : ℝ) / (κ * θ),
    by positivity, fun T hT x y hxy ↦ ?_⟩
  obtain ⟨v, z, hv, hx, hy⟩ := h hT hxy
  exact (abs_sub_le _ (∫ t in 0..T, F (g t (g v x))) _).trans (add_le_add
    (abs_sub_intervalIntegral_phase_le_of_abs_le (hF.continuous hθ) hM hv x T)
    (hF.abs_intervalIntegral_sub_le_of_exp_tracking hθ hκ hT hx hy))

end HolderWith
