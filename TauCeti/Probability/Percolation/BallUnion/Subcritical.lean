/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.MeasureTheory.Measure.Haar.Cube
import TauCeti.Probability.Percolation.BallUnion.Covering

/-!
# The subcritical phase of the Poisson Boolean model with random radii

Consider the Poisson Boolean model on `ℝ^d` with intensity `γ` and a finite radius law `ν`.
**Gouéré's theorem** says that it has a subcritical phase exactly when the radius has a finite
moment of order `d`: the critical intensity `γ_c(ν)` is positive if and only if
`∫ ρ ^ d ν(dρ) < ∞`. This file proves the theorem, with an explicit bound: if
`4 * 3381 ^ (2 * d) * γ * ∫ ρ ^ d ν(dρ) < 1` then percolation has probability `0`. For a general
norm on a space of dimension `d` with an additive Haar measure `m`, the condition is
`4 * 3381 ^ d * γ * m (ball 0 100) * ∫ ρ ^ d ν(dρ) < 1`.

For the bound, write `π(α)` for the renormalisation probability at the scale `α` and `ε(α)` for the
tail moment of the radius. The renormalisation inequality says that `f = 3381 ^ d π` satisfies
`f(10 α) ≤ f(α) ^ 2 + g(α)`, where `g` is a multiple of `ε`, tends to `0`, and is less than `1 / 4`
under the assumption on `γ`. As `f` is at most `1 / 2` at small scales, this inequality propagates
the bound to all scales. So the upper limit `L` of `f` at infinity satisfies `L ≤ 1 / 2` and
`L ≤ L ^ 2`, hence `L = 0`; and the probability that the cluster of the origin has diameter at least
`18 α` is at most `π(α)` plus a multiple of `ε(α)`.

Conversely, when the moment is infinite the balls cover the space at every positive intensity, so
the cluster of the origin is the whole space.

## Main definitions

* `TauCeti.booleanSubcriticalConstant d`: the constant `1 / (4 * 3381 ^ (2 * d))`.

## Main results

* `MeasureTheory.Measure.tendsto_renormProb_atTop`: the renormalisation probability tends to `0` at
  large scales when the intensity is small.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_percolates_eq_zero`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_percolates_volume_eq_zero`: no percolation at
  small intensity, for a norm and its Haar measures, and for a Euclidean space.
* `TauCeti.booleanLaw_setOf_percolates_eq_zero_of_mul_lt`: no percolation for the model on `ℝ^d` if
  `γ * ∫ ρ ^ d ν(dρ) < booleanSubcriticalConstant d`;
  `TauCeti.booleanSubcriticalConstant_div_le_booleanCriticalIntensity`: the resulting lower bound
  for the critical intensity.
* `TauCeti.booleanCriticalIntensity_pos_iff`: **Gouéré's theorem**.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Theorem 2.1 and Lemma 3.8. The constant is not explicit there.
-/

public section

open Filter MeasureTheory Measure Metric Module ProbabilityTheory Set TauCeti.Probability

open scoped ENNReal NNReal Topology

/-! ### Decay of the renormalisation probability -/

/-- If `f` is at most `1 / 2` near `0` and `f (10 * α) ≤ f α ^ 2 + g α` with `g ≤ 1 / 4` and `g → 0`
at infinity, then `f → 0` at infinity. -/
private theorem tendsto_zero_of_ten_mul_le_sq_add {f g : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hf : ∀ α ≤ a, f α ≤ 2⁻¹) (hrec : ∀ α, f (10 * α) ≤ f α ^ 2 + g α) (hg : ∀ α, g α ≤ 4⁻¹)
    (hg0 : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 + 4⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  -- The bound `1 / 2` propagates from one decade of scales to the next.
  have hhalf (n : ℕ) : ∀ α ≤ 10 ^ n * a, f α ≤ 2⁻¹ := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      intro α hα
      calc f α = f (10 * (α / 10)) := by rw [mul_div_cancel₀ _ (by norm_num)]
        _ ≤ 2⁻¹ ^ 2 + 4⁻¹ := (hrec _).trans <| by
          gcongr
          · exact ih _ (by rw [div_le_iff₀ (by norm_num)]; rw [pow_succ] at hα; linarith)
          · exact hg _
        _ = 2⁻¹ := h4
  have hle (α : ℝ) : f α ≤ 2⁻¹ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (α / a) (by norm_num : (1 : ℝ) < 10)
    exact hhalf n α ((div_le_iff₀ ha).1 hn.le)
  -- So the upper limit `L` of `f` satisfies `L ≤ 2⁻¹ * L`.
  have hL : limsup f atTop ≤ 2⁻¹ * limsup f atTop := by
    calc limsup f atTop = limsup (fun α ↦ f (10 * α)) atTop := by
          have : map (fun α : ℝ ↦ 10 * α) atTop = atTop :=
            (OrderIso.mulLeft₀ (10 : ℝ) (by norm_num)).map_atTop
          exact (congrArg (limsup f) this).symm.trans (limsup_comp f (10 * ·) atTop).symm
      _ ≤ limsup ((fun α ↦ 2⁻¹ * f α) + g) atTop := limsup_le_limsup (.of_forall fun α ↦ by
          refine (hrec α).trans ?_
          rw [sq, Pi.add_apply]
          gcongr
          exact hle α)
      _ = 2⁻¹ * limsup f atTop := by
          rw [ENNReal.limsup_add_of_right_tendsto_zero hg0,
            ENNReal.limsup_const_mul_of_ne_top (by simp)]
  refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
  have hL2 : limsup f atTop ≤ 2⁻¹ := limsup_le_of_le (by isBoundedDefault) (.of_forall hle)
  by_contra! h0
  refine hL.not_gt ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.half_lt_self h0.ne' (hL2.trans_lt (by simp)).ne

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- When the intensity is small, the multiple `γ * C * ε` of the tail moment tends to `0`. -/
private theorem tendsto_mul_radiusTail_atTop
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) < 1) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun α ↦ γ * C * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  have hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν ≠ ∞ := fun h' ↦ by
    simp [h', hγ, (measure_ball_pos m (0 : E) (by norm_num : (0 : ℝ) < 100)).ne'] at h
  simpa using ENNReal.Tendsto.const_mul (tendsto_radiusTail_atTop hν)
    (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hC))

/-- For a finite measure `ν` of the radii, the bound at a fixed scale makes every multiple of the
renormalisation probability small at small scales. -/
private theorem exists_forall_le_mul_renormProb_le [Nontrivial E] [IsFiniteMeasure ν] {C ε : ℝ≥0∞}
    (hC : C ≠ ∞) (hε : ε ≠ 0) : ∃ a > 0, ∀ α ≤ a, C * m.renormProb γ ν α ≤ ε := by
  have hK : C * γ * m (ball (0 : E) 10) * ν (Ioi 0) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne)
      (measure_ne_top _ _)
  have ht : Tendsto (fun α : ℝ ↦ C * γ * m (ball (0 : E) 10) * ν (Ioi 0) *
      ENNReal.ofReal α ^ finrank ℝ E) (𝓝 0) (𝓝 0) := by
    simpa [finrank_pos.ne', Function.comp_def] using ((ENNReal.continuous_const_mul hK).comp
      ((ENNReal.continuous_pow (finrank ℝ E)).comp ENNReal.continuous_ofReal)).tendsto 0
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff.1
    (ht.eventually_le_const (pos_iff_ne_zero.2 hε))
  refine ⟨a / 2, half_pos ha, fun α hα ↦ ?_⟩
  rcases le_or_gt α 0 with h0 | h0
  · rw [renormProb_of_nonpos m γ ν h0, mul_zero]
    exact zero_le
  · calc C * m.renormProb γ ν α ≤ C * (γ * m (ball 0 (α * 10)) * ν (Ioi 0)) := by
          rw [mul_comm α]
          gcongr
          exact renormProb_le m γ ν α
      _ = C * γ * m (ball (0 : E) 10) * ν (Ioi 0) * ENNReal.ofReal α ^ finrank ℝ E := by
          rw [addHaar_ball_mul_of_pos m 0 h0, ENNReal.ofReal_pow h0.le]
          ring
      _ ≤ ε := hsmall (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)

/-- **Decay of the renormalisation probability.** For a finite measure `ν` of the radii and a small
value of `γ * ∫ ρ ^ d ν(dρ)`, the renormalisation probability tends to `0` at large scales. -/
theorem tendsto_renormProb_atTop [IsFiniteMeasure ν]
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) < 1) :
    Tendsto (m.renormProb γ ν) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On a one-point space the renormalisation event fails at every scale.
    refine tendsto_const_nhds.congr fun α ↦ ?_
    rw [renormProb_def, measure_mono_null (t := ∅) (fun μ hμ ↦ ?_) measure_empty]
    refine renormEvent_iff.1 hμ fun y _ ↦ ?_
    rw [Subsingleton.elim y 0]
    exact mem_ball_self (by linarith [RenormEvent.pos hμ])
  set C : ℝ≥0∞ := 3381 ^ finrank ℝ E
  have hC0 : C ≠ 0 := by simp [C]
  have hC : C ≠ ∞ := by finiteness
  have hB : m (ball (0 : E) 100) ≠ ∞ := measure_ball_lt_top.ne
  obtain ⟨a, ha, hsmall⟩ := exists_forall_le_mul_renormProb_le (m := m) (γ := γ) (ν := ν) hC
    (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top : (2⁻¹ : ℝ≥0∞) ≠ 0)
  have hrec : Tendsto (fun α ↦ C * m.renormProb γ ν α) atTop (𝓝 0) := by
    refine tendsto_zero_of_ten_mul_le_sq_add ha hsmall (fun α ↦ ?_)
      (g := fun α ↦ C * (γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α)) (fun α ↦ ?_) ?_
    · calc C * m.renormProb γ ν (10 * α)
          ≤ C * (C * m.renormProb γ ν α ^ 2 +
              γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α) := by
            gcongr
            exact renormProb_ten_mul_le m γ ν α
        _ = _ := by ring
    · rw [mul_assoc] at h
      refine le_trans ?_ (ENNReal.le_inv_iff_mul_le.2 (mul_comm (4 : ℝ≥0∞) _ ▸ h.le))
      rw [radiusTail_def]
      gcongr
      exact Measure.restrict_le_self
    · simpa using ENNReal.Tendsto.const_mul (tendsto_mul_radiusTail_atTop h hB) (.inr hC)
  have := ENNReal.Tendsto.const_mul (a := C⁻¹) hrec (.inr (by simpa using hC0))
  simpa [← mul_assoc, ENNReal.inv_mul_cancel hC0 hC] using this

end MeasureTheory.Measure

/-! ### No percolation at small intensity -/

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0} {ν : Measure ℝ}
  [IsFiniteMeasure ν]

/-- **No percolation at small intensity**, for a norm on a space of finite dimension `d` and a Haar
measure `m`: the cluster of the origin of a Poisson Boolean model is almost surely bounded if
`4 * 3381 ^ d * (γ * m (ball 0 100) * ∫ ρ ^ d ν(dρ)) < 1`. -/
theorem IsPoissonRandomMeasure.measure_percolates_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {N : Ω → Measure (E × ℝ)} (hN : IsPoissonRandomMeasure P N (γ • m.prod ν))
    (h : 4 * 3381 ^ finrank ℝ E * (γ * m (ball 0 100) *
      ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) < 1) :
    P {ω | (N ω).Percolates} = 0 := by
  have ht := (tendsto_renormProb_atTop h).add
    (tendsto_mul_radiusTail_atTop h (measure_ball_lt_top (μ := m) (x := 0) (r := 10)).ne)
  rw [add_zero] at ht
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto ht ?_)
  filter_upwards [eventually_gt_atTop 0] with α hα
  refine (measure_mono fun ω hω ↦ ?_).trans (hN.measure_le_clusterDiam_le hα)
  rw [mem_ofPred_eq, percolates_iff_clusterDiam_eq_top.1 hω]
  exact le_top

/-- **No percolation at small intensity**, for Lebesgue measure on a Euclidean space: the condition
is `4 * 3381 ^ (2 * d) * (γ * ∫ ρ ^ d ν(dρ)) < 1`. -/
theorem IsPoissonRandomMeasure.measure_percolates_volume_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : Ω → Measure (E × ℝ)}
    (hN : IsPoissonRandomMeasure P N (γ • (volume : Measure E).prod ν))
    (h : 4 * 3381 ^ (2 * finrank ℝ E) * (γ * ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) < 1) :
    P {ω | (N ω).Percolates} = 0 := by
  refine hN.measure_percolates_eq_zero (lt_of_le_of_lt ?_ h)
  have hball : volume (ball (0 : E) 100) ≤ 3381 ^ finrank ℝ E :=
    (volume_ball_le_ofReal_two_mul_pow (0 : E) _).trans (by gcongr; norm_num)
  calc 4 * 3381 ^ finrank ℝ E * (γ * volume (ball (0 : E) 100) *
        ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν)
      ≤ 4 * 3381 ^ finrank ℝ E * (γ * 3381 ^ finrank ℝ E *
        ∫⁻ ρ, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν) := by gcongr
    _ = _ := by ring

end TauCeti.Probability

namespace TauCeti

/-! ### The critical intensity -/

/-- The explicit **subcritical constant** `1 / (4 * 3381 ^ (2 * d))`: the Boolean model on `ℝ^d`
with a finite radius law `ν` does not percolate when `γ * ∫ ρ ^ d ν(dρ)` is smaller. -/
noncomputable def booleanSubcriticalConstant (d : ℕ) : ℝ≥0∞ :=
  (4 * 3381 ^ (2 * d))⁻¹

theorem booleanSubcriticalConstant_def (d : ℕ) :
    booleanSubcriticalConstant d = (4 * 3381 ^ (2 * d))⁻¹ := (rfl)

@[simp]
theorem booleanSubcriticalConstant_ne_zero (d : ℕ) : booleanSubcriticalConstant d ≠ 0 := by
  rw [booleanSubcriticalConstant_def, ENNReal.inv_ne_zero]
  finiteness

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- **No percolation below the explicit constant**: if `γ * ∫ ρ ^ d ν(dρ)` is less than
`booleanSubcriticalConstant d`, then percolation has probability `0` in the Boolean model on
`ℝ^d`. -/
theorem booleanLaw_setOf_percolates_eq_zero_of_mul_lt
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < booleanSubcriticalConstant d) :
    booleanLaw d γ ν {μ | μ.Percolates} = 0 := by
  refine (isPoissonRandomMeasure_booleanLaw d γ ν).measure_percolates_volume_eq_zero ?_
  rw [finrank_euclideanSpace_fin]
  rw [booleanSubcriticalConstant_def, ← one_div] at h
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by finiteness))).1 h

variable (d ν) in
/-- **A lower bound for the critical intensity**: it is at least
`booleanSubcriticalConstant d / ∫ ρ ^ d ν(dρ)`. -/
theorem booleanSubcriticalConstant_div_le_booleanCriticalIntensity :
    booleanSubcriticalConstant d / ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanCriticalIntensity d ν :=
  ENNReal.le_of_forall_nnreal_lt fun _ hγ ↦ le_booleanCriticalIntensity <|
    booleanLaw_setOf_percolates_eq_zero_of_mul_lt (ENNReal.mul_lt_of_lt_div hγ)

/-- When the moment of order `d` of the radius is infinite, the Boolean model on `ℝ^d` percolates
almost surely at every positive intensity. -/
theorem booleanLaw_setOf_percolates_eq_one (hγ : γ ≠ 0)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν = ∞) :
    booleanLaw d γ ν {μ | μ.Percolates} = 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hν
  have := NeZero.mk hd
  refine le_antisymm prob_le_one ?_
  calc 1 = booleanLaw d γ ν {μ | μ.ballUnion = univ} := by
        rw [booleanLaw_setOf_ballUnion_eq_univ hd, ite_eq_left ⟨pos_iff_ne_zero.2 hγ, hν⟩]
    _ ≤ _ := measure_mono fun μ hμ ↦ Measure.percolates_of_ballUnion_eq_univ hμ

variable (d ν) in
/-- **Gouéré's theorem**: the Boolean model on `ℝ^d` has a subcritical phase, `γ_c(ν) > 0`, if and
only if the radius has a finite moment of order `d`. -/
theorem booleanCriticalIntensity_pos_iff :
    0 < booleanCriticalIntensity d ν ↔ ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hν ↦ h.not_ge ?_, fun h ↦ ?_⟩
  · refine booleanCriticalIntensity_le fun γ hγ ↦ ?_
    by_contra! h0
    rw [booleanLaw_setOf_percolates_eq_one (ENNReal.coe_pos.1 h0).ne' hν] at hγ
    exact one_ne_zero hγ
  · exact (ENNReal.div_pos (by simp) h.ne).trans_le
      (booleanSubcriticalConstant_div_le_booleanCriticalIntensity d ν)

end TauCeti
