/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.Field
public import TauCeti.Probability.WhiteNoise.CylindricalWiener
import TauCeti.Algebra.Order.Interval.Increment
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.Martingale.Basic

/-!
# Elementary Walsh integrals

Let `W` be a space-time white noise on `ℝ × E`, time first, with martingale measure
`M_r(A) = W(1_{(t₀, t₀ + r] × A})`. The integral of the elementary integrand
`1_{(r, r']}(s) a(ω) 1_A(y)`, with `a` bounded and known at the time `r`, is the process
`t ↦ a (M_{r' ∧ t}(A) - M_{r ∧ t}(A))`. This file studies the linear combinations of these.

An integrand has many representations as a linear combination, and the resulting integrals agree
only almost surely. So we work with the space of all pairs of an integrand and an integral process
that come from a common representation.

There are two estimates, for s-finite `ν`. The isometry
`E[R_T²] = E ∫_(0,T] ∫_E g(s, y)² ν(dy) ds` extends the integral to square integrable integrands.
The energy estimate
`P(ε ≤ |R_T|) ≤ δ / ε² + P(δ < ∫_(0,T] ∫_E g(s, y)² ν(dy) ds)` extends it to integrands whose energy
is only almost surely finite. The second follows from the first by switching the integrand
off, on a fine time grid, when its energy exceeds `δ`. This is the method of
`TauCeti.Probability.BrownianMotion.Integral.Energy.Bound`, which proves the estimate for elementary
integrals against Brownian motion.

## Main definitions

* `TauCeti.WhiteNoise.elementaryWalsh ℱ t₀ W`: the pairs of an elementary integrand and its integral
  process.

## Main results

* `TauCeti.WhiteNoise.elementaryWalsh_translateTime`: invariance under translations in time.
* `TauCeti.WhiteNoise.elementaryWalsh.induction_on`: induction on elementary integrals.
* `TauCeti.WhiteNoise.elementaryWalsh.smul_noise`: homogeneity in the noise.
* `TauCeti.WhiteNoise.elementaryWalsh.indicator_mul_mem`: restriction to a time interval, with a
  bounded factor known at its start.
* `TauCeti.WhiteNoise.elementaryWalsh.integral_snd_apply_mul_snd_apply`: the isometry, in polarized
  form.
* `TauCeti.WhiteNoise.elementaryWalsh.measure_abs_snd_apply_ge_le`: the energy estimate.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991,
  §3.2.D, for the energy estimate in the case of Brownian motion.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace TauCeti.WhiteNoise

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ}

/-- The **elementary integrals** of Walsh, as pairs of an integrand on `ℝ≥0 × E × Ω` and the process
of its integrals. They form the linear span of the pairs with the integrand
`1_{(r, r']}(s) a(ω) 1_A(y)` and the process `t ↦ a (M_{r' ∧ t}(A) - M_{r ∧ t}(A))`, for `r ≤ r'`,
a bounded `ℱ r`-measurable `a`, a set `A` of finite measure, and the martingale measure `M` of `W`.
Working with pairs avoids the choice of a representation of the integrand. The heights `a` are
bounded, so that the integrals are square integrable; unbounded heights are reached in the limit. -/
def elementaryWalsh (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) :
    Submodule ℝ ((ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) :=
  Submodule.span ℝ {p | ∃ r r' : ℝ≥0, r ≤ r' ∧ ∃ a : Ω → ℝ, (∃ C, ∀ ω, |a ω| ≤ C) ∧
    Measurable[ℱ r] a ∧ ∃ (A : Set E) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      p = (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y,
        fun t ω ↦ a ω * (martingaleMeasure W t₀ (min r' t) hA hνA ω -
          martingaleMeasure W t₀ (min r t) hA hνA ω))}

/-- The defining formula of the space of elementary integrals. -/
theorem elementaryWalsh_def (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) :
    elementaryWalsh ℱ t₀ W =
      Submodule.span ℝ {p | ∃ r r' : ℝ≥0, r ≤ r' ∧ ∃ a : Ω → ℝ, (∃ C, ∀ ω, |a ω| ≤ C) ∧
        Measurable[ℱ r] a ∧ ∃ (A : Set E) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
          p = (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y,
            fun t ω ↦ a ω * (martingaleMeasure W t₀ (min r' t) hA hνA ω -
              martingaleMeasure W t₀ (min r t) hA hνA ω))} :=
  (rfl)

/-- **Translation in time.** The noise translated by `c`, read after `t₀ + c`, has the same
elementary integrals as the original noise after `t₀`. -/
@[simp]
theorem elementaryWalsh_translateTime (ℱ : Filtration ℝ≥0 mΩ) (t₀ c : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ) :
    elementaryWalsh ℱ (t₀ + c) (fun φ ↦ W (translateTime ν c φ)) = elementaryWalsh ℱ t₀ W := by
  simp only [elementaryWalsh_def, martingaleMeasure_eq_cylindricalWiener,
    cylindricalWiener_translateTime]

namespace elementaryWalsh

variable {p q : (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)}

/-- The integral of `1_{(r, r']}(s) a(ω) 1_A(y)`, for `a` bounded and known at the time `r`, and `A`
measurable of finite measure, is an elementary integral. -/
theorem step_mem {r r' : ℝ≥0} (h : r ≤ r') {a : Ω → ℝ} (hC : ∃ C, ∀ ω, |a ω| ≤ C)
    (ha : Measurable[ℱ r] a) {A : Set E} (hA : MeasurableSet A) (hνA : ν A ≠ ∞) :
    ((fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y,
      fun t ω ↦ a ω * (martingaleMeasure W t₀ (min r' t) hA hνA ω -
        martingaleMeasure W t₀ (min r t) hA hνA ω)) :
        (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) ∈ elementaryWalsh ℱ t₀ W :=
  Submodule.subset_span ⟨r, r', h, a, hC, ha, A, hA, hνA, rfl⟩

/-- **Induction on elementary integrals.** A property of the elementary integrals holds for all of
them if it holds for the integrals of `1_{(r, r']}(s) a(ω) 1_A(y)`, with `a` and `A` as in
`step_mem`, and for zero, and is preserved by sums and constant multiples. -/
@[elab_as_elim]
theorem induction_on {motive : ∀ p, p ∈ elementaryWalsh ℱ t₀ W → Prop}
    (hp : p ∈ elementaryWalsh ℱ t₀ W)
    (step : ∀ (r r' : ℝ≥0) (h : r ≤ r') (a : Ω → ℝ) (hC : ∃ C, ∀ ω, |a ω| ≤ C)
      (ha : Measurable[ℱ r] a) (A : Set E) (hA : MeasurableSet A) (hνA : ν A ≠ ∞),
      motive _ (step_mem h hC ha hA hνA))
    (zero : motive 0 (zero_mem _))
    (add : ∀ p q hp hq, motive p hp → motive q hq → motive (p + q) (add_mem hp hq))
    (smul : ∀ (c : ℝ) p hp, motive p hp → motive (c • p) (Submodule.smul_mem _ c hp)) :
    motive p hp := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨r, r', h, a, hC, ha, A, hA, hνA, rfl⟩ := hp
    exact step r r' h a hC ha A hA hνA
  | zero => exact zero
  | add p q hp hq h h' => exact add p q hp hq h h'
  | smul c p hp h => exact smul c p hp h

/-- Enlarging the filtration enlarges the space of elementary integrals. -/
theorem mono_filtration {𝒢 : Filtration ℝ≥0 mΩ} (h : ℱ ≤ 𝒢) :
    elementaryWalsh ℱ t₀ W ≤ elementaryWalsh 𝒢 t₀ W := fun p hp ↦ by
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a hC ha A hA hνA => exact step_mem hr hC (ha.mono (h r) le_rfl) hA hνA
  | zero => exact zero_mem _
  | add p q _ _ hp hq => exact add_mem hp hq
  | smul c p _ hp => exact Submodule.smul_mem _ c hp

/-- **Multiples of the noise.** If `R` is the elementary integral process of `g` against the noise
`W`, then `c R` is the elementary integral process of `g` against the noise `c W`. -/
theorem smul_noise (hp : p ∈ elementaryWalsh ℱ t₀ W) (c : ℝ) :
    (p.1, c • p.2) ∈ elementaryWalsh ℱ t₀ (c • W) := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' h a hC ha A hA hνA =>
    convert step_mem (t₀ := t₀) (W := c • W) h hC ha hA hνA using 2
    ext t ω
    simp only [martingaleMeasure_def, Pi.smul_apply, smul_eq_mul]
    ring
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero]
    exact zero_mem _
  | add p q _ _ hp hq => simpa using add_mem hp hq
  | smul a p _ hp => simpa [smul_comm c a] using Submodule.smul_mem _ a hp

/-- Elementary integrands are predictable. -/
theorem isPredictableField (hp : p ∈ elementaryWalsh ℱ t₀ W) :
    IsPredictableField ℱ p.1 := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' _ a _ ha A hA _ =>
    exact (IsPredictableField.of_isStronglyPredictable
      (isStronglyPredictable_indicator_Ioc_mul ha.stronglyMeasurable r')).mul
      (.of_measurable ((measurable_one.indicator hA).comp measurable_snd))
  | zero => exact .zero
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

/-- Elementary integrals start at zero. -/
theorem snd_apply_zero (hp : p ∈ elementaryWalsh ℱ t₀ W) : p.2 0 = 0 := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' _ a _ _ A hA hνA => ext ω; simp
  | zero => rfl
  | add p q _ _ hp hq => simp [hp, hq]
  | smul c p _ hp => simp [hp]

/-- Elementary integrals are random variables. -/
theorem measurable_snd_apply (hW : IsIsonormal W P) (hp : p ∈ elementaryWalsh ℱ t₀ W)
    (t : ℝ≥0) : Measurable (p.2 t) := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' _ a _ ha A hA hνA =>
    simp only [martingaleMeasure_def]
    exact (ha.mono (ℱ.le r) le_rfl).mul ((hW.measurable _).sub (hW.measurable _))
  | zero => exact measurable_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

/-- The elementary integral up to the time `t` is known at the time `t`. -/
theorem measurable_snd_apply_filtration (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (t : ℝ≥0) : Measurable[ℱ t] (p.2 t) := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a _ ha A hA hνA =>
    simp only [martingaleMeasure_eq_cylindricalWiener]
    rcases le_total r t with hrt | htr
    · have hM (s : ℝ≥0) : Measurable[ℱ t] (cylindricalWiener W t₀ (min s t)
          (indicatorConstLp 2 hA hνA 1)) :=
        (hW.adapted_cylindricalWiener _ (min s t)).mono (ℱ.mono (min_le_right s t)) le_rfl
      exact (ha.mono (ℱ.mono hrt) le_rfl).mul ((hM r').sub (hM r))
    · simp [min_eq_right htr, min_eq_right (htr.trans hr)]
  | zero => exact measurable_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

/-- **Restriction to a time interval.** If `R` is the elementary integral process of `g`, and `ξ` is
bounded and known at the time `u`, then `ξ (R_{v ∧ t} - R_{u ∧ t})` is the elementary integral
process of `1_{(u, v]} ξ g`. -/
theorem indicator_mul_mem (hp : p ∈ elementaryWalsh ℱ t₀ W) {u v : ℝ≥0} (huv : u ≤ v)
    {ξ : Ω → ℝ} (hξ : Measurable[ℱ u] ξ) (hξC : ∃ C, ∀ ω, |ξ ω| ≤ C) :
    ((fun s y ω ↦ (Ioc u v).indicator 1 s * ξ ω * p.1 s y ω,
      fun t ω ↦ ξ ω * (p.2 (min v t) ω - p.2 (min u t) ω)) :
        (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) ∈ elementaryWalsh ℱ t₀ W := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a haC ha A hA hνA =>
    have hf (t : ℝ≥0) (ω : Ω) := apply_min_sub_apply_min_sub_apply_min_sub_apply_min
      (fun x ↦ martingaleMeasure W t₀ (min x t) hA hνA ω) hr huv
    simp only [min_assoc] at hf
    by_cases h : max r u ≤ min r' v
    · obtain ⟨C, hC⟩ := hξC
      obtain ⟨D, hD⟩ := haC
      have hCD : ∃ C, ∀ ω, |(ξ * a) ω| ≤ C := ⟨C * D, fun ω ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))⟩
      convert step_mem (t₀ := t₀) (W := W) h hCD
        ((hξ.mono (ℱ.mono (le_max_right r u)) le_rfl).mul
          (ha.mono (ℱ.mono (le_max_left r u)) le_rfl)) hA hνA using 2
      · ext s y ω
        rw [← Ioc_inter_Ioc, inter_indicator_one]
        simp only [Pi.mul_apply]
        ring
      · ext t ω
        simp only [ite_eq_left h] at hf
        simp only [Pi.mul_apply, min_assoc, ← hf]
        ring
    · convert Submodule.zero_mem (elementaryWalsh ℱ t₀ W) using 1
      refine Prod.ext (funext fun t ↦ funext fun y ↦ funext fun ω ↦ ?_)
        (funext fun t ↦ funext fun ω ↦ ?_)
      · have ht : t ∉ Ioc r r' ∩ Ioc u v := by
          rw [Ioc_inter_Ioc, Ioc_eq_empty (fun hlt ↦ h hlt.le)]
          exact notMem_empty t
        rcases not_and_or.1 ht with ht | ht <;> simp [ht]
      · simp only [ite_eq_right h] at hf
        simp only [← mul_sub, hf, mul_zero, Prod.snd_zero, Pi.zero_apply]
  | zero => convert Submodule.zero_mem (elementaryWalsh ℱ t₀ W) using 1; ext <;> simp
  | add p q _ _ hp hq =>
    convert Submodule.add_mem _ hp hq using 1
    ext <;> simp <;> ring
  | smul c p _ hp =>
    convert Submodule.smul_mem _ c hp using 1
    ext <;> simp <;> ring

/-! ### Isometry -/

/-- Elementary integrals are square integrable. -/
theorem memLp_two_snd_apply (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) : MemLp (p.2 T) 2 P := by
  have := hW.isProbabilityMeasure
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a haC ha A hA hνA =>
    obtain ⟨C, hC⟩ := haC
    simp only [martingaleMeasure_eq_cylindricalWiener,
      fun φ ω ↦ apply_min_sub_apply_min (cylindricalWiener W t₀ · φ ω) hr T]
    exact hW.memLp_two_mul_cylindricalWiener_sub (le_max_left _ _) ha
      (.of_bound (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable C (.of_forall hC)) _
  | zero => exact MemLp.zero
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

/-- Elementary integrals have mean zero. -/
theorem integral_snd_apply_eq_zero (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) : ∫ ω, p.2 T ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a _ ha A hA hνA =>
    simp only [martingaleMeasure_eq_cylindricalWiener,
      fun φ ω ↦ apply_min_sub_apply_min (cylindricalWiener W t₀ · φ ω) hr T]
    exact (hW.martingale_cylindricalWiener _).integral_mul_sub_eq_zero (le_max_left _ _)
      ha.stronglyMeasurable.aestronglyMeasurable
  | zero => simp
  | add p q hp' hq' hp hq =>
    simpa [hp, hq] using integral_add
      ((memLp_two_snd_apply hW hp' T).integrable one_le_two)
      ((memLp_two_snd_apply hW hq' T).integrable one_le_two)
  | smul c p _ hp => simp [integral_const_mul, hp]

/-- Elementary integrands are square integrable in time, sample point and space. -/
theorem memLp_two_field [IsFiniteMeasure P] (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    MemLp (fun z : (ℝ≥0 × Ω) × E ↦ p.1 z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) := by
  induction hp using elementaryWalsh.induction_on with
  | step r r' _ a haC ha A hA hνA =>
    obtain ⟨C, hC⟩ := haC
    exact (((memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet).mul_prod
      (.of_bound (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable C (.of_forall hC))).mul_prod
      (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr hνA))
  | zero => exact MemLp.zero
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact hp.const_smul c

/-- Products of two elementary integrals are integrable. -/
private theorem integrable_snd_apply_mul_snd_apply (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (hq : q ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    Integrable (fun ω ↦ p.2 T ω * q.2 T ω) P :=
  (memLp_two_snd_apply hW hp T).integrable_mul (memLp_two_snd_apply hW hq T)

/-- Products of two elementary integrands are integrable in time, sample point and space. -/
private theorem integrable_field_mul_field [IsFiniteMeasure P] (hp : p ∈ elementaryWalsh ℱ t₀ W)
    (hq : q ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    Integrable (fun z : (ℝ≥0 × Ω) × E ↦ p.1 z.1.1 z.2 z.1.2 * q.1 z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν) :=
  (memLp_two_field hp T).integrable_mul (memLp_two_field hq T)

/-- The common length of two intervals, clipped at the horizon `T`. -/
private theorem measureReal_Ioc_inter_Ioc_timeMeasure (t₀ : ℝ) (r r' u u' T : ℝ≥0) :
    (volume : Measure ℝ).real (Ioc (t₀ + r) (t₀ + max (r : ℝ) (min r' T : ℝ≥0)) ∩
      Ioc (t₀ + u) (t₀ + max (u : ℝ) (min u' T : ℝ≥0))) =
      (Probability.timeMeasure T).real (Ioc r r' ∩ Ioc u u') := by
  rw [Ioc_inter_Ioc, Ioc_inter_Ioc, measureReal_def, measureReal_def, Probability.timeMeasure_Ioc,
    Real.volume_Ioc, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  push_cast
  grind

/-- The isometry in polarized form for two generators of the elementary integrals. -/
private theorem integral_snd_apply_mul_snd_apply_step [SFinite ν]
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {r r' u u' : ℝ≥0} (hr : r ≤ r') (hu : u ≤ u')
    {a b : Ω → ℝ} (haC : ∃ C, ∀ ω, |a ω| ≤ C) (hbC : ∃ C, ∀ ω, |b ω| ≤ C)
    (ha : Measurable[ℱ r] a) (hb : Measurable[ℱ u] b) {A B : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hνA : ν A ≠ ∞) (hνB : ν B ≠ ∞) (T : ℝ≥0) :
    ∫ ω, a ω * (martingaleMeasure W t₀ (min r' T) hA hνA ω -
          martingaleMeasure W t₀ (min r T) hA hνA ω) *
        (b ω * (martingaleMeasure W t₀ (min u' T) hB hνB ω -
          martingaleMeasure W t₀ (min u T) hB hνB ω)) ∂P =
      ∫ z : (ℝ≥0 × Ω) × E, (Ioc r r').indicator 1 z.1.1 * a z.1.2 * A.indicator 1 z.2 *
          ((Ioc u u').indicator 1 z.1.1 * b z.1.2 * B.indicator 1 z.2)
        ∂((Probability.timeMeasure T).prod P).prod ν := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := haC
  obtain ⟨D, hD⟩ := hbC
  simp only [martingaleMeasure_eq_cylindricalWiener,
    fun φ ω ↦ apply_min_sub_apply_min (cylindricalWiener W t₀ · φ ω) hr T,
    fun φ ω ↦ apply_min_sub_apply_min (cylindricalWiener W t₀ · φ ω) hu T]
  rw [hW.integral_mul_cylindricalWiener_sub_mul (le_max_left _ _) (le_max_left _ _) ha hb
    (.of_bound (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable C (.of_forall hC))
    (.of_bound (hb.mono (ℱ.le u) le_rfl).aestronglyMeasurable D (.of_forall hD)), inner_timeTensor,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, NNReal.coe_max, NNReal.coe_max,
    measureReal_Ioc_inter_Ioc_timeMeasure]
  have hprod : ∀ z : (ℝ≥0 × Ω) × E, (Ioc r r').indicator 1 z.1.1 * a z.1.2 *
      A.indicator 1 z.2 * ((Ioc u u').indicator 1 z.1.1 * b z.1.2 * B.indicator 1 z.2) =
      (Ioc r r' ∩ Ioc u u').indicator 1 z.1.1 * (a z.1.2 * b z.1.2) *
        (A ∩ B).indicator (1 : E → ℝ) z.2 := fun z ↦ by
    simp only [inter_indicator_one, Pi.mul_apply]; ring
  simp only [hprod]
  rw [integral_prod_mul (μ := (Probability.timeMeasure T).prod P) (ν := ν)
    (fun q ↦ (Ioc r r' ∩ Ioc u u').indicator 1 q.1 * (a q.2 * b q.2)),
    integral_prod_mul (μ := Probability.timeMeasure T) (ν := P) _ (fun ω ↦ a ω * b ω),
    integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc),
    integral_indicator_one (hA.inter hB)]
  ring

/-- **The isometry for elementary integrals**, in polarized form: the covariance of two integrals up
to `T` is the scalar product of the integrands in `L²((0, T] × Ω × E)`. -/
theorem integral_snd_apply_mul_snd_apply [SFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W)
    (hq : q ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    ∫ ω, p.2 T ω * q.2 T ω ∂P =
      ∫ z, p.1 z.1.1 z.2 z.1.2 * q.1 z.1.1 z.2 z.1.2
        ∂((Probability.timeMeasure T).prod P).prod ν := by
  have := hW.isProbabilityMeasure
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a haC ha A hA hνA =>
    induction hq using elementaryWalsh.induction_on with
    | step u u' hu b hbC hb B hB hνB =>
      exact integral_snd_apply_mul_snd_apply_step hW hr hu haC hbC ha hb hA hB hνA hνB T
    | zero => simp
    | add q q' hq hq' h h' =>
      have hp := step_mem (t₀ := t₀) (W := W) hr haC ha hA hνA
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add]
      rw [integral_add (integrable_snd_apply_mul_snd_apply hW hp hq T)
          (integrable_snd_apply_mul_snd_apply hW hp hq' T),
        integral_add (integrable_field_mul_field hp hq T) (integrable_field_mul_field hp hq' T),
        h, h']
    | smul c q _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        integral_const_mul, h]
  | zero => simp
  | add p p' hp hp' h h' =>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
    rw [integral_add (integrable_snd_apply_mul_snd_apply hW hp hq T)
        (integrable_snd_apply_mul_snd_apply hW hp' hq T),
      integral_add (integrable_field_mul_field hp hq T) (integrable_field_mul_field hp' hq T),
      h, h']
  | smul c p _ h =>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, h]

/-- The isometry for elementary integrals, as an equality of `L²` norms. -/
theorem eLpNorm_snd_apply [SFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    eLpNorm (p.2 T) 2 P = eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ p.1 z.1.1 z.2 z.1.2) 2
      (((Probability.timeMeasure T).prod P).prod ν) := by
  have := hW.isProbabilityMeasure
  rw [(memLp_two_snd_apply hW hp T).eLpNorm_two_eq_ofReal_sqrt_integral,
    (memLp_two_field hp T).eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two (p.2 T _), pow_two (p.1 _ _ _), integral_snd_apply_mul_snd_apply hW hp hp T]

/-- The isometry for elementary integrals: the second moment of the integral up to `T` is the mean
energy of the integrand. -/
theorem lintegral_enorm_snd_apply_sq [SFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) :
    ∫⁻ ω, ‖p.2 T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ν.fieldEnergy p.1 T ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [← eLpNorm_two_sq_eq_lintegral_fieldEnergy (isPredictableField hp).measurable.aemeasurable,
    ← eLpNorm_snd_apply hW hp,
    eLpNorm_two_sq_eq_lintegral
      (measurable_snd_apply hW.toIsIsonormal hp T).aestronglyMeasurable]

/-! ### The energy controls the integral in probability -/

/-- The sections of an elementary integrand at fixed time and sample point are bounded in
`L²(ν)`. -/
private theorem exists_lintegral_section_le (hp : p ∈ elementaryWalsh ℱ t₀ W) :
    ∃ K : ℝ≥0, ∀ s ω, ∫⁻ y, ‖p.1 s y ω‖ₑ ^ 2 ∂ν ≤ K := by
  suffices h : ∃ K : ℝ≥0, ∀ s ω, eLpNorm (p.1 s · ω) 2 ν ≤ K by
    obtain ⟨K, hK⟩ := h
    refine ⟨K ^ 2, fun s ω ↦ ?_⟩
    have hm : Measurable (p.1 s · ω) :=
      ((isPredictableField hp).measurable_section ω).comp measurable_prodMk_left
    rw [← eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable, ENNReal.coe_pow]
    gcongr
    exact hK s ω
  induction hp using elementaryWalsh.induction_on with
  | step r r' _ a haC _ A hA hνA =>
    obtain ⟨C, hC⟩ := haC
    have hmem : MemLp (A.indicator (1 : E → ℝ)) 2 ν :=
      memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr hνA)
    refine ⟨C.toNNReal * (eLpNorm (A.indicator (1 : E → ℝ)) 2 ν).toNNReal, fun s ω ↦ ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hmem.eLpNorm_ne_top]
    refine (eLpNorm_const_smul_le (c := (Ioc r r').indicator 1 s * a ω)).trans ?_
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofNNReal_toNNReal, abs_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hC ω))
    by_cases hs : s ∈ Ioc r r' <;> simp [hs]
  | zero => exact ⟨0, fun s ω ↦ by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨K, hK⟩ := hp
    obtain ⟨L, hL⟩ := hq
    exact ⟨K + L, fun s ω ↦ (eLpNorm_add_le one_le_two).trans (add_le_add (hK s ω) (hL s ω))⟩
  | smul c p _ hp =>
    obtain ⟨K, hK⟩ := hp
    exact ⟨‖c‖₊ * K, fun s ω ↦
      (eLpNorm_const_smul_le (c := c)).trans (mul_le_mul_right (hK s ω) _)⟩

/-- Elementary integrands have finite energy at every sample point. -/
theorem fieldEnergy_lt_top [SFinite ν] (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy p.1 T ω < ∞ := by
  obtain ⟨K, hK⟩ := exists_lintegral_section_le hp
  refine (Measure.fieldEnergy_le_add_mul (zero_le (a := T))
    ((isPredictableField hp).measurable_section ω).aemeasurable (hK · ω)).trans_lt ?_
  simp [ENNReal.mul_lt_top]

/-- **Cutting off on a grid.** The elementary integrand is switched off at the first grid point
`j κ` at which its energy exceeds `δ`. Up to the time `k κ` this gives an elementary integral `q`,
which is the original one on the event where the energy up to `k κ` is at most `δ`. The energy
of `q` exceeds `δ` by at most the energy `K κ` of one step. -/
private theorem exists_mem_cutoff [SFinite ν] (hp : p ∈ elementaryWalsh ℱ t₀ W) {K : ℝ≥0}
    (hK : ∀ s ω, ∫⁻ y, ‖p.1 s y ω‖ₑ ^ 2 ∂ν ≤ K) (δ : ℝ≥0∞) (κ : ℝ≥0) (k : ℕ) :
    ∃ q ∈ elementaryWalsh ℱ t₀ W,
      (∀ t ω, k * κ ≤ t → ν.fieldEnergy p.1 (k * κ) ω ≤ δ → q.2 t ω = p.2 (k * κ) ω) ∧
      (∀ s y ω, k * κ < s → q.1 s y ω = 0) ∧
      ∀ ω, ∫⁻ z, ‖q.1 z.1 z.2 ω‖ₑ ^ 2 ∂nnvolume.prod ν ≤
        min (ν.fieldEnergy p.1 (k * κ) ω) (δ + K * κ) := by
  induction k with
  | zero =>
    exact ⟨0, zero_mem _, fun t ω _ _ ↦ by simp [snd_apply_zero hp], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, hval, hzero, hen⟩ := ih
    have hpm := isPredictableField hp
    set u := k * κ
    set v := ((k + 1 : ℕ) : ℝ≥0) * κ
    have huv : u ≤ v := mul_le_mul_left (by exact_mod_cast k.le_succ) κ
    have hsub : v - u = κ := by simp [u, v, add_mul]
    let F : Set Ω := {ω | ν.fieldEnergy p.1 u ω ≤ δ}
    have hF : MeasurableSet[ℱ u] F := hpm.measurable_fieldEnergy u measurableSet_Iic
    have hr := indicator_mul_mem hp huv (ξ := F.indicator fun _ ↦ 1)
      ((measurable_const : Measurable[ℱ u] fun _ ↦ (1 : ℝ)).indicator hF)
      ⟨1, fun ω ↦ by by_cases h : ω ∈ F <;> simp [h]⟩
    refine ⟨_, add_mem hq hr, fun t ω hvt hω ↦ ?_, fun s y ω hs ↦ ?_, fun ω ↦ ?_⟩
    · have hωF : ν.fieldEnergy p.1 u ω ≤ δ := (ν.monotone_fieldEnergy p.1 ω huv).trans hω
      simp [hval t ω (huv.trans hvt) hωF, F, hωF, hvt, huv.trans hvt]
    · simp [hzero s y ω (huv.trans_lt hs), hs.not_ge]
    · by_cases hωF : ω ∈ F
      · have hle : ∫⁻ z, ‖q.1 z.1 z.2 ω + (Ioc u v).indicator 1 z.1 * F.indicator 1 ω *
            p.1 z.1 z.2 ω‖ₑ ^ 2 ∂nnvolume.prod ν ≤
            ν.fieldEnergy p.1 v ω := by
          rw [← Measure.fieldEnergy_add_setLIntegral_prod p.1 huv]
          refine le_trans ?_ (add_le_add_left ((hen ω).trans (min_le_left _ _)) _)
          rw [← lintegral_indicator (measurableSet_Ioc.prod .univ),
            ← lintegral_add_left (((isPredictableField hq).measurable_section
              ω).eNorm.pow_const 2)]
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z.1 ∈ Ioc u v
          · simp [hz, hωF, hzero _ _ _ hz.1]
          · simp [hz]
        refine hle.trans (le_min le_rfl ?_)
        rw [← hsub]
        exact (Measure.fieldEnergy_le_add_mul huv (hpm.measurable_section ω).aemeasurable
          (hK · ω)).trans (add_le_add_left hωF _)
      · simpa [hωF] using ⟨(hen ω).trans ((min_le_left _ _).trans
          (ν.monotone_fieldEnergy p.1 ω huv)), (hen ω).trans (min_le_right _ _)⟩

/-- **The energy estimate.** The probability that an elementary integral is at least `ε` in absolute
value is bounded by `δ / ε²` plus the probability that the energy of the integrand exceeds `δ`. -/
theorem measure_abs_snd_apply_ge_le [SFinite ν] (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hp : p ∈ elementaryWalsh ℱ t₀ W) (T : ℝ≥0) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |p.2 T ω|} ≤
      ENNReal.ofReal (δ / ε ^ 2) + P {ω | ENNReal.ofReal δ < ν.fieldEnergy p.1 T ω} := by
  have := hW.isProbabilityMeasure
  -- the bound for a negative `δ` is the bound for `δ = 0`
  wlog hδ : 0 ≤ δ generalizing δ
  · have hδ₀ := (not_le.1 hδ).le
    simpa [ENNReal.ofReal_of_nonpos hδ₀,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hδ₀ (sq_nonneg ε))] using
      this 0 le_rfl
  obtain ⟨K, hK⟩ := exists_lintegral_section_le hp
  have hN (N : ℕ) : P {ω | ε ≤ |p.2 T ω|} ≤
      ENNReal.ofReal ((δ + K * (T / (N + 1))) / ε ^ 2) +
        P {ω | ENNReal.ofReal δ < ν.fieldEnergy p.1 T ω} := by
    obtain ⟨q, hq, hval, -, hen⟩ := exists_mem_cutoff hp hK (ENNReal.ofReal δ) (T / (N + 1)) (N + 1)
    have hT : ((N + 1 : ℕ) : ℝ≥0) * (T / (N + 1)) = T := by
      push_cast; exact mul_div_cancel₀ T (by positivity)
    rw [hT] at hval hen
    have hsub : {ω | ε ≤ |p.2 T ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖q.2 T ω‖ₑ ^ 2} ∪
        {ω | ENNReal.ofReal δ < ν.fieldEnergy p.1 T ω} := fun ω hω ↦ by
      by_cases h : ν.fieldEnergy p.1 T ω ≤ ENNReal.ofReal δ
      · left
        rw [mem_ofPred_eq, hval T ω le_rfl h, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 2)
      · exact .inr (not_le.1 h)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
    refine (meas_ge_le_lintegral_div
      ((measurable_snd_apply hW.toIsIsonormal hq T).eNorm.pow_const 2).aemeasurable
      (by simpa using hε.ne') ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), lintegral_enorm_snd_apply_sq hW hq]
    gcongr
    refine (lintegral_mono fun ω ↦ ?_).trans_eq
      ((lintegral_const (ENNReal.ofReal (δ + K * (T / (N + 1))))).trans (by simp))
    rw [Measure.fieldEnergy_def]
    refine (lintegral_mono' ?_ le_rfl).trans ((hen ω).trans ((min_le_right _ _).trans_eq ?_))
    · rw [Probability.timeMeasure_eq_nnvolume_restrict]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    · rw [ENNReal.ofReal_add hδ (by positivity), ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
      simp
  refine ge_of_tendsto' (x := atTop) ?_ hN
  refine (ENNReal.tendsto_ofReal ?_).add_const _
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    |>.const_mul (K : ℝ) |>.const_add δ).div_const (ε ^ 2)
  simpa using h

end elementaryWalsh

end TauCeti.WhiteNoise
