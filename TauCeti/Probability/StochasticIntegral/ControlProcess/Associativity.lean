/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Map
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
public import TauCeti.Probability.StochasticIntegral.SqNormIntegral
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.UniformConvergence
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.IntegralLimit
import TauCeti.Probability.Process.Stieltjes.Doleans

/-!
# Control processes of stochastic integrals and associativity

Let `A` be a control process of a process `X`, and let `S = ∫ V dX` be the limit of the elementary
integrals `Vₙ ●[B₂] X` of simple processes `Vₙ` which tend to `V` in the control seminorms of `A`.
Integrating a second time, against `S`, needs a control process of `S`. This file shows that
`A' = c (A + λ)` is one, where `λ_t = ∫_{(⊥, t]} ‖V‖² dA` is `TauCeti.sqNormIntegral A V` and `c` is
a bound for the norm of the bilinear map which multiplies the two integrands.

The reason is a change of variables. The Stieltjes measure of `A'` has the density `c (1 + ‖V‖²)`
with respect to `dA`, so that along each path the integral of `‖W V‖²` against `dA` is at most `c`
times the integral of `‖W‖²` against `dA'`. The summand `A` in `A'` is there for the other
factor of the control inequality: the left value of `A'` has to dominate that of `A`. If the
integral of a simple process `W` against `S` is the integral of the product `W V` against `X`, the
control inequality of `X` for `W V` gives that of `S` for `W`.

That identity is associativity. It is elementary when `V` is simple
(`TauCeti.SimpleProcess.integral_assoc`), and the general case follows by approximation. The
bilinear maps satisfy `B₁ (x, B₂ (y, z)) = B₄ (B₃ (x, y), z)`: the integrals against `X` are taken
for `B₂` and `B₄`, those against `S` for `B₁`, and `B₃` multiplies the integrands. For real
integrands all four maps are scalar multiplications, and `c = 1`.

The integral `S` enters the statements only through the convergence of `Vₙ ●[B₂] X`, so they apply
to every construction of the stochastic integral by approximation. Nothing has to be known about the
paths or the measurability of `S`.

## Main statements

* `TauCeti.IsControlIntegrable.setLIntegral_enorm_bilin_sq_le`: the pathwise inequality between the
  integral of `‖B₃ (W, V)‖²` against `dA` and that of `‖W‖²` against `dA'`.
* `TauCeti.IsControlIntegrable.bilin`: if `V` is integrable for `A` and `W` for `A'`, then
  `B₃ (W, V)` is integrable for `A`.
* `TauCeti.IsControlIntegrable.controlNormSq_bilin_le`: the squared control seminorm of `B₃ (W, V)`
  for `A` is at most that of `W` for `A'`.
* `TauCeti.IsControlIntegrable.isControlProcess_of_lintegral_iSup_le`: `A'` is a control process of
  `S` as soon as the maximal functions of the integrals of simple `W` against `S` are bounded by the
  control seminorms of `B₃ (W, V)` for `A`.
* `ContinuousLinearMap.IsControlProcess.integral`: `A'` is a control process of `V ●[B₂] X` for
  a simple process `V`.
* `ContinuousLinearMap.IsControlProcess.of_tendsto_integral`: `A'` is a control process of the limit
  `S` of the integrals `Vₙ ●[B₂] X`, if `Vₙ` tends to `V` in the control seminorms at stopping times
  which exhaust the time set.
* `ContinuousLinearMap.IsControlProcess.eLpNorm_iSup_integral_sub_integral_sq_le`: the distance
  between the integral of a simple `W` against `S` and that of a simple `Z` against `X` is at most
  the control seminorm of `Z - B₃ (W, V)`.
* `ContinuousLinearMap.IsControlProcess.ae_eq_of_tendsto_integral`: **associativity**. A limit of
  integrals against `S` with integrands tending to `W` and a limit of integrals against `X` with
  integrands tending to `B₃ (W, V)` are indistinguishable.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.4.

## Provenance

The control process `A'` and the statements `bilin`, `setLIntegral_enorm_bilin_sq_le`,
`controlNormSq_bilin_le` and `of_tendsto_integral` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Associativity.lean` by Rémy Degenne, declarations
`IsControlIntegrable.bilin`, `lintegral_bilin_le`, `controlNormSq_bilin_le` and
`isControlProcess_stochIntegral`. There the last one is stated for one fixed construction of the
stochastic integral, with values in Hilbert spaces. Here it is stated for limits of elementary
integrals, with values in normed spaces, and with a bound `c` of `‖B₃‖` in place of the norm.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E E' F G H J : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E' →L[ℝ] G →L[ℝ] H} {B₂ : E →L[ℝ] F →L[ℝ] G} {B₃ : E' →L[ℝ] E →L[ℝ] J}
  {B₄ : J →L[ℝ] F →L[ℝ] H} {A : ι → Ω → ℝ} {V : ι → Ω → E} {X : ι → Ω → F} {S : ι → Ω → G}
  {τ : Ω → WithTop ι} {c : ℝ}

/-! ### Products of integrands -/

namespace TauCeti.IsControlIntegrable

/-- Along each path, the integral of `‖B₃ (W, V)‖²` against `dA` is at most `c` times the integral
of `‖W‖²` against the Stieltjes measure of `c (A + ∫ ‖V‖² dA)`, for every bound `c` of `‖B₃‖`. No
measurability of `W` is needed. -/
theorem setLIntegral_enorm_bilin_sq_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c)
    (W : ι → Ω → E') (ω : Ω) (s : Set ι) :
    ∫⁻ t in s, ‖B₃ (W t ω) (V t ω)‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≤
      ENNReal.ofReal c * ∫⁻ t in s, ‖W t ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono fun t ↦ c * (A t ω + sqNormIntegral A V t ω)) := by
  by_cases hA : Monotone (A · ω) ∧ IsRightContinuous (A · ω)
  swap
  · simp [stieltjesMeasureOfMono_of_not hA]
  have hc0 : 0 ≤ c := (norm_nonneg B₃).trans hc
  have hfin := hV.lintegral_ne_top ω
  let g : ι → ℝ≥0∞ := fun t ↦ ‖V t ω‖ₑ ^ 2
  have hg : Measurable g := hV.isStronglyPredictable.measurable_enorm_sq_path
  -- the control on the right-hand side has the density `c (1 + ‖V‖²)` with respect to `dA`
  have h_meas : stieltjesMeasureOfMono (fun t ↦ c * (A t ω + sqNormIntegral A V t ω)) =
      ENNReal.ofReal c • (stieltjesMeasureOfMono (A · ω)).withDensity (1 + g) := by
    rw [stieltjesMeasureOfMono_const_mul hc0, withDensity_add_left measurable_one, withDensity_one,
      ← stieltjesMeasureOfMono_sqNormIntegral hfin]
    exact congrArg _ (hA.1.stieltjesMeasureOfMono_add hA.2 (monotone_sqNormIntegral hfin)
      (isRightContinuous_sqNormIntegral hfin))
  rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, restrict_withDensity' s,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_one.add hg)
      (ae_of_all _ fun t ↦ by simp [g]), smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  have h_norm : ‖B₃ (W t ω) (V t ω)‖ₑ ≤ ENNReal.ofReal c * ‖W t ω‖ₑ * ‖V t ω‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc0,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((B₃.le_opNorm₂ _ _).trans (by gcongr))
  calc ‖B₃ (W t ω) (V t ω)‖ₑ ^ 2
      ≤ (ENNReal.ofReal c * ‖W t ω‖ₑ * ‖V t ω‖ₑ) ^ 2 := by gcongr
    _ = ENNReal.ofReal c * (ENNReal.ofReal c * (g t * ‖W t ω‖ₑ ^ 2)) := by ring
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c * (((1 + g) * fun t ↦ ‖W t ω‖ₑ ^ 2) t)) := by
      gcongr
      exact mul_le_mul_left (a := ‖W t ω‖ₑ ^ 2) (le_add_of_nonneg_left (zero_le (a := (1 : ℝ≥0∞))))

/-- If `V` is integrable for the control `A`, and `W` for the control `c (A + ∫ ‖V‖² dA)` with
`‖B₃‖ ≤ c`, then the product `B₃ (W, V)` is integrable for `A`. -/
theorem bilin (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c) {W : ι → Ω → E'}
    (hW : IsControlIntegrable 𝓕 (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) W) :
    IsControlIntegrable 𝓕 A fun t ω ↦ B₃ (W t ω) (V t ω) where
  isStronglyPredictable := B₃.continuous₂.comp_stronglyMeasurable
    (hW.isStronglyPredictable.prodMk hV.isStronglyPredictable)
  lintegral_ne_top ω t := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW.lintegral_ne_top ω t))
    (hV.setLIntegral_enorm_bilin_sq_le hc W ω _)

/-- The squared control seminorm of the product `B₃ (W, V)` for `A` is at most that of `W` for the
control `c (A + ∫ ‖V‖² dA)`, if `‖B₃‖ ≤ c`. -/
theorem controlNormSq_bilin_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c) (P : Measure Ω)
    (τ : Ω → WithTop ι) (W : ι → Ω → E') :
    P.controlNormSq A τ (fun t ω ↦ B₃ (W t ω) (V t ω)) ≤
      P.controlNormSq (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) τ W := by
  have hc0 : 0 ≤ c := (norm_nonneg B₃).trans hc
  rw [Measure.controlNormSq_def, Measure.controlNormSq_def]
  refine lintegral_mono fun ω ↦ ?_
  refine (mul_le_mul_right (hV.setLIntegral_enorm_bilin_sq_le hc W ω _) _).trans ?_
  rw [← mul_assoc, mul_comm (leftValue A τ ω), ← leftValue_const_mul hc0]
  gcongr
  exact leftValue_mono fun t _ ↦ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sqNormIntegral_nonneg A V t ω)) hc0

/-- **A criterion for `c (A + ∫ ‖V‖² dA)` to be a control process.** Let `V` be integrable for an
adapted process `A` with nonnegative, nondecreasing and right-continuous paths, and let `‖B₃‖ ≤ c`.
If, strictly before every stopping time, the elementary integrals of the simple processes `W`
against `S` are bounded in `L²` by the control seminorms of `B₃ (W, V)` for `A`, then
`c (A + ∫ ‖V‖² dA)` is a control process of `S`. The hypothesis is the control inequality of an
integrator `X` such that the integral of `W` against `S` is that of `B₃ (W, V)` against `X`. -/
theorem isControlProcess_of_lintegral_iSup_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c)
    (hA : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ (W : SimpleProcess E' 𝓕) {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(W ●[B₁] S) t ω‖ₑ ^ 2 ∂P ≤
        P.controlNormSq A τ fun t ω ↦ B₃ (W t ω) (V t ω)) :
    B₁.IsControlProcess S (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P where
  adapted t := ((hA t).add (adapted_sqNormIntegral hA hA_mono hA_rc
    hV.isStronglyPredictable.isStronglyProgressive t)).const_mul c
  nonneg t ω := mul_nonneg ((norm_nonneg B₃).trans hc)
    (add_nonneg (hA_nonneg t ω) (sqNormIntegral_nonneg A V t ω))
  monotone ω := ((hA_mono ω).add (monotone_sqNormIntegral (hV.lintegral_ne_top ω))).const_mul
    ((norm_nonneg B₃).trans hc)
  isRightContinuous ω := ((hA_rc ω).add
    (isRightContinuous_sqNormIntegral (hV.lintegral_ne_top ω))).const_smul c
  lintegral_iSup_le W τ hτ := (h W hτ).trans (hV.controlNormSq_bilin_le hc P τ W)

end TauCeti.IsControlIntegrable

/-! ### The control seminorm as an `L²` seminorm -/

/-- The integrals `E[A_{τ-} ∫_{(⊥, τ)} f dA]` are the integrals of `f` for a measure on `ι × Ω`. -/
private theorem exists_measure_lintegral_eq [SFinite P] (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ν : Measure (ι × Ω), ∀ f : ι × Ω → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
  have hA_meas (t : ι) : Measurable (A t) := (hA t).mono (𝓕.le t) le_rfl
  have hK := measurable_stieltjesMeasureOfMono hA_meas hA_mono hA_rc
  have hL : AEMeasurable (leftValue A τ) P := by
    simp only [funext fun ω ↦ leftValue_def (A := A) (τ := τ) (ω := ω)]
    exact aemeasurable_iSup_lt (fun t ↦ (hA_meas t).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun ω t _ ↦ ((hA_rc ω).continuous_comp ENNReal.continuous_ofReal) t)
      fun t ↦ (𝓕.le t _ (hτ.measurableSet_gt t)).nullMeasurableSet
  let R : Set (ι × Ω) := {p | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}
  have hR : MeasurableSet R := (measurableSet_lt measurable_const measurable_fst).inter <|
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst)
      (hτ.measurable'.comp measurable_snd)
  refine ⟨((P.withDensity (leftValue A τ)).doleansMeasureOfMono A).restrict R, fun f hf ↦ ?_⟩
  have hf' : Measurable (R.indicator f) := hf.indicator hR
  have h_inner (ω : Ω) : ∫⁻ s, R.indicator f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) =
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) :=
    lintegral_indicator (measurable_prodMk_right hR) _
  have h_inner_meas : Measurable fun ω ↦
      ∫⁻ s, R.indicator f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) := by
    simp only [← stieltjesKernelOfMono_apply hK]
    exact hf'.lintegral_kernel_prod_left'
  rw [← lintegral_indicator hR, Measure.lintegral_doleansMeasureOfMono hK hf'.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hL h_inner_meas.aemeasurable]
  simp only [Pi.mul_apply, h_inner]

omit [CompactIccSpace ι] [NormedSpace ℝ E] in
/-- For the measure `ν` of `exists_measure_lintegral_eq`, the squared control seminorm is the square
of the seminorm of `L²(ν)`. -/
private theorem eLpNorm_two_sq_eq_controlNormSq {ν : Measure (ι × Ω)}
    (hν : ∀ f : ι × Ω → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂ν = ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P) (hV : StronglyMeasurable (uncurry V)) :
    eLpNorm (uncurry V) 2 ν ^ 2 = P.controlNormSq A τ V := by
  have h := lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero (hV.aestronglyMeasurable (μ := ν))
  rw [Nat.cast_ofNat] at h
  rw [← h, hν _ (hV.eNorm.pow_const 2), Measure.controlNormSq_def]
  rfl

omit [CompactIccSpace ι] [SecondCountableTopology ι] in
/-- A simple process is jointly measurable in time and outcome. -/
private theorem stronglyMeasurable_coe (U : SimpleProcess E 𝓕) :
    StronglyMeasurable (uncurry ⇑U) :=
  U.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod

/-- A sequence in `[0, ∞]` whose squares tend to `0` tends to `0`. -/
private theorem tendsto_zero_of_sq {u : ℕ → ℝ≥0∞} (hu : Tendsto (fun n ↦ u n ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hu (ε ^ 2) (ENNReal.pow_pos hε 2)] with n hn
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hn

omit [NormedSpace ℝ E] in
/-- If the squared control seminorms of `U n` and `U' n` tend to `0`, then so do those of
`U n - U' n`. -/
private theorem tendsto_controlNormSq_sub [SFinite P] (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hτ : IsStoppingTime 𝓕 τ) {U U' : ℕ → ι → Ω → E}
    (hU : ∀ n, StronglyMeasurable (uncurry (U n))) (hU' : ∀ n, StronglyMeasurable (uncurry (U' n)))
    (h : Tendsto (fun n ↦ P.controlNormSq A τ (U n)) atTop (𝓝 0))
    (h' : Tendsto (fun n ↦ P.controlNormSq A τ (U' n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.controlNormSq A τ (U n - U' n)) atTop (𝓝 0) := by
  obtain ⟨ν, hν⟩ := exists_measure_lintegral_eq (P := P) hA hA_mono hA_rc hτ
  simp only [← eLpNorm_two_sq_eq_controlNormSq hν (hU _),
    ← eLpNorm_two_sq_eq_controlNormSq hν (hU' _)] at h h'
  have h_add : Tendsto (fun n ↦
      (eLpNorm (uncurry (U n)) 2 ν + eLpNorm (uncurry (U' n)) 2 ν) ^ 2) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_pow 2).tendsto _).comp
      ((tendsto_zero_of_sq h).add (tendsto_zero_of_sq h'))
    rwa [add_zero, zero_pow two_ne_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_add (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← eLpNorm_two_sq_eq_controlNormSq hν (V := U n - U' n)
    (StronglyMeasurable.sub (hU n) (hU' n))]
  exact pow_le_pow_left (eLpNorm_sub_le one_le_two) 2

omit [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] [NormedSpace ℝ H] in
/-- If the maximal functions of `R n - Q n` strictly before `τ` tend to `0` in `L²`, then the
pointwise limits of `Q n` and `R n` strictly before `τ` are almost surely equal. -/
private theorem ae_eq_of_tendsto_eLpNorm_iSup {Q R : ℕ → ι → Ω → H} {Y Y' : ι → Ω → H}
    (h : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖R n t ω - Q n t ω‖ₑ) 2 P) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Tendsto (Q · t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Tendsto (R · t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y t ω = Y' t ω := by
  -- the seminorms are eventually finite, so that the maximal functions are eventually measurable
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const ENNReal.zero_lt_top)
  let g (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖R (n + N) t ω - Q (n + N) t ω‖ₑ
  have hg_meas (n : ℕ) : AEMeasurable (g n) P := by
    by_contra hn
    have := hN (n + N) (Nat.le_add_left N n)
    rw [eLpNorm_of_not_aestronglyMeasurable (mt AEStronglyMeasurable.aemeasurable hn)] at this
    exact this.ne rfl
  have h_zero : eLpNorm (fun ω ↦ liminf (g · ω) atTop) 2 P = 0 := by
    refine le_antisymm ((eLpNorm_le_liminf_of_ae_le_liminf hg_meas (.liminf hg_meas)
      (ae_of_all _ fun ω ↦ le_rfl)).trans_eq ?_) zero_le
    exact ((tendsto_add_atTop_iff_nat N).2 h).liminf_eq
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h_zero
  filter_upwards [h_zero, hY, hY'] with ω hω hYω hY'ω t ht
  have h_lim := (((hY'ω t ht).sub (hYω t ht)).eNorm).comp (tendsto_add_atTop_nat N)
  have h_le : ‖Y' t ω - Y t ω‖ₑ ≤ liminf (g · ω) atTop :=
    h_lim.liminf_eq.symm.trans_le <| liminf_le_liminf <| Eventually.of_forall fun n ↦
      le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦
        ‖R (n + N) t ω - Q (n + N) t ω‖ₑ) t ht
  rw [hω, Pi.zero_apply, nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at h_le
  exact h_le.symm

namespace ContinuousLinearMap.IsControlProcess

/-- **The control process of the integral of a simple process.** If `A` is a control process of
`X`, then `c (A + ∫ ‖V‖² dA)` is a control process of the elementary integral `V ●[B₂] X`, for every
bound `c` of `‖B₃‖`. No regularity of `X` is needed. -/
protected theorem integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c) (V : SimpleProcess E 𝓕) :
    B₁.IsControlProcess (V ●[B₂] X) (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P :=
  V.isControlIntegrable.isControlProcess_of_lintegral_iSup_le hc hA.adapted hA.nonneg hA.monotone
    hA.isRightContinuous fun W τ hτ ↦ by
      simpa only [SimpleProcess.integral_assoc h_assoc, SimpleProcess.coe_map₂] using
        hA.lintegral_iSup_le (SimpleProcess.map₂ B₃ W V) hτ

variable [SFinite P] {Vn : ℕ → SimpleProcess E 𝓕}

/-- **Associativity as an approximation inequality.** Let `A` be a control process of `X`, and let
`S` be the pointwise limit, strictly before the stopping time `τ`, of the integrals `Vₙ ●[B₂] X` of
simple processes which tend to `V` in the control seminorm at `τ`. For simple processes `W` and `Z`,
the maximal function strictly before `τ` of `Z ●[B₄] X - W ●[B₁] S` is bounded in `L²` by the
control seminorm of `Z - B₃ (W, V)`. The statement with `eLpNorm` contains the almost everywhere
measurability of this maximal function when the right-hand side is finite. -/
theorem eLpNorm_iSup_integral_sub_integral_sq_le (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hτ : IsStoppingTime 𝓕 τ)
    (hV : StronglyMeasurable (uncurry V))
    (hVn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω)))
    (W : SimpleProcess E' 𝓕) (Z : SimpleProcess J 𝓕) :
    eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
        ‖(Z ●[B₄] X) t ω - (W ●[B₁] S) t ω‖ₑ) 2 P ^ 2 ≤
      P.controlNormSq A τ (⇑Z - fun t ω ↦ B₃ (W t ω) (V t ω)) := by
  obtain ⟨ν, hν⟩ := exists_measure_lintegral_eq (P := P) hA.adapted hA.monotone
    hA.isRightContinuous hτ
  -- the control inequality is the maximal inequality in `L²` for the measure `ν`
  have h_max (U : SimpleProcess J 𝓕) :
      eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < τ ω}, ‖(U ●[B₄] X) t ω‖ₑ) 2 P ≤
        eLpNorm (uncurry ⇑U) 2 ν := by
    have h_meas : AEMeasurable
        (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(U ●[B₄] X) t ω‖ₑ) P :=
      aemeasurable_iSup_lt (fun t ↦ (U.aestronglyMeasurable_integral hX t).eNorm)
        (hX_rc.mono fun ω hω t _ ↦
          ((U.isRightContinuous_integral hω).continuous_comp continuous_eNorm) t)
        fun t ↦ (𝓕.le t _ (hτ.measurableSet_gt t)).nullMeasurableSet
    simp only [mem_ofPred_eq]
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      eLpNorm_two_sq_eq_controlNormSq hν (stronglyMeasurable_coe U),
      eLpNorm_two_sq_eq_lintegral_sq h_meas]
    simpa only [ENNReal.iSup_pow_of_ne_zero two_ne_zero] using hA.lintegral_iSup_le U hτ
  have h_lim : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(Vn n) - uncurry V) 2 ν) atTop (𝓝 0) :=
    tendsto_zero_of_sq <| hVn.congr fun n ↦
      (eLpNorm_two_sq_eq_controlNormSq hν (V := ⇑(Vn n) - V)
        (StronglyMeasurable.sub (stronglyMeasurable_coe (Vn n)) hV)).symm
  have h := SimpleProcess.eLpNorm_iSup_integral_sub_integral_le_of_assoc h_assoc one_le_two h_max
    (fun ω s t hts hs ↦ (WithTop.coe_le_coe.2 hts).trans_lt hs) h_lim
    (hS.mono fun ω hω t ht ↦ hω t ht) W Z
  simp only [mem_ofPred_eq] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  exact eLpNorm_two_sq_eq_controlNormSq hν (V := ⇑Z - fun t ω ↦ B₃ (W t ω) (V t ω))
    ((stronglyMeasurable_coe Z).sub <|
      B₃.continuous₂.comp_stronglyMeasurable ((stronglyMeasurable_coe W).prodMk hV))

/-- **The control process of a stochastic integral.** Let `A` be a control process of `X`, let `V`
be integrable for `A`, and let `Vₙ` be simple processes which tend to `V` in the control seminorms
at stopping times `ρ k` exhausting the time set. If `Vₙ ●[B₂] X` tends to `S` pointwise, almost
surely, then `c (A + ∫ ‖V‖² dA)` is a control process of `S`, for every bound `c` of `‖B₃‖`. -/
theorem of_tendsto_integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hV : IsControlIntegrable 𝓕 A V) {ρ : ℕ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k))
    (hρ_lim : ∀ᵐ ω ∂P, ∀ t : ι, ∀ᶠ k in atTop, (t : WithTop ι) < ρ k ω)
    (hVn : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω))) :
    B₁.IsControlProcess S (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P := by
  refine hV.isControlProcess_of_lintegral_iSup_le hc hA.adapted hA.nonneg hA.monotone
    hA.isRightContinuous fun W τ hτ ↦ ?_
  rcases eq_or_ne (P.controlNormSq A τ fun t ω ↦ B₃ (W t ω) (V t ω)) ∞ with h_top | h_top
  · exact h_top ▸ le_top
  -- the maximal functions of the integral strictly before the times `τ ∧ ρ k`
  let g (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ⨆ (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)), ‖(W ●[B₁] S) t ω‖ₑ
  have hg (k : ℕ) : eLpNorm (g k) 2 P ^ 2 ≤
      P.controlNormSq A τ fun t ω ↦ B₃ (W t ω) (V t ω) := by
    have h := hA.eLpNorm_iSup_integral_sub_integral_sq_le hX_rc hX h_assoc (hτ.min (hρ k))
      (hV.isStronglyPredictable.mono 𝓕.predictable_le_prod)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVn k) (fun _ ↦ zero_le)
        fun n ↦ Measure.controlNormSq_mono_right (ae_of_all _ fun ω ↦ min_le_right _ _) _)
      (hS.mono fun ω hω t _ ↦ hω t) W 0
    simp only [SimpleProcess.integral_zero_left, Pi.zero_apply, zero_sub, eNorm_neg,
      SimpleProcess.coe_zero] at h
    refine h.trans ?_
    refine (Measure.controlNormSq_mono_process (ae_of_all _ fun ω t _ _ ↦ ?_)).trans
      (Measure.controlNormSq_mono_right (ae_of_all _ fun ω ↦ min_le_left _ _) _)
    simp
  have hg_meas (k : ℕ) : AEMeasurable (g k) P := by
    by_contra h
    have := hg k
    rw [eLpNorm_of_not_aestronglyMeasurable (mt AEStronglyMeasurable.aemeasurable h)] at this
    exact h_top (top_le_iff.1 (by simpa using this))
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(W ●[B₁] S) t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun k ↦ g k ω ^ 2) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ_lim] with ω hω
        refine iSup₂_le fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω t] with k hk
        gcongr
        exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < min (τ ω) (ρ k ω)) ↦
          ‖(W ●[B₁] S) t ω‖ₑ) t (lt_min ht hk)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, g k ω ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun k ↦ (hg_meas k).pow_const 2
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans ((eLpNorm_two_sq_eq_lintegral_sq (hg_meas k)).symm.trans_le (hg k))

/-- **Associativity of the stochastic integral.** Let `A` be a control process of `X`, and let `S`
be the integral of `V` against `X`, as the limit of `Vₙ ●[B₂] X`. Strictly before the stopping time
`τ`, the integral `Y` of `W` against `S`, as the limit of `Wₙ ●[B₁] S`, is almost surely equal to
the integral `Y'` of the product `B₃ (W, V)` against `X`, as the limit of `Zₙ ●[B₄] X`. The simple
processes `Vₙ` and `Zₙ` tend to their limits in the control seminorm of `A` at `τ`, and `Wₙ` in that
of the control process `c (A + ∫ ‖V‖² dA)` of `S`. -/
theorem ae_eq_of_tendsto_integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hτ : IsStoppingTime 𝓕 τ) (hV : IsControlIntegrable 𝓕 A V)
    (hVn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω)))
    {W : ι → Ω → E'} (hW : StronglyMeasurable (uncurry W))
    {Wn : ℕ → SimpleProcess E' 𝓕} {Y : ι → Ω → H}
    (hWn : Tendsto (fun n ↦ P.controlNormSq (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) τ
      (⇑(Wn n) - W)) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Wn n ●[B₁] S) t ω) atTop (𝓝 (Y t ω)))
    {Zn : ℕ → SimpleProcess J 𝓕} {Y' : ι → Ω → H}
    (hZn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Zn n) - fun t ω ↦ B₃ (W t ω) (V t ω)))
      atTop (𝓝 0))
    (hY' : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Zn n ●[B₄] X) t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y t ω = Y' t ω := by
  have hV' : StronglyMeasurable (uncurry V) :=
    hV.isStronglyPredictable.mono 𝓕.predictable_le_prod
  have h_bilin {U : ι → Ω → E'} (hU : StronglyMeasurable (uncurry U)) :
      StronglyMeasurable (uncurry fun t ω ↦ B₃ (U t ω) (V t ω)) :=
    B₃.continuous₂.comp_stronglyMeasurable (hU.prodMk hV')
  have hW_meas (n : ℕ) : StronglyMeasurable (uncurry (⇑(Wn n) - W)) :=
    (stronglyMeasurable_coe (Wn n)).sub hW
  -- `Zn n - B₃ (Wn n) V = (Zn n - B₃ W V) - B₃ (Wn n - W) V`, and both terms tend to `0`
  have h_eq (n : ℕ) : (⇑(Zn n) - fun t ω ↦ B₃ (Wn n t ω) (V t ω)) =
      (⇑(Zn n) - fun t ω ↦ B₃ (W t ω) (V t ω)) - fun t ω ↦ B₃ ((⇑(Wn n) - W) t ω) (V t ω) := by
    ext t ω
    simp
  have h_lim : Tendsto (fun n ↦ P.controlNormSq A τ
      (⇑(Zn n) - fun t ω ↦ B₃ (Wn n t ω) (V t ω))) atTop (𝓝 0) := by
    simp only [h_eq]
    refine tendsto_controlNormSq_sub hA.adapted hA.monotone hA.isRightContinuous hτ
      (fun n ↦ (stronglyMeasurable_coe (Zn n)).sub (h_bilin hW)) (fun n ↦ h_bilin (hW_meas n))
      hZn ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWn (fun _ ↦ zero_le)
      fun n ↦ hV.controlNormSq_bilin_le hc P τ _
  refine ae_eq_of_tendsto_eLpNorm_iSup (tendsto_zero_of_sq ?_) hY hY'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun n ↦ hA.eLpNorm_iSup_integral_sub_integral_sq_le hX_rc hX h_assoc hτ hV' hVn hS (Wn n) (Zn n)

end ContinuousLinearMap.IsControlProcess
