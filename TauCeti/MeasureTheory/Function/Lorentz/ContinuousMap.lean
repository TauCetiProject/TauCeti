/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz.Embedding
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.Lorentz.Distribution
import TauCeti.MeasureTheory.Function.Lorentz.MixedDomination
import TauCeti.MeasureTheory.Function.Lorentz.TailIntegral
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Continuous functions in `L^{p, 1}` and factorization of dominated operators

Let `K` be a compact space with a probability measure `μ`, and let `1 ≤ p < ∞`. A continuous
function `f : C(K, E)` has Lorentz gauge `‖f‖_{p, 1} ≤ p ‖f‖_∞`, so taking classes is a bounded
linear map `ContinuousMap.toLorentz p μ 𝕜 hp : C(K, E) →L[𝕜] Lorentz E p 1 μ`.

When `K` is a normal space and `μ` is weakly regular, continuous functions are dense in
`L^{p, 1}(μ; E)` (`ContinuousMap.toLorentz_denseRange`). A function of `L^{p, 1}` is
approximated by its truncations at large heights, by dominated convergence in the distribution
formula; a bounded function lies in `L^r` for `r = p + 1`, where continuous functions are dense,
and the probability-space embedding `‖·‖_{p, 1} / p ≤ L(p, r) ‖·‖_r` transfers the approximation
back to `L^{p, 1}`.

Consequently an operator `T` on `C(K, E)` with values in a Banach space and dominated by the
normalized Lorentz gauge, `‖T f‖ ≤ C ‖f‖_{p, 1} / p`, factors as `T = S ∘ J` through the class
map `J` into `L^{p, 1}(μ; E)`, with `‖S v‖ ≤ C ‖v‖_{p, 1} / p`, and the factor `S` is unique
(`ContinuousLinearMap.exists_comp_toLorentz_eq`, `ContinuousLinearMap.comp_toLorentz_injective`).
If moreover `C ≥ 0` and `K` or `E` is second countable, which makes the classes of continuous
functions in `L^r(μ; E)` available, restricting `S` to `L^r(μ; E) ⊆ L^{p, 1}(μ; E)` for
`p < r < ∞` extends `T` to `L^r` with norm at most `C * lorentzEmbeddingConstant p r`
(`ContinuousLinearMap.exists_comp_toLp_eq`). This is the factorization step of Pisier's theorem on
operators from `C(K)` into spaces of finite cotype.

Membership of continuous functions in `L^{p, 1}` and the comparison of the normalized Lorentz gauge
with the mixed norm `‖f‖₁ ^ (1 / p) ‖f‖_∞ ^ (1 - 1 / p)` hold for every finite measure.

## Main declarations

* `MeasureTheory.MemLp.exists_continuousMap_eLorentzNorm_sub_le`,
  `TauCeti.MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt`: approximation of functions of
  `L^r` and of `L^{p, 1}` by continuous functions in the gauge `‖·‖_{p, 1}`.
* `ContinuousMap.toLorentz`: the class map `C(K, E) →L[𝕜] L^{p, 1}(μ; E)`, and
  `ContinuousMap.toLorentz_denseRange`: its range is dense.
* `ContinuousMap.toReal_eLorentzNorm_div_le_integral_rpow_mul_norm_rpow`: the normalized Lorentz
  gauge of a continuous function is at most its mixed norm.
* `ContinuousLinearMap.forall_norm_apply_le_mul_eLorentzNorm_div_iff`: the normalized Lorentz
  and mixed bounds have the same admissible constants.
* `ContinuousLinearMap.exists_comp_toLorentz_eq`: factorization of a dominated operator through
  `L^{p, 1}(μ; E)`, unique by `ContinuousLinearMap.comp_toLorentz_injective`.
* `ContinuousLinearMap.exists_comp_toLp_eq`: its extension to `L^r(μ; E)` for `p < r < ∞`, when
  `K` or `E` is second countable.

## References

* G. Pisier, *Factorization of operators through `L_{p∞}` or `L_{p1}` and non-commutative
  generalizations*, Math. Ann. **276** (1986), 105–136.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2.b.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {K E : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure K}
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] {g : K → E}

/-- On a normal space with a weakly regular probability measure, a function of `L^r` is
approximated by continuous functions in the Lorentz gauge `‖·‖_{q, 1}`, for `0 < q < r` and
`1 < r < ∞`. -/
theorem _root_.MeasureTheory.MemLp.exists_continuousMap_eLorentzNorm_sub_le {q r : ℝ}
    (hq : 0 < q) (hqr : q < r) (hr : 1 < r) (hg : MemLp g (ENNReal.ofReal r) μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h : C(K, E), eLorentzNorm (g - ⇑h) (ENNReal.ofReal q) 1 μ ≤ ENNReal.ofReal ε := by
  have hL := lorentzEmbeddingConstant_pos hq hqr hr
  set δ := ε / (q * lorentzEmbeddingConstant q r)
  obtain ⟨h, hh, -⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 (by positivity : 0 < δ)).ne'
  refine ⟨h.toContinuousMap, ?_⟩
  have hemb := eLorentzNorm_div_le_lorentzEmbeddingConstant_mul_eLpNorm (f := g - ⇑h) (μ := μ)
    hq hqr hr
  rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top] at hemb
  refine hemb.trans ((mul_le_mul_left (mul_le_mul_right hh _) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [δ]
  field_simp

/-- On a normal space with a weakly regular probability measure, a function of
`L^{q, 1}` is approximated by continuous functions in the Lorentz gauge `‖·‖_{q, 1}`, for
`1 ≤ q < ∞`. -/
theorem MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt {q : ℝ} (hq : 1 ≤ q)
    (hg : MemLorentz g (ENNReal.ofReal q) 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C(K, E), eLorentzNorm (g - ⇑h) (ENNReal.ofReal q) 1 μ < ENNReal.ofReal ε := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- Cut `g` at a height `n` where the part above `n` is small in `‖·‖_{q, 1}`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, eLorentzNorm ({x | (n : ℝ≥0∞) < ‖g x‖ₑ}.indicator g)
      (ENNReal.ofReal q) 1 μ < ENNReal.ofReal (ε / 2) := by
    have h := MemLorentz.tendsto_eLorentzNorm_indicator_lt hq0 one_pos
      (by rwa [ENNReal.ofReal_one])
    rw [ENNReal.ofReal_one] at h
    exact ((tendsto_order.1 h).2 _ (by positivity)).exists
  set s := {x | (n : ℝ≥0∞) < ‖g x‖ₑ}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.eNorm
  -- The part of `g` below `n` is bounded, so it lies in `L^{q + 1}`.
  have hg₀ : MemLp (sᶜ.indicator g) (ENNReal.ofReal (q + 1)) μ := by
    refine MemLp.of_bound (hg.aestronglyMeasurable.indicator₀ hs.compl) n
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp [indicator_of_notMem (notMem_compl_iff.2 hx)]
    · rw [indicator_of_mem hx]
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (not_lt.1 hx)
  obtain ⟨h, hh⟩ := hg₀.exists_continuousMap_eLorentzNorm_sub_le hq0 (lt_add_one q) (by linarith)
    (half_pos hε)
  refine ⟨h, ?_⟩
  have hsplit : g - ⇑h = s.indicator g + (sᶜ.indicator g - ⇑h) := by
    rw [← add_sub_assoc, indicator_self_add_compl]
  calc _ ≤ eLorentzNorm (s.indicator g) (ENNReal.ofReal q) 1 μ +
        eLorentzNorm (sᶜ.indicator g - ⇑h) (ENNReal.ofReal q) 1 μ := by
        rw [hsplit]
        exact eLorentzNorm_one_add_le (by simpa using hq) _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_lt_of_le (hh.trans_lt ENNReal.ofReal_lt_top).ne hn hh
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end TauCeti

namespace ContinuousMap

open TauCeti

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure K}

/-- A continuous function on a compact space with a finite measure belongs to `L^{p, 1}` for every
finite exponent `p`. -/
theorem memLorentz_one [IsFiniteMeasure μ] (f : C(K, E)) (hp : p ≠ ∞) : MemLorentz f p 1 μ := by
  have h := memLorentz_indicator_const (q := 1) (μ := μ) nullMeasurableSet_univ ‖f‖ (.inl hp)
    eNorm_ne_top (measure_ne_top μ univ)
  rw [indicator_univ] at h
  exact h.of_le_eNorm (f.integrable μ).aestronglyMeasurable <| ae_of_all _ fun x ↦
    eNorm_le_iff_norm_le.2 ((f.norm_coe_le_norm x).trans_eq (norm_norm f).symm)

private theorem setLIntegral_measure_rpow_eq_eLorentzNorm_div [IsFiniteMeasure μ] (f : C(K, E))
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p.toReal) =
      eLorentzNorm f p 1 μ / p := by
  have h := eLorentzNorm_one_eq_lintegral_distribution (f.integrable μ).aestronglyMeasurable
    (ENNReal.toReal_pos hp₀ hp)
  rw [ENNReal.ofReal_toReal hp] at h
  exact (ENNReal.eq_div_iff hp₀ hp).2 h.symm

private theorem ofReal_integral_rpow_mul_norm_rpow [IsFiniteMeasure μ] (f : C(K, E)) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ENNReal.ofReal ((∫ t, ‖f t‖ ∂μ) ^ r * ‖f‖ ^ s) = (∫⁻ t, ‖f t‖ₑ ∂μ) ^ r * ‖f‖ₑ ^ s := by
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) hs,
    ofReal_integral_norm_eq_lintegral_eNorm (f.integrable μ), ofReal_norm]

/-- On a compact space with a finite measure, the normalized Lorentz gauge of a continuous
function is at most its mixed norm: `‖f‖_{p, 1} / p ≤ ‖f‖₁ ^ (1 / p) ‖f‖_∞ ^ (1 - 1 / p)` for
`1 ≤ p < ∞`. -/
theorem toReal_eLorentzNorm_div_le_integral_rpow_mul_norm_rpow [IsFiniteMeasure μ]
    [Fact (1 ≤ p)] (f : C(K, E)) (hp : p ≠ ∞) :
    (eLorentzNorm f p 1 μ).toReal / p.toReal ≤
      (∫ t, ‖f t‖ ∂μ) ^ (1 / p.toReal) * ‖f‖ ^ (1 - 1 / p.toReal) := by
  have hp₁ := p.dichotomy.resolve_left hp
  have he : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.2 (div_le_one_of_le₀ hp₁ (by positivity))
  rw [← ENNReal.toReal_div, ← setLIntegral_measure_rpow_eq_eLorentzNorm_div f
    (zero_lt_one.trans_le Fact.out).ne' hp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ofReal_integral_rpow_mul_norm_rpow f (by positivity) he]
  refine (setLIntegral_measure_rpow_le_lintegral_rpow_mul_essSup_rpow
    (f.integrable μ).aestronglyMeasurable.eNorm hp₁).trans ?_
  gcongr
  exact essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ eNorm_le_iff_norm_le.2 (f.norm_coe_le_norm x))

variable [IsProbabilityMeasure μ]

/-- On a compact probability space, a continuous function has Lorentz gauge
`‖f‖_{p, 1} ≤ p ‖f‖_∞` for every finite exponent `p`. -/
theorem eLorentzNorm_one_le (f : C(K, E)) (hp : p ≠ ∞) :
    eLorentzNorm f p 1 μ ≤ p * ‖f‖ₑ := by
  have hf := (f.integrable μ).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLorentzNorm_exponent_zero_left hf]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h := eLorentzNorm_div_le_eLpNorm_top (f := ⇑f) (μ := μ) hpos
  rw [ENNReal.ofReal_toReal hp, ENNReal.div_le_iff hp0 hp] at h
  refine h.trans ?_
  rw [mul_comm, eLpNorm_exponent_top hf]
  gcongr
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_of_all _ fun x ↦ eNorm_le_iff_norm_le.2 (f.norm_coe_le_norm x))

private theorem norm_toLorentz_le_aux (hp : p ≠ ∞) (f : C(K, E)) :
    ‖(f.memLorentz_one (μ := μ) hp).toLorentz f‖ ≤ p.toReal * ‖f‖ := by
  rw [Lorentz.norm_toLorentz]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp, ofReal_norm]
  exact f.eLorentzNorm_one_le hp

section toLorentz

variable (p μ) (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] [Fact (1 ≤ p)]

/-- The class of a continuous function on a compact probability space in `L^{p, 1}(μ; E)`, for
`1 ≤ p < ∞`, as a bounded linear map of norm at most `p`. -/
def toLorentz (hp : p ≠ ∞) : C(K, E) →L[𝕜] Lorentz E p 1 μ :=
  LinearMap.mkContinuous
    { toFun f := (f.memLorentz_one hp).toLorentz f
      map_add' f g := (f.memLorentz_one hp).toLorentz_add (g.memLorentz_one hp)
      map_smul' c f := (f.memLorentz_one hp).toLorentz_const_smul c }
    p.toReal (norm_toLorentz_le_aux hp)

variable {p μ 𝕜}

theorem coeFn_toLorentz (hp : p ≠ ∞) (f : C(K, E)) : toLorentz p μ 𝕜 hp f =ᵐ[μ] f :=
  (f.memLorentz_one hp).coeFn_toLorentz

@[simp]
theorem norm_toLorentz (hp : p ≠ ∞) (f : C(K, E)) :
    ‖toLorentz p μ 𝕜 hp f‖ = (eLorentzNorm f p 1 μ).toReal :=
  Lorentz.norm_toLorentz _

/-- The class map from continuous functions to `L^{p, 1}` has norm at most `p`. -/
theorem norm_toLorentz_le (hp : p ≠ ∞) (f : C(K, E)) :
    ‖toLorentz p μ 𝕜 hp f‖ ≤ p.toReal * ‖f‖ :=
  norm_toLorentz_le_aux hp f

/-- **Density of continuous functions in `L^{p, 1}`.** On a compact normal space with a weakly
regular probability measure, the classes of continuous functions are dense in `L^{p, 1}(μ; E)`
for `1 ≤ p < ∞`. -/
theorem toLorentz_denseRange [NormalSpace K] [BorelSpace K] [μ.WeaklyRegular] [NormedSpace ℝ E]
    (hp : p ≠ ∞) : DenseRange (toLorentz p μ 𝕜 hp : C(K, E) →L[𝕜] Lorentz E p 1 μ) := by
  have hq1 : 1 ≤ p.toReal := p.dichotomy.resolve_left hp
  rw [Metric.denseRange_iff]
  intro F ε hε
  have hF : MemLorentz F (ENNReal.ofReal p.toReal) 1 μ := by
    rw [ENNReal.ofReal_toReal hp]
    exact Lorentz.memLorentz F
  obtain ⟨h, hh⟩ := MemLorentz.exists_continuousMap_eLorentzNorm_sub_lt hq1 hF hε
  rw [ENNReal.ofReal_toReal hp] at hh
  refine ⟨h, ?_⟩
  rw [dist_eq_norm, Lorentz.norm_sub_eq, eLorentzNorm_congr_ae
    ((Filter.EventuallyEq.refl _ _).sub (coeFn_toLorentz hp h))]
  exact ENNReal.toReal_lt_of_lt_ofReal hh

variable [SecondCountableTopologyEither K E]

/-- For `1 ≤ p < r < ∞`, the class map `C(K, E) → L^{p, 1}(μ; E)` factors through `L^r(μ; E)`. -/
theorem toLorentz_comp_toLp [BorelSpace K] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p < r)
    (hr : r ≠ ∞) :
    (Lp.toLorentz 𝕜 hpr hr).comp (toLp (E := E) r μ 𝕜) = toLorentz p μ 𝕜 hpr.ne_top := by
  refine ContinuousLinearMap.ext fun f ↦ Lorentz.ext ?_
  filter_upwards [Lp.coeFn_toLorentz (𝕜 := 𝕜) hpr hr (toLp r μ 𝕜 f),
    coeFn_toLp (E := E) (𝕜 := 𝕜) (p := r) μ f, coeFn_toLorentz (𝕜 := 𝕜) (μ := μ) hpr.ne_top f]
    with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃]

end toLorentz

end ContinuousMap

namespace ContinuousLinearMap

open TauCeti ContinuousMap

/-- For continuous functions on a compact space with a finite measure, domination by the normalized
Lorentz gauge is equivalent to the mixed estimate with the same constant. This is the
real-norm form of `ContinuousLinearMap.forall_eNorm_apply_le_mul_setLIntegral_iff`, suitable
for extending an operator to `L^{p, 1}`. -/
theorem forall_norm_apply_le_mul_eLorentzNorm_div_iff {K E X 𝕜 : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : C(K, E) →L[𝕜] X) (μ : Measure K) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C) :
    (∀ f, ‖T f‖ ≤ C * ((eLorentzNorm f p 1 μ).toReal / p.toReal)) ↔
      ∀ f, ‖T f‖ ≤ C * (∫ t, ‖f t‖ ∂μ) ^ (1 / p.toReal) * ‖f‖ ^ (1 - 1 / p.toReal) := by
  simp_rw [mul_assoc]
  refine ⟨fun hT f ↦ (hT f).trans (mul_le_mul_of_nonneg_left
    (f.toReal_eLorentzNorm_div_le_integral_rpow_mul_norm_rpow hp) hC), fun hT f ↦ ?_⟩
  have hp₁ := p.dichotomy.resolve_left hp
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have he : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.2 (div_le_one_of_le₀ hp₁ (by positivity))
  have h := T.eNorm_apply_le_mul_setLIntegral_of_forall_le μ hp₁ (C := .ofReal C) (fun g ↦ by
    rw [mul_assoc, ← ofReal_integral_rpow_mul_norm_rpow g (by positivity) he,
      ← ENNReal.ofReal_mul hC, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hT g)) f
  rw [setLIntegral_measure_rpow_eq_eLorentzNorm_div f hp₀ hp] at h
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_div] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top (f.memLorentz_one hp).eLorentzNorm_ne_top hp₀)) h

variable {K E X 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [NormalSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure K}
  [IsProbabilityMeasure μ] [μ.WeaklyRegular] [NormedField 𝕜] [NormedSpace 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded operator on `L^{p, 1}(μ; E)` is determined by its values on continuous functions. -/
theorem comp_toLorentz_injective (hp : p ≠ ∞) :
    Function.Injective fun S : Lorentz E p 1 μ →L[𝕜] X ↦ S.comp (toLorentz p μ 𝕜 hp) :=
  fun S S' h ↦ DFunLike.coe_injective <| (toLorentz_denseRange (𝕜 := 𝕜) hp).equalizer
    S.continuous S'.continuous <| funext fun f ↦ congr($h f)

/-- **Factorization through `L^{p, 1}`.** Let `K` be a compact normal space with a weakly regular
probability measure `μ`, `1 ≤ p < ∞`, and `T` an operator on `C(K, E)` with values in a Banach
space that is dominated by the normalized Lorentz gauge: `‖T f‖ ≤ C ‖f‖_{p, 1} / p`. Then
`T = S ∘ J` for the class map `J : C(K, E) → L^{p, 1}(μ; E)` and an operator `S` with
`‖S v‖ ≤ C ‖v‖_{p, 1} / p`. The factor `S` is unique by
`ContinuousLinearMap.comp_toLorentz_injective`. -/
theorem exists_comp_toLorentz_eq [CompleteSpace X] (hp : p ≠ ∞) (T : C(K, E) →L[𝕜] X) {C : ℝ}
    (hT : ∀ f : C(K, E), ‖T f‖ ≤ C * ((eLorentzNorm f p 1 μ).toReal / p.toReal)) :
    ∃ S : Lorentz E p 1 μ →L[𝕜] X, S.comp (toLorentz p μ 𝕜 hp) = T ∧
      ∀ v, ‖S v‖ ≤ C * (‖v‖ / p.toReal) := by
  have hJ : ∀ f, ‖(T : C(K, E) →ₗ[𝕜] X) f‖ ≤
      C / p.toReal * ‖(toLorentz (E := E) p μ 𝕜 hp : C(K, E) →ₗ[𝕜] Lorentz E p 1 μ) f‖ := fun f ↦ by
    rw [coe_coe, coe_coe, norm_toLorentz]
    exact (hT f).trans_eq (by ring)
  refine ⟨(T : C(K, E) →ₗ[𝕜] X).extendOfNorm
    (toLorentz (E := E) p μ 𝕜 hp : C(K, E) →ₗ[𝕜] Lorentz E p 1 μ), ?_, ?_⟩
  · ext f
    exact LinearMap.extendOfNorm_eq (toLorentz_denseRange (𝕜 := 𝕜) hp) ⟨_, hJ⟩ f
  · intro v
    exact (LinearMap.norm_extendOfNorm_apply_le (toLorentz_denseRange (𝕜 := 𝕜) hp) _ hJ v).trans_eq
      (by ring)

variable [SecondCountableTopologyEither K E]

/-- **Extension to `L^r`.** Under the hypotheses of
`ContinuousLinearMap.exists_comp_toLorentz_eq` with `C ≥ 0`, and with `K` or `E` second countable,
for every `r` with `p < r < ∞` the operator `T` extends to `L^r(μ; E)` with norm at most
`C * lorentzEmbeddingConstant p r`. -/
theorem exists_comp_toLp_eq [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p < r) (hr : r ≠ ∞)
    (T : C(K, E) →L[𝕜] X) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ f : C(K, E), ‖T f‖ ≤ C * ((eLorentzNorm f p 1 μ).toReal / p.toReal)) :
    ∃ R : Lp E r μ →L[𝕜] X, R.comp (toLp r μ 𝕜) = T ∧
      ∀ f, ‖R f‖ ≤ C * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ := by
  obtain ⟨S, hST, hS⟩ := exists_comp_toLorentz_eq hpr.ne_top T hT
  have hq : 0 < p.toReal :=
    (ENNReal.toReal_pos_iff_ne_top p).2 hpr.ne_top
  refine ⟨S.comp (Lp.toLorentz 𝕜 hpr hr), by rw [comp_assoc, toLorentz_comp_toLp, hST],
    fun f ↦ ?_⟩
  calc ‖S (Lp.toLorentz 𝕜 hpr hr f)‖ ≤ C * (‖Lp.toLorentz 𝕜 hpr hr f‖ / p.toReal) := hS _
    _ ≤ C * (p.toReal * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ / p.toReal) := by
        gcongr
        exact Lp.norm_toLorentz_le hpr hr f
    _ = C * lorentzEmbeddingConstant p.toReal r.toReal * ‖f‖ := by
        field_simp

end ContinuousLinearMap
