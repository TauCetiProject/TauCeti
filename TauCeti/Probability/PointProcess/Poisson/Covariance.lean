/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Kernel.Finite
import TauCeti.Probability.PointProcess.Poisson.Dichotomy
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# The covariance of integrals against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`. For a function
`f` which is both integrable and square integrable against `Λ`, the integral `∫ f dN` is square
integrable, and for real such functions `f` and `g`

`Cov (∫ f dN, ∫ g dN) = ∫ f g dΛ`,

so in particular `Var (∫ f dN) = ∫ f² dΛ`. No σ-finiteness of `Λ` is needed.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral`: for almost
  everywhere measurable `p, q ≥ 0`, `𝔼[∫ p dN · ∫ q dN] = ∫ p q dΛ + ∫ p dΛ · ∫ q dΛ` in `ℝ≥0∞`.
* `TauCeti.Probability.IsPoissonRandomMeasure.memLp_two_integral`: `∫ f dN` is square
  integrable, for `f` with values in a real normed space.
* `TauCeti.Probability.IsPoissonRandomMeasure.integral_integral_mul_integral`: the mixed second
  moment `𝔼[∫ f dN · ∫ g dN] = ∫ f g dΛ + ∫ f dΛ · ∫ g dΛ`, for integrable `f`, `g` and `f g`.
* `TauCeti.Probability.IsPoissonRandomMeasure.covariance_integral`: the covariance formula.
* `TauCeti.Probability.IsPoissonRandomMeasure.variance_integral`: the variance formula.
* `TauCeti.Probability.IsPoissonRandomMeasure.covariance_measureReal`: the covariance of the counts
  of two sets of finite intensity is the intensity of their intersection.
* `TauCeti.Probability.IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral`: the compensated
  integral `∫ f dN - ∫ f dΛ` has the same `L²` seminorm as `f`.
* `TauCeti.Probability.IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral_sub`: the `L²(P)`
  distance between the compensated integrals of `f` and `g` is the `L²(Λ)` distance between `f` and
  `g`.

## Implementation notes

The mixed second moment of nonnegative functions is the Mecke equation
`TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke` applied to
`(x, μ) ↦ p x ∫ q dμ`: adding the point `x` to `N` adds `q x` to `∫ q dN`. The Mecke equation
needs a σ-finite intensity, and `Λ` restricted to the set where `p + q` does not vanish is
σ-finite when `∫ min (p, 1) dΛ` and `∫ min (q, 1) dΛ` are finite
(`TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`). When `∫ min (p, 1) dΛ` is
infinite, `∫ p dN` is almost surely infinite
(`TauCeti.Probability.IsPoissonRandomMeasure.ae_lintegral_eq_top`), and both sides are computed
directly. Signed functions are split into positive and negative parts, and functions which are
only almost everywhere strongly measurable are replaced by measurable versions: functions equal
`Λ`-almost everywhere have almost surely equal integrals against `N`
(`TauCeti.Probability.IsPoissonRandomMeasure.ae_integral_eq_of_ae_eq`). Square integrability of
a vector-valued `∫ f dN` follows from that of `∫ ‖f‖ dN`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1 (the Mecke equation) and Lemma 12.2 (the covariance).
* The real-valued case of `IsPoissonRandomMeasure.memLp_two_integral`,
  `IsPoissonRandomMeasure.covariance_integral` and `IsPoissonRandomMeasure.variance_integral`, for
  a σ-finite intensity and a measurable integrand, is formalized under the same names in PaperLib,
  file `PaperLib/Probability/StochasticGeometry/CampbellMecke/Covariance.lean` of
  `google-deepmind/formal-papers` at commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, released
  under the Apache 2.0 license. The proofs here are different: they use the Mecke equation on the
  set where the integrands do not vanish, and need no σ-finiteness.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TauCeti.Probability

/-! ### The second moment measure of a superposition of clusters -/

section SecondMoment

variable {Ω E S : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace S]
  {P : Measure Ω} {M : Ω → Measure E} {Θ : Measure E} {ν : Measure S} [SigmaFinite ν]
  {η : Kernel E S}

open _root_.ProbabilityTheory.Kernel

private theorem sigmaFinite_restrict_pos_windows (hν : Θ.bind η = ν) :
    SigmaFinite (Θ.restrict (⋃ n, {p | 0 < η p (spanningSets ν n)})) := by
  have hfin (n : ℕ) : SigmaFinite (Θ.restrict {p | 0 < η p (spanningSets ν n)}) := by
    have hn := measurableSet_spanningSets ν n
    refine sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top
      (η.measurable_coe hn).aemeasurable one_pos ?_
    simp_rw [ENNReal.rpow_one]
    rw [← Measure.bind_apply hn η.aemeasurable, hν]
    exact (measure_spanningSets_lt_top ν n).ne
  exact Measure.sigmaFinite_restrict_iUnion_of_sigmaFinite

/-- The second moment measure of a superposition of clusters, for a σ-finite intensity `Θ` and an
s-finite cluster kernel `η`. These two conditions are removed in `lintegral_prod_self`. -/
private theorem lintegral_prod_self_of_sigmaFinite [SigmaFinite Θ] [IsSFiniteKernel η]
    (hM : IsPoissonRandomMeasure P M Θ) (hν : Θ.bind η = ν) {C : Set (S × S)}
    (hC : MeasurableSet C) :
    ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ p, (η p).prod (η p) C ∂Θ + ν.prod ν C := by
  have := hM.isProbabilityMeasure
  have hηm : Measurable fun μ : Measure E ↦ μ.bind η := Measure.measurable_bind' η.measurable
  have hNm : Measurable fun ω ↦ (M ω).bind η := hηm.comp hM.measurable
  have hNν : P.bind (fun ω ↦ (M ω).bind η) = ν := by
    rw [← hν, ← hM.intensity_eq, Measure.intensity_def,
      Measure.bind_bind hM.measurable.aemeasurable η.aemeasurable]
  have hNw := ae_mem_windowFinite hNm.aemeasurable hNν
  have hηw := ae_mem_windowFinite η.aemeasurable hν
  -- The Mecke equation applies to the mass that the product of the cluster `η p` and the
  -- superposition of all clusters gives to `C`.
  let κ : Kernel (E × Measure E) (S × S) :=
    (η.comap Prod.fst measurable_fst) ×ₖ
      ((truncKernel ν).comap (fun p ↦ p.2.bind η) (hηm.comp measurable_snd))
  have hκ (p : E) {μ : Measure E} (h : μ.bind η ∈ windowFinite ν) :
      κ (p, μ) = (η p).prod (μ.bind η) := by
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply, truncKernel_apply h]
  have hleft : ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ ω, ∫⁻ p, κ (p, M ω) C ∂M ω ∂P := by
    refine lintegral_congr_ae (hNw.mono fun ω hω ↦ ?_)
    have : SFinite ((M ω).bind η) := truncKernel_apply hω ▸ inferInstance
    simp_rw [hκ _ hω, Measure.prod_apply hC]
    exact Measure.lintegral_bind η.aemeasurable (measurable_measure_prodMk_left hC).aemeasurable
  have hright : ∀ᵐ p ∂Θ, ∫⁻ ω, κ (p, M ω + Measure.dirac p) C ∂P =
      (η p).prod (η p) C + (η p).prod ν C := by
    filter_upwards [hηw] with p hp
    have h : ∀ᵐ ω ∂P, κ (p, M ω + Measure.dirac p) C =
        (η p).prod (η p) C + ∫⁻ y, η p ((fun x ↦ (x, y)) ⁻¹' C) ∂(M ω).bind η := by
      filter_upwards [hNw] with ω hω
      have : SFinite ((M ω).bind η) := truncKernel_apply hω ▸ inferInstance
      have hadd : (M ω + Measure.dirac p).bind η = η p + (M ω).bind η := by
        rw [Measure.bind_add η.aemeasurable, Measure.dirac_bind η.measurable, add_comm]
      rw [hκ p (hadd ▸ fun n ↦ ENNReal.add_lt_top.2 ⟨hp n, hω n⟩), hadd, Measure.prod_add,
        add_apply, Measure.prod_apply_symm (ν := (M ω).bind η) hC]
    rw [lintegral_congr_ae h, lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
      measure_univ,
      mul_one, Measure.prod_apply_symm (ν := ν) hC, ← hNν, Measure.lintegral_bind hNm.aemeasurable
        (measurable_measure_prodMk_right hC).aemeasurable]
  rw [hleft, hM.lintegral_mecke (f := fun p μ ↦ κ (p, μ) C) (κ.measurable_coe hC),
    lintegral_congr_ae hright, lintegral_add_left]
  · congr 1
    simp_rw [Measure.prod_apply hC]
    rw [← hν, Measure.lintegral_bind η.aemeasurable
      (measurable_measure_prodMk_left hC).aemeasurable]
  · simp_rw [← Kernel.prod_apply]
    exact (η ×ₖ η).measurable_coe hC

/-- **The second moment measure of a superposition of clusters**, for a Poisson random measure `M`
of intensity `Θ`: if the clusters `η p` superpose to a random measure with σ-finite intensity `ν`,
its second moment measure is `∫ η p ⊗ η p Θ(dp) + ν ⊗ ν`. -/
theorem IsPoissonRandomMeasure.lintegral_prod_self (hM : IsPoissonRandomMeasure P M Θ)
    (hν : Θ.bind η = ν)
    {C : Set (S × S)} (hC : MeasurableSet C) :
    ∫⁻ ω, ((M ω).bind η).prod ((M ω).bind η) C ∂P =
      ∫⁻ p, (η p).prod (η p) C ∂Θ + ν.prod ν C := by
  -- the truncated clusters form an s-finite kernel, and almost all clusters are not changed
  let ζ : Kernel E S := (truncKernel ν).comap η η.measurable
  have hζ : ∀ᵐ p ∂Θ, ζ p = η p := (ae_mem_windowFinite η.aemeasurable hν).mono fun p hp ↦ by
    rw [Kernel.comap_apply, truncKernel_apply hp]
  have hζν : Θ.bind ζ = ν := (Measure.bind_congr_right hζ).trans hν
  -- `Θ` is σ-finite on the set of points with a nonzero cluster
  let G (n : ℕ) : Set E := {p | 0 < ζ p (spanningSets ν n)}
  have hU : MeasurableSet (⋃ n, G n) := .iUnion fun n ↦
    measurableSet_lt measurable_const (ζ.measurable_coe (measurableSet_spanningSets ν n))
  have : SigmaFinite (Θ.restrict (⋃ n, G n)) := sigmaFinite_restrict_pos_windows hζν
  have hζ0 {p : E} (hp : p ∉ ⋃ q, G q) : ζ p = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← iUnion_spanningSets ν]
    refine measure_iUnion_null fun n ↦ by_contra fun h ↦ ?_
    exact hp (mem_iUnion.2 ⟨n, pos_iff_ne_zero.mpr h⟩)
  have hbind (μ : Measure E) : (μ.restrict (⋃ q, G q)).bind ζ = μ.bind ζ := by
    ext s hs
    rw [Measure.bind_apply hs ζ.aemeasurable, Measure.bind_apply hs ζ.aemeasurable,
      setLIntegral_eq_of_support_subset fun p hp ↦ by_contra fun h ↦ hp (by simp [hζ0 h])]
  have h := lintegral_prod_self_of_sigmaFinite (hM.restrict hU) ((hbind Θ).trans hζν) hC
  simp_rw [hbind] at h
  rw [setLIntegral_eq_of_support_subset fun p hp ↦ by_contra fun h ↦ hp (by simp [hζ0 h])] at h
  have hη : ∫⁻ p, (ζ p).prod (ζ p) C ∂Θ = ∫⁻ p, (η p).prod (η p) C ∂Θ :=
    lintegral_congr_ae (hζ.mono fun p hp ↦ by simp only [hp])
  rw [← hη, ← h]
  exact lintegral_congr_ae ((hM.ae_ae_of_ae hζ).mono fun ω hω ↦ by
    simp only [Measure.bind_congr_right hω])

end SecondMoment

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

section Lintegral

variable {p q : X → ℝ≥0∞}

/-- The mixed second moment of integrals of nonnegative functions against a Poisson random
measure with σ-finite intensity. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral_of_sigmaFinite
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) (hp : Measurable p) (hq : Measurable q) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  have := h.isProbabilityMeasure
  have hQ : Measurable fun μ : Measure X ↦ ∫⁻ y, q y ∂μ := Measure.measurable_lintegral hq
  have hNq : Measurable fun ω ↦ ∫⁻ y, q y ∂N ω := hQ.comp h.measurable
  have hmecke := h.lintegral_mecke (f := fun x μ ↦ p x * ∫⁻ y, q y ∂μ)
    ((hp.comp measurable_fst).mul (hQ.comp measurable_snd))
  simp only [lintegral_mul_const _ hp] at hmecke
  -- Adding the point `x` to `N` adds `q x` to `∫ q dN`.
  have hadd (x : X) :
      ∫⁻ ω, p x * ∫⁻ y, q y ∂(N ω + Measure.dirac x) ∂P = p x * (∫⁻ y, q y ∂Λ + q x) := by
    simp_rw [lintegral_add_measure, lintegral_dirac' x hq]
    rw [lintegral_const_mul _ (hNq.add_const _),
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      h.lintegral_lintegral hq.aemeasurable]
  rw [hmecke]
  simp_rw [hadd, mul_add]
  rw [lintegral_add_left (hp.mul_const _), lintegral_mul_const _ hp, add_comm]

/-- The mixed second moment of integrals of nonnegative functions against a Poisson random
measure, when `∫ min (p, 1) dΛ` is infinite: then `∫ p dN` is almost surely infinite. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral_of_eq_top
    (h : IsPoissonRandomMeasure P N Λ) (hq : Measurable q) (hinf : ∫⁻ x, min (p x) 1 ∂Λ = ∞) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  have hpΛ : ∫⁻ x, p x ∂Λ = ∞ :=
    top_le_iff.mp (hinf ▸ lintegral_mono fun x ↦ min_le_left _ _)
  have hNq : Measurable fun ω ↦ ∫⁻ y, q y ∂N ω :=
    (Measure.measurable_lintegral hq).comp h.measurable
  calc ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P = ∫⁻ ω, ∞ * ∫⁻ x, q x ∂N ω ∂P :=
        lintegral_congr_ae ((h.ae_lintegral_eq_top hinf).mono fun ω hω ↦ by simp only [hω])
    _ = ∞ * ∫⁻ x, q x ∂Λ := by
      rw [lintegral_const_mul _ hNq, h.lintegral_lintegral hq.aemeasurable]
    _ = ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
      rw [hpΛ]
      rcases eq_or_ne (∫⁻ x, q x ∂Λ) 0 with h0 | h0
      · have hpq : ∫⁻ x, p x * q x ∂Λ = 0 := by
          rw [lintegral_eq_zero_iff hq] at h0
          exact (lintegral_congr_ae (h0.mono fun x hx ↦ by simp [hx])).trans lintegral_zero
        rw [h0, hpq, mul_zero, add_zero]
      · rw [ENNReal.top_mul h0, add_top]

/-- The mixed second moment of integrals of nonnegative measurable functions against a Poisson
random measure. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hp : Measurable p) (hq : Measurable q) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  by_cases hpinf : ∫⁻ x, min (p x) 1 ∂Λ = ∞
  · exact h.lintegral_lintegral_mul_lintegral_of_eq_top hq hpinf
  by_cases hqinf : ∫⁻ x, min (q x) 1 ∂Λ = ∞
  · calc ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P
          = ∫⁻ ω, (∫⁻ x, q x ∂N ω) * ∫⁻ x, p x ∂N ω ∂P :=
            lintegral_congr fun ω ↦ mul_comm _ _
      _ = ∫⁻ x, q x * p x ∂Λ + (∫⁻ x, q x ∂Λ) * ∫⁻ x, p x ∂Λ :=
            h.lintegral_lintegral_mul_lintegral_of_eq_top hp hqinf
      _ = ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
            rw [mul_comm (∫⁻ x, q x ∂Λ), lintegral_congr fun x ↦ mul_comm (q x) (p x)]
  -- Otherwise `Λ` is σ-finite on the set where `p + q` does not vanish.
  have hp1 : Measurable fun x ↦ min (p x) 1 := hp.min measurable_const
  have hr : Measurable fun x ↦ min (p x) 1 + min (q x) 1 := hp1.add (hq.min measurable_const)
  have : SigmaFinite (Λ.restrict {x | 0 < min (p x) 1 + min (q x) 1}) :=
    sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top hr.aemeasurable one_pos (by
      simp_rw [ENNReal.rpow_one]
      rw [lintegral_add_left hp1]
      exact ENNReal.add_ne_top.mpr ⟨hpinf, hqinf⟩)
  have hpS : support p ⊆ {x | 0 < min (p x) 1 + min (q x) 1} := fun x hx ↦
    (lt_min (pos_iff_ne_zero.mpr hx) one_pos).trans_le le_self_add
  have hqS : support q ⊆ {x | 0 < min (p x) 1 + min (q x) 1} := fun x hx ↦
    (lt_min (pos_iff_ne_zero.mpr hx) one_pos).trans_le le_add_self
  have hpqS : support (fun x ↦ p x * q x) ⊆ {x | 0 < min (p x) 1 + min (q x) 1} := fun x hx ↦
    hpS (left_ne_zero_of_mul hx)
  have hS : MeasurableSet {x | 0 < min (p x) 1 + min (q x) 1} :=
    measurableSet_lt measurable_const hr
  have h' := (h.restrict hS).lintegral_lintegral_mul_lintegral_of_sigmaFinite hp hq
  simpa only [setLIntegral_eq_of_support_subset hpS, setLIntegral_eq_of_support_subset hqS,
    setLIntegral_eq_of_support_subset hpqS] using h'

/-- **The mixed second moment** of integrals of nonnegative functions against a Poisson random
measure: `𝔼[∫ p dN · ∫ q dN] = ∫ p q dΛ + ∫ p dΛ · ∫ q dΛ`, an identity in `ℝ≥0∞`. No
σ-finiteness of `Λ` and no finiteness of the integrals is needed. -/
theorem IsPoissonRandomMeasure.lintegral_lintegral_mul_lintegral
    (h : IsPoissonRandomMeasure P N Λ) (hp : AEMeasurable p Λ) (hq : AEMeasurable q Λ) :
    ∫⁻ ω, (∫⁻ x, p x ∂N ω) * ∫⁻ x, q x ∂N ω ∂P =
      ∫⁻ x, p x * q x ∂Λ + (∫⁻ x, p x ∂Λ) * ∫⁻ x, q x ∂Λ := by
  have hpq : (fun x ↦ p x * q x) =ᵐ[Λ] fun x ↦ hp.mk p x * hq.mk q x :=
    hp.ae_eq_mk.mul hq.ae_eq_mk
  rw [lintegral_congr_ae hpq, lintegral_congr_ae hp.ae_eq_mk, lintegral_congr_ae hq.ae_eq_mk,
    ← h.lintegral_lintegral_mul_lintegral_of_measurable hp.measurable_mk hq.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_ae_of_ae hp.ae_eq_mk, h.ae_ae_of_ae hq.ae_eq_mk] with ω hpω hqω
  rw [lintegral_congr_ae hpω, lintegral_congr_ae hqω]

end Lintegral

section Real

variable {f g : X → ℝ}

/-- The mixed second moment of the lower integrals of nonnegative measurable integrands, as the
extended real number of the real formula. -/
private theorem IsPoissonRandomMeasure.lintegral_lintegral_ofReal_mul
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf0 : 0 ≤ f) (hf₁ : Integrable f Λ)
    (hg : Measurable g) (hg0 : 0 ≤ g) (hg₁ : Integrable g Λ)
    (hfg : Integrable (fun x ↦ f x * g x) Λ) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂N ω) * ∫⁻ x, ENNReal.ofReal (g x) ∂N ω ∂P =
      ENNReal.ofReal (∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ) := by
  rw [h.lintegral_lintegral_mul_lintegral hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable]
  simp_rw [← ENNReal.ofReal_mul (hf0 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hfg (.of_forall fun x ↦ mul_nonneg (hf0 x) (hg0 x)),
    ← ofReal_integral_eq_lintegral_ofReal hf₁ (.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg₁ (.of_forall hg0),
    ← ENNReal.ofReal_mul (integral_nonneg hf0),
    ← ENNReal.ofReal_add (integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x))
      (mul_nonneg (integral_nonneg hf0) (integral_nonneg hg0))]

/-- For nonnegative measurable `f` and `g`, the product `∫ f dμ · ∫ g dμ` of Bochner integrals is
the real part of the product of the lower integrals of `ENNReal.ofReal ∘ f` and
`ENNReal.ofReal ∘ g`. -/
private theorem integral_mul_integral_eq_toReal {μ : Measure X} (hf : Measurable f)
    (hf0 : 0 ≤ f) (hg : Measurable g) (hg0 : 0 ≤ g) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ =
      ((∫⁻ x, ENNReal.ofReal (f x) ∂μ) * ∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hg0) hg.aestronglyMeasurable,
    ENNReal.toReal_mul]

/-- The product of the lower integrals of `ENNReal.ofReal ∘ f` and `ENNReal.ofReal ∘ g` against a
Poisson random measure is almost everywhere measurable. -/
private theorem IsPoissonRandomMeasure.aemeasurable_lintegral_mul_lintegral
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hg : Measurable g) :
    AEMeasurable (fun ω ↦
      (∫⁻ x, ENNReal.ofReal (f x) ∂N ω) * ∫⁻ x, ENNReal.ofReal (g x) ∂N ω) P :=
  (((Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable).mul
    ((Measure.measurable_lintegral hg.ennreal_ofReal).comp h.measurable)).aemeasurable

/-- The integrability of `∫ f dN · ∫ g dN` for nonnegative measurable integrands. -/
private theorem IsPoissonRandomMeasure.integrable_integral_mul_integral_of_nonneg
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf0 : 0 ≤ f) (hf₁ : Integrable f Λ)
    (hg : Measurable g) (hg0 : 0 ≤ g) (hg₁ : Integrable g Λ)
    (hfg : Integrable (fun x ↦ f x * g x) Λ) :
    Integrable (fun ω ↦ (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω) P := by
  rw [funext fun ω ↦ integral_mul_integral_eq_toReal (μ := N ω) hf hf0 hg hg0]
  refine integrable_toReal_of_lintegral_ne_top (h.aemeasurable_lintegral_mul_lintegral hf hg) ?_
  rw [h.lintegral_lintegral_ofReal_mul hf hf0 hf₁ hg hg0 hg₁ hfg]
  exact ENNReal.ofReal_ne_top

/-- The square integrability of `∫ f dN` for a nonnegative measurable integrand. -/
private theorem IsPoissonRandomMeasure.memLp_two_integral_of_nonneg
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf0 : 0 ≤ f)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) : MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P :=
  (memLp_two_iff_integrable_sq (h.integrable_integral hf₁).1).mpr (by
    simpa only [sq] using h.integrable_integral_mul_integral_of_nonneg hf hf0 hf₁ hf hf0 hf₁
      (hf₂.integrable_mul hf₂))

/-- The mixed second moment for nonnegative measurable integrands. -/
private theorem IsPoissonRandomMeasure.integral_integral_mul_integral_of_nonneg
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf0 : 0 ≤ f) (hf₁ : Integrable f Λ)
    (hg : Measurable g) (hg0 : 0 ≤ g) (hg₁ : Integrable g Λ)
    (hfg : Integrable (fun x ↦ f x * g x) Λ) :
    ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  rw [funext fun ω ↦ integral_mul_integral_eq_toReal (μ := N ω) hf hf0 hg hg0,
    integral_toReal (h.aemeasurable_lintegral_mul_lintegral hf hg)
    (by filter_upwards [h.ae_integrable hf₁, h.ae_integrable hg₁] with ω hfω hgω using
      ENNReal.mul_lt_top hfω.lintegral_lt_top hgω.lintegral_lt_top),
    h.lintegral_lintegral_ofReal_mul hf hf0 hf₁ hg hg0 hg₁ hfg,
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x))
      (mul_nonneg (integral_nonneg hf0) (integral_nonneg hg0)))]

/-- For `f` integrable against `Λ`, almost surely `∫ f dN = ∫ f⁺ dN - ∫ f⁻ dN`. -/
private theorem IsPoissonRandomMeasure.ae_integral_eq_sub (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) :
    (fun ω ↦ ∫ x, f x ∂N ω) =ᵐ[P]
      fun ω ↦ ∫ x, max (f x) 0 ∂N ω - ∫ x, max (-f x) 0 ∂N ω := by
  filter_upwards [h.ae_integrable hf₁] with ω hω
  simpa only [Real.coe_toNNReal'] using integral_eq_integral_pos_part_sub_integral_neg_part hω

/-- The mixed second moment for measurable integrands. -/
private theorem IsPoissonRandomMeasure.integral_integral_mul_integral_of_measurable
    (h : IsPoissonRandomMeasure P N Λ) (hf : Measurable f) (hf₁ : Integrable f Λ)
    (hg : Measurable g) (hg₁ : Integrable g Λ) (hfg : Integrable (fun x ↦ f x * g x) Λ) :
    ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  have hpos {u : X → ℝ} (hu : Measurable u) : Measurable fun x ↦ max (u x) 0 :=
    hu.max measurable_const
  have hneg {u : X → ℝ} (hu : Measurable u) : Measurable fun x ↦ max (-u x) 0 :=
    hu.neg.max measurable_const
  have h0 (u : X → ℝ) : 0 ≤ fun x ↦ max (u x) 0 := fun _ ↦ le_max_right _ _
  have h0' (u : X → ℝ) : 0 ≤ fun x ↦ max (-u x) 0 := fun _ ↦ le_max_right _ _
  -- Each product of a positive or negative part of `f` with one of `g` is dominated by `f g`.
  have hle (a : ℝ) : ‖max a 0‖ ≤ ‖a‖ := (Real.norm_of_nonneg (le_max_right _ _)).trans_le
    (max_le (Real.le_norm_self a) (norm_nonneg a))
  have hle' (a : ℝ) : ‖max (-a) 0‖ ≤ ‖a‖ := (hle (-a)).trans_eq (norm_neg a)
  have hdom {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v) (hu' : ∀ x, ‖u x‖ ≤ ‖f x‖)
      (hv' : ∀ x, ‖v x‖ ≤ ‖g x‖) : Integrable (fun x ↦ u x * v x) Λ :=
    hfg.mono (hu.mul hv).aestronglyMeasurable (.of_forall fun x ↦ by
      simpa only [norm_mul] using mul_le_mul (hu' x) (hv' x) (norm_nonneg _) (norm_nonneg _))
  have hpp' := hdom (hpos hf) (hpos hg) (fun x ↦ hle (f x)) fun x ↦ hle (g x)
  have hpn' := hdom (hpos hf) (hneg hg) (fun x ↦ hle (f x)) fun x ↦ hle' (g x)
  have hnp' := hdom (hneg hf) (hpos hg) (fun x ↦ hle' (f x)) fun x ↦ hle (g x)
  have hnn' := hdom (hneg hf) (hneg hg) (fun x ↦ hle' (f x)) fun x ↦ hle' (g x)
  -- The four products of positive and negative parts.
  have hboth {u v : X → ℝ} (hu : Measurable u) (hu0 : 0 ≤ u) (hu₁ : Integrable u Λ)
      (hv : Measurable v) (hv0 : 0 ≤ v) (hv₁ : Integrable v Λ)
      (huv : Integrable (fun x ↦ u x * v x) Λ) :=
    And.intro (h.integrable_integral_mul_integral_of_nonneg hu hu0 hu₁ hv hv0 hv₁ huv)
      (h.integral_integral_mul_integral_of_nonneg hu hu0 hu₁ hv hv0 hv₁ huv)
  obtain ⟨ipp, hpp⟩ := hboth (hpos hf) (h0 f) hf₁.pos_part (hpos hg) (h0 g) hg₁.pos_part hpp'
  obtain ⟨ipn, hpn⟩ := hboth (hpos hf) (h0 f) hf₁.pos_part (hneg hg) (h0' g) hg₁.neg_part hpn'
  obtain ⟨inp, hnp⟩ := hboth (hneg hf) (h0' f) hf₁.neg_part (hpos hg) (h0 g) hg₁.pos_part hnp'
  obtain ⟨inn, hnn⟩ := hboth (hneg hf) (h0' f) hf₁.neg_part (hneg hg) (h0' g) hg₁.neg_part hnn'
  have hFG : ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ ω, (∫ x, max (f x) 0 ∂N ω - ∫ x, max (-f x) 0 ∂N ω) *
        (∫ x, max (g x) 0 ∂N ω - ∫ x, max (-g x) 0 ∂N ω) ∂P :=
    integral_congr_ae ((h.ae_integral_eq_sub hf₁).mul (h.ae_integral_eq_sub hg₁))
  have hfg' : ∫ x, f x * g x ∂Λ = ∫ x, (max (f x) 0 - max (-f x) 0) *
      (max (g x) 0 - max (-g x) 0) ∂Λ := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
  have hΛ {u : X → ℝ} (hu : Integrable u Λ) :
      ∫ x, u x ∂Λ = ∫ x, max (u x) 0 ∂Λ - ∫ x, max (-u x) 0 ∂Λ := by
    simpa only [Real.coe_toNNReal'] using integral_eq_integral_pos_part_sub_integral_neg_part hu
  rw [hFG, integral_sub_mul_sub ipp ipn inp inn, hpp, hpn, hnp, hnn, hfg',
    integral_sub_mul_sub hpp' hpn' hnp' hnn', hΛ hf₁, hΛ hg₁]
  ring

/-- For `f` integrable and square integrable against the intensity `Λ` of a Poisson random
measure `N`, the integral `∫ f dN` is square integrable. Here `f` takes values in any real normed
space. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.memLp_two_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsPoissonRandomMeasure P N Λ) {f : X → E} (hf₁ : Integrable f Λ)
    (hf₂ : MemLp f 2 Λ) : MemLp (fun ω ↦ ∫ x, f x ∂N ω) 2 P := by
  have hff' := hf₁.1.ae_eq_mk
  -- `∫ f dN` is dominated by `∫ ‖f‖ dN`, for a measurable version of `f`.
  have hn := h.memLp_two_integral_of_nonneg hf₁.1.stronglyMeasurable_mk.norm.measurable
    (fun _ ↦ norm_nonneg _) (hf₁.congr hff').norm (hf₂.ae_eq hff').norm
  refine (hn.of_le (h.integrable_integral (hf₁.congr hff')).1 (.of_forall fun ω ↦ ?_)).ae_eq
    (h.ae_integral_eq_of_ae_eq hff').symm
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_integral_le_integral_norm _

/-- **The mixed second moment** of integrals against a Poisson random measure: for `f` and `g`
integrable against the intensity `Λ` with `f g` integrable,
`𝔼[∫ f dN · ∫ g dN] = ∫ f g dΛ + ∫ f dΛ · ∫ g dΛ`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.integral_integral_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hg₁ : Integrable g Λ) (hfg : Integrable (fun x ↦ f x * g x) Λ) :
    ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ x, f x * g x ∂Λ + (∫ x, f x ∂Λ) * ∫ x, g x ∂Λ := by
  have hff' := hf₁.1.ae_eq_mk
  have hgg' := hg₁.1.ae_eq_mk
  set f' := hf₁.1.mk f
  set g' := hg₁.1.mk g
  have hN : ∫ ω, (∫ x, f x ∂N ω) * ∫ x, g x ∂N ω ∂P =
      ∫ ω, (∫ x, f' x ∂N ω) * ∫ x, g' x ∂N ω ∂P :=
    integral_congr_ae ((h.ae_integral_eq_of_ae_eq hff').mul (h.ae_integral_eq_of_ae_eq hgg'))
  have hΛ : ∫ x, f x * g x ∂Λ = ∫ x, f' x * g' x ∂Λ := integral_congr_ae (hff'.mul hgg')
  rw [hN, hΛ, integral_congr_ae hff', integral_congr_ae hgg']
  exact h.integral_integral_mul_integral_of_measurable
    hf₁.1.stronglyMeasurable_mk.measurable (hf₁.congr hff')
    hg₁.1.stronglyMeasurable_mk.measurable (hg₁.congr hgg') (hfg.congr (hff'.mul hgg'))

/-- **The covariance of Poisson integrals**: for `f` and `g` integrable and square integrable
against the intensity `Λ` of a Poisson random measure `N`,
`Cov (∫ f dN, ∫ g dN) = ∫ f g dΛ`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.covariance_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) (hg₁ : Integrable g Λ) (hg₂ : MemLp g 2 Λ) :
    cov[fun ω ↦ ∫ x, f x ∂N ω, fun ω ↦ ∫ x, g x ∂N ω; P] = ∫ x, f x * g x ∂Λ := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_two_integral hf₁ hf₂) (h.memLp_two_integral hg₁ hg₂)]
  simp only [Pi.mul_apply]
  rw [h.integral_integral_mul_integral hf₁ hg₁ (hf₂.integrable_mul hg₂), h.integral_integral hf₁,
    h.integral_integral hg₁]
  ring

/-- **The variance of a Poisson integral**: for `f` integrable and square integrable against the
intensity `Λ` of a Poisson random measure `N`, `Var (∫ f dN) = ∫ f² dΛ`. No σ-finiteness of `Λ`
is needed. -/
theorem IsPoissonRandomMeasure.variance_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) :
    Var[fun ω ↦ ∫ x, f x ∂N ω; P] = ∫ x, f x ^ 2 ∂Λ := by
  rw [← covariance_self (h.memLp_two_integral hf₁ hf₂).aestronglyMeasurable.aemeasurable,
    h.covariance_integral hf₁ hf₂ hf₁ hf₂]
  simp only [sq]

/-- The real-valued count of a Poisson random measure on a measurable set is square integrable. On a
set of infinite intensity the count is almost surely infinite, and its real value is `0`. -/
theorem IsPoissonRandomMeasure.memLp_two_measureReal (h : IsPoissonRandomMeasure P N Λ) {A : Set X}
    (hA : MeasurableSet A) : MemLp (fun ω ↦ (N ω).real A) 2 P := by
  by_cases hΛA : Λ A = ∞
  · exact MemLp.zero.ae_eq ((h.ae_eq_top hA hΛA).mono fun ω hω ↦ by simp [measureReal_def, hω])
  have hi : Integrable (A.indicator (1 : X → ℝ)) Λ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hΛA)
  have hL : MemLp (A.indicator (1 : X → ℝ)) 2 Λ :=
    memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (.inr hΛA)
  simpa only [integral_indicator_one hA] using h.memLp_two_integral hi hL

/-- The covariance of the counts of a Poisson random measure on two measurable sets of finite
intensity is the intensity of their intersection. -/
theorem IsPoissonRandomMeasure.covariance_measureReal (h : IsPoissonRandomMeasure P N Λ)
    {A B : Set X} (hA : MeasurableSet A) (hΛA : Λ A ≠ ∞) (hB : MeasurableSet B) (hΛB : Λ B ≠ ∞) :
    cov[fun ω ↦ (N ω).real A, fun ω ↦ (N ω).real B; P] = Λ.real (A ∩ B) := by
  have hi {S : Set X} (hS : MeasurableSet S) (hΛS : Λ S ≠ ∞) :
      Integrable (S.indicator (1 : X → ℝ)) Λ :=
    (integrable_indicator_iff hS).2 (integrableOn_const hΛS)
  have hL {S : Set X} (hS : MeasurableSet S) (hΛS : Λ S ≠ ∞) :
      MemLp (S.indicator (1 : X → ℝ)) 2 Λ :=
    memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (.inr hΛS)
  have hcov := h.covariance_integral (hi hA hΛA) (hL hA hΛA) (hi hB hΛB) (hL hB hΛB)
  simp only [integral_indicator_one hA, integral_indicator_one hB] at hcov
  rw [hcov, ← integral_indicator_one (hA.inter hB), inter_indicator_one]
  simp only [Pi.mul_apply]

/-- **The compensated Poisson integral is an `L²` isometry**: for `f` integrable and square
integrable against the intensity `Λ` of a Poisson random measure `N`, the `L²(P)` seminorm of
`∫ f dN - ∫ f dΛ` is the `L²(Λ)` seminorm of `f`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf₁ : Integrable f Λ) (hf₂ : MemLp f 2 Λ) :
    eLpNorm (fun ω ↦ ∫ x, f x ∂N ω - ∫ x, f x ∂Λ) 2 P = eLpNorm f 2 Λ := by
  have := h.isProbabilityMeasure
  have hN := h.memLp_two_integral hf₁ hf₂
  have hsub : MemLp (fun ω ↦ ∫ x, f x ∂N ω - ∫ x, f x ∂Λ) 2 P := hN.sub (memLp_const _)
  rw [hsub.eLpNorm_two_eq_ofReal_sqrt_integral, hf₂.eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← h.variance_integral hf₁ hf₂, variance_eq_integral hN.aestronglyMeasurable.aemeasurable,
    h.integral_integral hf₁]

/-- **The `L²` distance between compensated Poisson integrals.** For `f` and `g` integrable against
the intensity `Λ` of a Poisson random measure `N`, with `f - g` square integrable, the `L²(P)`
distance between `∫ f dN - ∫ f dΛ` and `∫ g dN - ∫ g dΛ` is the `L²(Λ)` distance between `f` and
`g`. Neither `f` nor `g` needs to be square integrable. -/
theorem IsPoissonRandomMeasure.eLpNorm_two_integral_sub_integral_sub
    (h : IsPoissonRandomMeasure P N Λ) (hf : Integrable f Λ) (hg : Integrable g Λ)
    (hfg : MemLp (f - g) 2 Λ) :
    eLpNorm ((fun ω ↦ ∫ x, f x ∂N ω - ∫ x, f x ∂Λ) - fun ω ↦ ∫ x, g x ∂N ω - ∫ x, g x ∂Λ) 2 P =
      eLpNorm (f - g) 2 Λ := by
  rw [← h.eLpNorm_two_integral_sub_integral (hf.sub hg) hfg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.ae_integrable hf, h.ae_integrable hg] with ω hfω hgω
  rw [integral_sub' hfω hgω, integral_sub' hf hg, Pi.sub_apply]
  ring

end Real

end TauCeti.Probability
