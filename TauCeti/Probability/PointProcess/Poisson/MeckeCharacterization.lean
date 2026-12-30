/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.ExpNegBounds
import TauCeti.MeasureTheory.Integral.Bochner.ExpNeg
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Mecke

/-!
# The Mecke equation characterizes Poisson random measures

Let `Λ` be a measure on an arbitrary measurable space and `N` a random measure on it. If `N`
satisfies the Mecke equation `𝔼 ∫ f(x, N) N(dx) = ∫ 𝔼 f(x, N + δ_x) Λ(dx)` for all measurable
`f ≥ 0`, then `N` is a Poisson random measure with intensity `Λ`. For σ-finite `Λ` the converse is
`TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke`, and the equation characterizes
Poisson random measures. It is not assumed that `N` takes integer values.

For the proof, write `N(f) = ∫ f dN` for a measurable `f ≥ 0` with `∫ f dΛ < ∞`. The Mecke equation
for `(x, μ) ↦ f(x) exp (-t μ(f))` reads
`𝔼[N(f) exp (-t N(f))] = ∫ f exp (-t f) dΛ * 𝔼 exp (-t N(f))`.
So the Laplace transform `L(t) = 𝔼 exp (-t N(f))` satisfies `L' = -L ∫ f exp (-t f) dΛ` and
`L(0) = 1`, hence `L(1) = exp (-∫ (1 - exp (-f)) dΛ)`. This is the Laplace functional of a Poisson
random measure. If `∫ (1 - exp (-f)) dΛ < ∞`, the formula for `f` follows from that for the
truncations `min f n`; otherwise both sides vanish. The Laplace functional determines whether `N`
is a Poisson random measure.

## Main results

* `TauCeti.Probability.isPoissonRandomMeasure_of_mecke`: the Mecke equation implies that `N` is a
  Poisson random measure, for every measure `Λ`.
* `TauCeti.Probability.isPoissonRandomMeasure_iff_mecke`: the characterization for σ-finite `Λ`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27.
* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 6.15, p. 229.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- Let `π` be a probability measure and `ν` a measure with finite mean on `[0, ∞]`. If
`∫ y exp (-T y) dπ = ∫ y exp (-T y) dν * ∫ exp (-T y) dπ` for every `T`, then
`∫ exp (-y) dπ = exp (-∫ (1 - exp (-y)) dν)`. -/
private theorem lintegral_expNeg_eq_of_forall {π ν : Measure ℝ≥0∞} [IsProbabilityMeasure π]
    (hν : ∫⁻ y, y ∂ν ≠ ∞)
    (h : ∀ T : ℝ≥0∞, ∫⁻ y, y * ENNReal.expNeg (T * y) ∂π =
      (∫⁻ y, y * ENNReal.expNeg (T * y) ∂ν) * ∫⁻ y, ENNReal.expNeg (T * y) ∂π) :
    ∫⁻ y, ENNReal.expNeg y ∂π = ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν) := by
  have hπ : ∫⁻ y, y ∂π ≠ ∞ := by simpa [h 0] using (h 0).trans_ne (by simpa using hν)
  have hπfin : ∀ᵐ y ∂π, y ≠ ∞ := (ae_lt_top measurable_id hπ).mono fun _ h ↦ h.ne
  have hνfin : ∀ᵐ y ∂ν, y ≠ ∞ := (ae_lt_top measurable_id hν).mono fun _ h ↦ h.ne
  have hY := integrable_toReal_of_lintegral_ne_top aemeasurable_id' hπ
  have hF := integrable_toReal_of_lintegral_ne_top aemeasurable_id' hν
  have hY0 : 0 ≤ᵐ[π] fun y ↦ y.toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hF0 : 0 ≤ᵐ[ν] fun y ↦ y.toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  let C (t : ℝ) : ℝ := ∫ y, (1 - Real.exp (-(t * y.toReal))) ∂ν
  let D (t : ℝ) : ℝ := ∫ y, (1 - Real.exp (-(t * y.toReal))) ∂π
  have hD {t : ℝ} (ht : 0 ≤ t) :
      1 - D t = (∫⁻ y, ENNReal.expNeg (ENNReal.ofReal t * y) ∂π).toReal := by
    have hi := (integrable_const (1 : ℝ)).sub (hY.one_sub_exp_neg_mul hY0 ht)
    simp only [Pi.sub_def, sub_sub_cancel] at hi
    rw [← integral_exp_neg_toReal (by fun_prop)
      (hπfin.mono fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top)]
    simp only [D, integral_sub (integrable_const (1 : ℝ)) hi, integral_const, probReal_univ,
      one_smul, sub_sub_cancel, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
  -- `(1 - D t) * exp (C t)` has derivative `0` on `[0, ∞)`.
  have hderiv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t ↦ (1 - D t) * Real.exp (C t)) 0 (Ici 0) t := by
    convert ((hY.hasDerivWithinAt_integral_one_sub_exp_neg_mul hY0 t).const_sub 1).mul
      (hF.hasDerivWithinAt_integral_one_sub_exp_neg_mul hF0 t).exp using 1
    rw [integral_toReal_mul_exp_neg aemeasurable_id' hπfin ht, h, ENNReal.toReal_mul, ← hD ht,
      integral_toReal_mul_exp_neg aemeasurable_id' hνfin ht]
    ring
  have h1 := constant_of_has_deriv_right_zero
    (fun t ht ↦ ((hderiv t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t ht ↦ (hderiv t ht.1).mono (Ici_subset_Ici.2 ht.1)) 1 (right_mem_Icc.2 zero_le_one)
  have hI : ∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top hν (lintegral_mono ENNReal.one_sub_expNeg_le)
  have hC : C 1 = (∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν).toReal := by
    simpa [C] using integral_one_sub_exp_neg_toReal aemeasurable_id' hνfin
  have h2 : (∫⁻ y, ENNReal.expNeg y ∂π).toReal * Real.exp (C 1) = 1 := by
    have h0 := hD zero_le_one
    rw [ENNReal.ofReal_one] at h0
    simp only [one_mul] at h0
    rw [← h0, h1]
    simp [C, D]
  have h3 := ENNReal.ofReal_exp_mul_expNeg 0 hI
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, zero_sub, ← hC, Real.exp_neg,
    ← eq_inv_of_mul_eq_one_left h2, ENNReal.ofReal_toReal] at h3
  · exact h3.symm
  · exact ((lintegral_coe_expNeg_le_one _).trans_lt ENNReal.one_lt_top).ne

/-- The Mecke equation for `(x, μ) ↦ f(x) exp (-T μ(f))`. -/
private theorem lintegral_mul_expNeg_of_mecke
    (hM : ∀ f : X → Measure X → ℝ≥0∞, Measurable (uncurry f) →
      ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) (T : ℝ≥0∞) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) * ENNReal.expNeg (T * ∫⁻ x, f x ∂N ω) ∂P =
      (∫⁻ x, f x * ENNReal.expNeg (T * f x) ∂Λ) *
        ∫⁻ ω, ENNReal.expNeg (T * ∫⁻ x, f x ∂N ω) ∂P := by
  have h := hM (fun x ρ ↦ f x * ENNReal.expNeg (T * ∫⁻ y, f y ∂ρ)) (by
    have := Measure.measurable_lintegral hf
    simp only [uncurry_def]
    fun_prop)
  simp only [lintegral_mul_const _ hf, lintegral_add_measure, lintegral_dirac' _ hf, mul_add,
    ENNReal.expNeg_add, ENNReal.coe_mul] at h
  rw [h, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [← lintegral_const_mul']
  · exact lintegral_congr fun ω ↦ by ring
  · rcases eq_or_ne (f x) ∞ with hx | hx
    · simp [hx, hT]
    · exact ENNReal.mul_ne_top hx ENNReal.coe_ne_top

/-- If `g ≤ 1` has infinite integral over `Λ`, then the Mecke equation gives
`𝔼 exp (-∫ g dN) = 0`. -/
private theorem lintegral_expNeg_eq_zero_of_mecke [IsFiniteMeasure P]
    (hM : ∀ f : X → Measure X → ℝ≥0∞, Measurable (uncurry f) →
      ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ)
    {g : X → ℝ≥0∞} (hg1 : ∀ x, g x ≤ 1) (hgΛ : ∫⁻ x, g x ∂Λ = ∞) :
    ∫⁻ ω, ENNReal.expNeg (∫⁻ x, g x ∂N ω) ∂P = 0 := by
  obtain ⟨k, hk, hkg, hkΛ⟩ := exists_measurable_le_lintegral_eq Λ g
  have h := lintegral_mul_expNeg_of_mecke hM hk 1
  simp only [one_mul] at h
  have htop : ∫⁻ x, k x * ENNReal.expNeg (k x) ∂Λ = ∞ := by
    refine top_unique ?_
    calc ∞ = ∫⁻ x, k x * ENNReal.expNeg 1 ∂Λ := by
          rw [lintegral_mul_const _ hk, ← hkΛ, hgΛ, ENNReal.top_mul (by simp)]
      _ ≤ _ := lintegral_mono fun x ↦ by
          gcongr
          exact ENNReal.antitone_expNeg ((hkg x).trans (hg1 x))
  have hle : ∫⁻ ω, (∫⁻ x, k x ∂N ω) * ENNReal.expNeg (∫⁻ x, k x ∂N ω) ∂P ≤ ∫⁻ _, 1 ∂P :=
    lintegral_mono fun ω ↦ (ENNReal.mul_expNeg_le_one_sub_expNeg _).trans tsub_le_self
  rw [h, htop, lintegral_one] at hle
  have h0 : ∫⁻ ω, ENNReal.expNeg (∫⁻ x, k x ∂N ω) ∂P = 0 := by
    by_contra hne
    rw [ENNReal.top_mul hne] at hle
    exact measure_ne_top P _ (top_unique hle)
  refine le_antisymm ((lintegral_mono fun ω ↦ ?_).trans_eq h0) zero_le
  exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (lintegral_mono hkg))

/-- The Mecke equation gives the Laplace functional of a Poisson random measure. -/
private theorem laplaceFunctional_eq_of_mecke [IsProbabilityMeasure P] (hN : Measurable N)
    (hM : ∀ f : X → Measure X → ℝ≥0∞, Measurable (uncurry f) →
      ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N f =
      ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) := by
  rcases eq_or_ne (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) ∞ with hI | hI
  · -- Both sides vanish, since `1 - exp (-f) ≤ f`.
    rw [hI, ENNReal.expNeg_top, ENNReal.coe_zero, Measure.laplaceFunctional_def]
    refine le_antisymm ((lintegral_mono fun ω ↦ ?_).trans_eq
      (lintegral_expNeg_eq_zero_of_mecke hM (fun _ ↦ tsub_le_self) hI)) zero_le
    exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg
      (lintegral_mono fun x ↦ ENNReal.one_sub_expNeg_le _))
  -- Approximate `f` from below by `min f n`, whose integral is finite.
  have hg (n : ℕ) : Measurable fun x ↦ min (f x) n := hf.min measurable_const
  have hgΛ (n : ℕ) : ∫⁻ x, min (f x) n ∂Λ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hI) <|
      (lintegral_mono fun x ↦ ENNReal.min_natCast_le_mul_one_sub_expNeg (f x) n).trans_eq
        (lintegral_const_mul _ (by fun_prop))
  have hLg (n : ℕ) : P.laplaceFunctional N (fun x ↦ min (f x) n) =
      ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (min (f x) n) : ℝ≥0∞) ∂Λ) := by
    have hgN : Measurable fun ω ↦ ∫⁻ x, min (f x) n ∂N ω :=
      (Measure.measurable_lintegral (hg n)).comp hN
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hgN.aemeasurable).2 inferInstance
    have h := lintegral_expNeg_eq_of_forall (π := P.map fun ω ↦ ∫⁻ x, min (f x) n ∂N ω)
      (ν := Λ.map fun x ↦ min (f x) n)
      (by rw [lintegral_map measurable_id' (hg n)]; exact hgΛ n) fun T ↦ by
        rw [lintegral_map (by fun_prop) hgN, lintegral_map (by fun_prop) (hg n),
          lintegral_map (by fun_prop) hgN]
        exact lintegral_mul_expNeg_of_mecke hM (hg n) T
    rwa [lintegral_map (by fun_prop) hgN, lintegral_map (by fun_prop) (hg n),
      ← Measure.laplaceFunctional_def] at h
  have hmono : Monotone fun (n : ℕ) x ↦ min (f x) n := fun m n hmn x ↦
    min_le_min_left _ (by exact_mod_cast hmn)
  have hlim (x : X) : Tendsto (fun n : ℕ ↦ min (f x) n) atTop (𝓝 (f x)) := by
    simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  have hL := Measure.tendsto_laplaceFunctional_iSup (P := P) hN hg hmono
  rw [show (fun x ↦ ⨆ n : ℕ, min (f x) n) = f from
    funext fun x ↦ iSup_eq_of_tendsto (fun m n hmn ↦ hmono hmn x) (hlim x)] at hL
  refine tendsto_nhds_unique hL ?_
  have hcont : Continuous fun b : ℝ≥0∞ ↦ (ENNReal.expNeg b : ℝ≥0∞) := by fun_prop
  simp only [hLg]
  exact (hcont.tendsto _).comp (lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ by fun_prop)
    (ae_of_all _ fun x m n hmn ↦ ENNReal.monotone_one_sub_expNeg (hmono hmn x))
    (ae_of_all _ fun x ↦ ((ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
      hcont).continuousAt.tendsto.comp (hlim x)))

/-- **The Mecke equation implies that a random measure is Poisson.** Let `N` be a measurable random
measure on a probability space and `Λ` an arbitrary measure. If
`𝔼 ∫ f(x, N) N(dx) = ∫ 𝔼 f(x, N + δ_x) Λ(dx)` for every measurable `f ≥ 0`, then `N` is a Poisson
random measure with intensity `Λ`. -/
theorem isPoissonRandomMeasure_of_mecke [IsProbabilityMeasure P] (hN : Measurable N)
    (hM : ∀ f : X → Measure X → ℝ≥0∞, Measurable (uncurry f) →
      ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ) :
    IsPoissonRandomMeasure P N Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional hN fun _ hf ↦ laplaceFunctional_eq_of_mecke hN hM hf

/-- **The Mecke equation characterizes Poisson random measures.** Let `Λ` be σ-finite. A measurable
random measure `N` on a probability space is a Poisson random measure with intensity `Λ` exactly
when `𝔼 ∫ f(x, N) N(dx) = ∫ 𝔼 f(x, N + δ_x) Λ(dx)` for every measurable `f ≥ 0`. -/
theorem isPoissonRandomMeasure_iff_mecke [IsProbabilityMeasure P] (hN : Measurable N)
    [SigmaFinite Λ] :
    IsPoissonRandomMeasure P N Λ ↔
      ∀ f : X → Measure X → ℝ≥0∞, Measurable (uncurry f) →
        ∫⁻ ω, ∫⁻ x, f x (N ω) ∂N ω ∂P = ∫⁻ x, ∫⁻ ω, f x (N ω + Measure.dirac x) ∂P ∂Λ :=
  ⟨fun h _ hf ↦ h.lintegral_mecke hf, isPoissonRandomMeasure_of_mecke hN⟩

end TauCeti.Probability
