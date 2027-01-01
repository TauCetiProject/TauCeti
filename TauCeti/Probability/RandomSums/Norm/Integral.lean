/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Random sums of integrals

For finitely many integrable functions `fᵢ` on a measure space with values in a normed space,
the random norm of the tuple of their integrals is at most the integral of the random norms of
their values:

`‖∑ᵢ zᵢ • ∫ fᵢ dμ‖_{Lᵖ} ≤ ∫ ‖∑ᵢ zᵢ • fᵢ(t)‖_{Lᵖ} dμ(t)`

(`MeasureTheory.Measure.lawNorm_integral_le_lintegral_lawNorm`), for every moment
`1 ≤ p ≤ ∞` and every σ-finite coefficient law. This is Minkowski's integral inequality
(`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`) applied to the random sum
`(z, t) ↦ ∑ᵢ zᵢ • fᵢ(t)`, whose integral in `t` is the random sum of the integrals.
At infinity, continuity in the coefficients gives a bound on the support of their law.
The measure of integration is arbitrary: the finitely many integrable functions vanish almost
everywhere off a set on which it is σ-finite, so the inequality follows by restriction to that set.

For symmetric laws the inequality also bounds random sums of integral means, with a separate set or
weight for each `i`. Here the functions need not be integrable: a function that is not integrable
has integral zero by convention, and deleting an entry does not increase the random norm.

* `MeasureTheory.Measure.lawNorm_setIntegral_le_lintegral_lawNorm`: for a σ-finite law invariant
  under negation, `‖∑ᵢ zᵢ • ∫_{sᵢ} fᵢ dμ‖_{Lᵖ} ≤ ∫ ‖∑ᵢ zᵢ • fᵢ(t)‖_{Lᵖ} dμ(t)`.
* `MeasureTheory.Measure.lawNorm_integral_smul_le_lintegral_mul_lawNorm`: for a field-symmetric
  probability law and weights with a common majorant `‖φᵢ(t)‖ ≤ M(t)`,
  `‖∑ᵢ zᵢ • ∫ φᵢ • fᵢ dμ‖_{Lᵖ} ≤ ∫ M(t) ‖∑ᵢ zᵢ • fᵢ(t)‖_{Lᵖ} dμ(t)`, by the contraction principle.
* `MeasureTheory.Measure.lawNorm_integral_smul_le_mul_lintegral_lawNorm`: the case of a constant
  majorant `M`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [SigmaFinite ν] {p : ℝ≥0∞}

/-- **Minkowski's integral inequality for random sums.** For finitely many integrable functions
`fᵢ` on an arbitrary measure space and a moment `1 ≤ p ≤ ∞`, the random norm of the tuple of
integrals `∫ fᵢ dμ` is at most the integral of the random norms of the tuples of values `fᵢ(t)`.
The coefficient law `ν` is an arbitrary σ-finite measure. -/
theorem lawNorm_integral_le_lintegral_lawNorm (hp : 1 ≤ p)
    {f : ι → Ω → E} (hf : ∀ i, Integrable (f i) μ) :
    ν.lawNorm p (fun i ↦ ∫ t, f i t ∂μ) ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  -- Restrict to a common σ-finite support of the integrable functions.
  have hg : MemLp (fun t i ↦ f i t) 1 μ :=
    memLp_pi_iff.2 fun i ↦ memLp_one_iff_integrable.2 (hf i)
  obtain ⟨s, hs, hzero, hσ⟩ :=
    (hg.aefinStronglyMeasurable ENNReal.one_ne_top).exists_set_sigmaFinite
  have h0 (i : ι) : ∀ᵐ t ∂μ, t ∉ s → f i t = 0 := by
    filter_upwards [(ae_restrict_iff' hs.compl).1 hzero] with t ht hts
    exact congrFun (ht hts) i
  have := hσ
  calc ν.lawNorm p (fun i ↦ ∫ t, f i t ∂μ)
      = ν.lawNorm p (fun i ↦ ∫ t in s, f i t ∂μ) := by
        simp only [setIntegral_eq_integral_of_ae_compl_eq_zero (h0 _)]
    _ ≤ ∫⁻ t in s, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
      -- The random sum of the integrals is the integral of the random sum.
      have hsum (z : ι → 𝕜) :
          ∑ i, z i • ∫ t in s, f i t ∂μ = ∫ t in s, ∑ i, z i • f i t ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ (hf i).restrict.fun_smul (z i)]
        simp only [integral_smul]
      have hF : AEStronglyMeasurable (Function.uncurry fun (z : ι → 𝕜) t ↦ ∑ i, z i • f i t)
          ((Measure.pi fun _ : ι ↦ ν).prod (μ.restrict s)) :=
        TauCeti.aestronglyMeasurable_sum_smul_prod (fun i (z : ι → 𝕜) ↦ z i) f
          (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable)
          fun i ↦ (hf i).restrict.aestronglyMeasurable
      simp only [lawNorm_def, hsum]
      exact TauCeti.eLpNorm_integral_le_lintegral_eLpNorm
        (Measure.pi fun _ : ι ↦ ν).support_mem_ae hF (fun _ ↦ by fun_prop) hp
    _ ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := setLIntegral_le_lintegral _ _

omit [IsScalarTower ℝ 𝕜 E]

/-- **Random sums of integrals over sets.** For finitely many functions `fᵢ` on an arbitrary
measure space, null measurable sets `sᵢ`, a σ-finite coefficient law invariant under negation and
`1 ≤ p ≤ ∞`, the random norm of the tuple of integrals `∫ t in sᵢ, fᵢ t ∂μ` is at most the integral
over the whole space of the random norms of the tuples of values `fᵢ(t)`. The functions need not
be integrable. -/
theorem lawNorm_setIntegral_le_lintegral_lawNorm [ν.IsNegInvariant] (hp : 1 ≤ p)
    (f : ι → Ω → E) {s : ι → Set Ω} (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ν.lawNorm p (fun i ↦ ∫ t in s i, f i t ∂μ) ≤ ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  classical
  have := ContinuousSMul.isScalarTower_real 𝕜 E
  -- If `fᵢ` is not integrable on `sᵢ`, its integral is zero, and `sᵢ` can be replaced by `∅`.
  let r (i : ι) : Set Ω := if IntegrableOn (f i) (s i) μ then s i else ∅
  have hr (i : ι) : NullMeasurableSet (r i) μ ∧ IntegrableOn (f i) (r i) μ ∧
      ∫ t in s i, f i t ∂μ = ∫ t in r i, f i t ∂μ := by
    by_cases h : IntegrableOn (f i) (s i) μ
    · simp [r, h, hs i]
    · simp [r, h, integral_undef h]
  simp only [(hr _).2.2, ← integral_indicator₀ (hr _).1]
  refine (lawNorm_integral_le_lintegral_lawNorm hp fun i ↦
    (integrable_indicator_iff₀ (hr i).1).2 (hr i).2.1).trans (lintegral_mono fun t ↦ ?_)
  -- At each point `t` the vectors with `t ∉ rᵢ` are deleted.
  exact lawNorm_indicator_le hp {i | t ∈ r i} fun i ↦ f i t

omit [SigmaFinite ν] in
/-- **Random sums of integrals against dominated weights.** For finitely many functions `fᵢ` on an
arbitrary measure space, weights `φᵢ` with a common majorant `‖φᵢ(t)‖ ≤ M(t) < ∞` almost
everywhere, a field-symmetric probability law of the coefficients and `1 ≤ p ≤ ∞`, the random norm
of the tuple of integrals `∫ φᵢ • fᵢ dμ` is at most the integral of `M(t)` times the random norm of
the tuple of values `fᵢ(t)`. None of the functions need be measurable, and the products need not be
integrable. -/
theorem lawNorm_integral_smul_le_lintegral_mul_lawNorm [IsProbabilityMeasure ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (f : ι → Ω → E) {φ : ι → Ω → 𝕜} {M : Ω → ℝ≥0}
    (hφ : ∀ i, ∀ᵐ t ∂μ, ‖φ i t‖ ≤ M t) :
    ν.lawNorm p (fun i ↦ ∫ t, φ i t • f i t ∂μ) ≤ ∫⁻ t, M t * ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  have := hν.isNegInvariant
  have h := lawNorm_setIntegral_le_lintegral_lawNorm (ν := ν) (μ := μ) hp
    (fun i t ↦ φ i t • f i t) fun _ ↦ nullMeasurableSet_univ
  simp only [setIntegral_univ] at h
  -- The contraction principle removes the weights at almost every point.
  refine h.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_all_iff.2 hφ] with t ht
    using lawNorm_smul_le_of_forall_norm_le hν hp ht fun i ↦ f i t

omit [SigmaFinite ν] in
/-- **Random sums of integrals against bounded weights.** For finitely many functions `fᵢ` on an
arbitrary measure space, weights `φᵢ` with `‖φᵢ‖ ≤ M` almost everywhere, a field-symmetric
probability law of the coefficients and `1 ≤ p ≤ ∞`, the random norm of the tuple of integrals
`∫ φᵢ • fᵢ dμ` is at most `M` times the integral of the random norms of the tuples of values
`fᵢ(t)`. Neither the weights nor the functions need be measurable, and the products need not be
integrable. -/
theorem lawNorm_integral_smul_le_mul_lintegral_lawNorm [IsProbabilityMeasure ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (f : ι → Ω → E) {φ : ι → Ω → 𝕜} {M : ℝ≥0}
    (hφ : ∀ i, ∀ᵐ t ∂μ, ‖φ i t‖ ≤ M) :
    ν.lawNorm p (fun i ↦ ∫ t, φ i t • f i t ∂μ) ≤ M * ∫⁻ t, ν.lawNorm p (fun i ↦ f i t) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lawNorm_integral_smul_le_lintegral_mul_lawNorm hν hp f hφ

end MeasureTheory.Measure
