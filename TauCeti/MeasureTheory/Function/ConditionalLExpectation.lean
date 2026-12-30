/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups
import TauCeti.MeasureTheory.MeasurableSpace.Maximizer

/-!
# Nonnegative conditional expectations and changes of measure

This file supplies the tower and measurable-multiplier laws for native `condLExp`, and Bayes'
formula for a measure given by a nonnegative density. The multiplication form does not require the
density to be strictly positive. The quotient form holds almost everywhere for the new measure when
its restriction to the conditioning sigma-algebra is sigma-finite. Observables may have infinite
expectation. On a sigma-finite sub-sigma-algebra, an `m`-measurable function is dominated by another
in set integrals over the `m`-measurable sets exactly when it lies almost everywhere below the
conditional expectation of the other
(`TauCeti.MeasureTheory.ae_le_condLExp_iff_forall_setLIntegral_le`). On an arbitrary
sub-sigma-algebra, if the dominated functions are finitely strongly measurable for the trimmed
measure, that is, `m`-measurable with sigma-finite support, this domination is preserved by
truncating both functions at a constant level
(`TauCeti.MeasureTheory.setLIntegral_tsub_le_of_forall_setLIntegral_le`) and by countable suprema
(`TauCeti.MeasureTheory.setLIntegral_iSup_le_of_forall_setLIntegral_le`), and it bounds the `L∞`
seminorm of the first function by that of the second
(`TauCeti.MeasureTheory.eLpNorm_top_le_of_forall_setLIntegral_le`). The real conditional probability
of a set of finite measure agrees almost everywhere with the nonnegative conditional expectation of
its indicator. On a sigma-finite sub-sigma-algebra, the lower integral of a measurable multiplier
over a null-measurable set of finite measure is its lower integral against that conditional
probability.

The density-restriction identity identifies the conditional density on a sub-sigma-algebra.
It allows weighted integral identities to be used before any integrability or cancellation
argument, as needed for changes of probability measure.
Testing against conditional expectations is symmetric: `∫ E[Y | m] Z = ∫ Y E[Z | m]`
(`TauCeti.MeasureTheory.lintegral_condLExp_mul`), and the same test applies to the Bochner
conditional expectation of a nonnegative integrable real function
(`TauCeti.MeasureTheory.lintegral_mul_ofReal_condExp`). Splitting a function `φ` among the
maximizers of `E[h | ℱ i]`, `i ∈ s` (ties broken arbitrarily), turns `∫ φ ⨆ i ∈ s, E[h | ℱ i]`
into such a pairing (`TauCeti.MeasureTheory.exists_sum_eq_lintegral_sum_condLExp_mul_eq`), as in
duality arguments for maximal inequalities.
On a sigma-finite sub-sigma-algebra, the product of an integrable `m`-measurable real function and
an almost everywhere nonnegative integrable function whose conditional expectation given `m` is
bounded above is integrable (`TauCeti.MeasureTheory.integrable_mul_of_condExp_le`).

The construction uses Mathlib's `condLExp`, `ae_eq_condLExp` and `Measure.withDensity`.
For the classical measure-change formula, see Karatzas and Shreve,
*Brownian Motion and Stochastic Calculus*, second edition, §3.5.

Bounds on set integrals over conditioning sets become pointwise conditional bounds. If
`∫_A X ≤ C (∫_A Z) ^ r P(A) ^ (1 - r)` for every conditioning set `A` of finite measure, with
`0 ≤ r`, then `E[X | m] ≤ C E[Z | m] ^ r` almost everywhere
(`TauCeti.MeasureTheory.condLExp_le_mul_condLExp_rpow_of_setLIntegral_le`); the proof compares
the averages on the level sets of `E[Z | m]`. Combined with Kolmogorov's inequality
`TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`, a weak-type bound
`P (A ∩ {φ > t}) ≤ t ^ (-p) ∫_A h` on conditioning sets gives
`E[φ ^ s | m] ≤ p / (p - s) E[h | m] ^ (s / p)` for `0 ≤ s < p`
(`TauCeti.MeasureTheory.condLExp_rpow_le_of_measure_lt_le`). Hölder's inequality on conditioning
sets gives the conditional Jensen inequality `E[X | m] ≤ E[X ^ p | m] ^ (1 / p)` for `1 ≤ p`
(`TauCeti.MeasureTheory.condLExp_le_rpow_condLExp_rpow`), so `E[· | m]` is a contraction on `Lᵖ`
for `1 ≤ p ≤ ∞` (`TauCeti.MeasureTheory.eLpNorm_condLExp_le`). For Banach-valued functions the
extended norm of the Bochner conditional expectation is at most the nonnegative conditional
expectation of the extended norm (`TauCeti.MeasureTheory.eNorm_condExp_le`), so the conditional
expectation of `‖f - E[f | m]‖` is at most twice that of `‖f‖`
(`TauCeti.MeasureTheory.condLExp_eNorm_sub_condExp_le`), and for `0 < δ ≤ 1`
every `m`-measurable `y` satisfies
`‖y‖ ≤ 2 ^ (1 / δ - 1) (E[‖g‖ ^ δ | m] ^ (1 / δ) + E[‖g - y‖ ^ δ | m] ^ (1 / δ))`
(`TauCeti.MeasureTheory.ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp`), by subadditivity of
`t ↦ t ^ δ` and convexity of `t ↦ t ^ (1 / δ)`. These are the conditional estimates behind
Cotlar's inequality for martingale transforms; see T. Hytönen, J. van Neerven, M. Veraar and
L. Weis, *Analysis in Banach Spaces*, Vol. I, §3.5, pp. 235–238.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {m₀ m m₁ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  {X Z G : Ω → ℝ≥0∞}

/-- Conditioning successively on a larger and then a smaller sigma-algebra is the same
as conditioning on the smaller one. The larger trimmed measure must be sigma-finite. -/
theorem condLExp_condLExp_of_le (hle : m ≤ m₁) (hm₁ : m₁ ≤ m₀)
    [SigmaFinite (P.trim hm₁)] :
    P⁻[P⁻[X | m₁] | m] =ᵐ[P] P⁻[X | m] := by
  by_cases hP : SigmaFinite (P.trim (hle.trans hm₁))
  swap; · simp_rw [condLExp_of_not_sigmaFinite (hle.trans hm₁) hP]; rfl
  refine ae_eq_condLExp (hle.trans hm₁) P X (measurable_condLExp _ _ _) ?_
  intro s hs
  rw [setLIntegral_condLExp (hle.trans hm₁) P _ hs,
    setLIntegral_condLExp hm₁ P _ (hle s hs)]

/-- Restricting a measure with density to a sub-sigma-algebra replaces its density by
its conditional expectation. No measurability of the original density is needed here. -/
theorem trim_withDensity_eq_withDensity_condLExp (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] :
    (P.withDensity Z).trim hm = (P.trim hm).withDensity P⁻[Z | m] := by
  ext s hs
  rw [trim_measurableSet_eq hm hs, withDensity_apply _ hs,
    setLIntegral_condLExp_trim hm P Z hs, withDensity_apply _ (hm s hs)]

/-- A measurable nonnegative weight can be tested against the conditional expectation
or the original function with the same result, including infinite integrals. -/
theorem lintegral_mul_condLExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hG : Measurable[m] G) :
    ∫⁻ ω, G ω * P⁻[Z | m] ω ∂P = ∫⁻ ω, G ω * Z ω ∂P := by
  calc
    _ = ∫⁻ ω, P⁻[Z | m] ω * G ω ∂P := by simp_rw [mul_comm]
    _ = ∫⁻ ω, P⁻[Z | m] ω * G ω ∂P.trim hm :=
      (lintegral_trim hm ((measurable_condLExp _ _ _).mul hG)).symm
    _ = ∫⁻ ω, G ω ∂(P.trim hm).withDensity P⁻[Z | m] :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_condLExp _ _ _) hG).symm
    _ = ∫⁻ ω, G ω ∂(P.withDensity Z).trim hm := by
      rw [trim_withDensity_eq_withDensity_condLExp hm]
    _ = ∫⁻ ω, G ω ∂P.withDensity Z := lintegral_trim hm hG
    _ = ∫⁻ ω, Z ω * G ω ∂P :=
      lintegral_withDensity_eq_lintegral_mul₀ hZ (hG.mono hm le_rfl).aemeasurable
    _ = _ := by simp_rw [mul_comm]

/-- In an integral against an `m`-measurable weight, a real function that is almost everywhere
nonnegative and integrable may be replaced by its conditional expectation, read in `ℝ≥0∞`. -/
theorem lintegral_mul_ofReal_condExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hG : Measurable[m] G) {g : Ω → ℝ} (hg0 : 0 ≤ᵐ[P] g) (hg : Integrable g P) :
    ∫⁻ ω, G ω * ENNReal.ofReal (P[g | m] ω) ∂P = ∫⁻ ω, G ω * ENNReal.ofReal (g ω) ∂P :=
  (lintegral_congr_ae ((condLExp_ofReal m hg hg0).mono fun ω h ↦ by rw [h])).symm.trans
    (lintegral_mul_condLExp hm hg.1.aemeasurable.ennreal_ofReal hG)

/-- Let `P` be σ-finite on `m`, let `f` be integrable and `m`-measurable, and let `q` be integrable
and almost everywhere nonnegative with `P[q | m] ≤ C` almost everywhere for a constant `C`. Then
`f * q` is integrable. -/
theorem integrable_mul_of_condExp_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {f q : Ω → ℝ}
    (hfm : StronglyMeasurable[m] f) (hf : Integrable f P) (hq0 : 0 ≤ᵐ[P] q) (hq : Integrable q P)
    {C : ℝ} (hle : P[q | m] ≤ᵐ[P] fun _ ↦ C) : Integrable (f * q) P := by
  refine ⟨hf.1.mul hq.1, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  calc ∫⁻ ω, ‖(f * q) ω‖ₑ ∂P = ∫⁻ ω, ‖f ω‖ₑ * ENNReal.ofReal (q ω) ∂P :=
        lintegral_congr_ae <| hq0.mono fun ω h ↦ by
          simp only [Pi.mul_apply, eNorm_mul, Real.eNorm_of_nonneg h]
    _ = ∫⁻ ω, ‖f ω‖ₑ * ENNReal.ofReal (P[q | m] ω) ∂P :=
        (lintegral_mul_ofReal_condExp hm hfm.eNorm hq0 hq).symm
    _ ≤ ∫⁻ ω, ‖f ω‖ₑ * ENNReal.ofReal C ∂P := lintegral_mono_ae <| hle.mono fun ω h ↦ by gcongr
    _ < ∞ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top (hasFiniteIntegral_iff_eNorm.1 hf.2) ENNReal.ofReal_lt_top

/-- **Self-adjointness of the nonnegative conditional expectation.** For a.e. measurable `Y` and
`Z`, `∫ E[Y | m] Z = ∫ Y E[Z | m]`, including infinite integrals. -/
theorem lintegral_condLExp_mul (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {Y : Ω → ℝ≥0∞}
    (hY : AEMeasurable[m₀] Y P) (hZ : AEMeasurable[m₀] Z P) :
    ∫⁻ ω, P⁻[Y | m] ω * Z ω ∂P = ∫⁻ ω, Y ω * P⁻[Z | m] ω ∂P := by
  rw [← lintegral_mul_condLExp hm hZ (measurable_condLExp m P Y)]
  simp_rw [mul_comm (P⁻[Y | m] _), mul_comm (Y _)]
  exact lintegral_mul_condLExp hm hY (measurable_condLExp m P Z)

/-- **Linearizing a maximum of conditional expectations.** For finitely many sub-σ-algebras
`ℱ i`, `i ∈ s`, on which the measure is σ-finite, and measurable `φ ≥ 0`, there are measurable
`gᵢ` with `∑ᵢ∈s gᵢ = φ` and `∫ (∑ᵢ E[gᵢ | ℱ i]) h = ∫ φ M`, where `M = ⨆ i ∈ s, E[h | ℱ i]`.
The proof splits `φ` among the indices at which `E[h | ℱ i]` attains `M`, with ties broken by an
arbitrary ranking of `s` (`TauCeti.firstMaxSet`). The `ℱ i` need not be nested. -/
theorem exists_sum_eq_lintegral_sum_condLExp_mul_eq {ι : Type*} {ℱ : ι → MeasurableSpace Ω}
    {s : Finset ι} (hℱ : ∀ i ∈ s, ℱ i ≤ m₀) (hσ : ∀ i (hi : i ∈ s), SigmaFinite (P.trim (hℱ i hi)))
    (hs : s.Nonempty) {h : Ω → ℝ≥0∞} (hh : AEMeasurable[m₀] h P) {φ : Ω → ℝ≥0∞}
    (hφ : Measurable[m₀] φ) :
    ∃ g : ι → Ω → ℝ≥0∞, (∀ i, Measurable[m₀] (g i)) ∧ (fun ω ↦ ∑ i ∈ s, g i ω) = φ ∧
      ∫⁻ ω, (∑ i ∈ s, P⁻[g i | ℱ i] ω) * h ω ∂P =
        ∫⁻ ω, φ ω * ⨆ i ∈ s, P⁻[h | ℱ i] ω ∂P := by
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  set F : ι → Ω → ℝ≥0∞ := fun i ↦ P⁻[h | ℱ i]
  have hF (i : ι) : Measurable[m₀] (F i) := measurable_condLExp' (ℱ i) P h
  have hg (i : ι) : Measurable[m₀] ((firstMaxSet s r F i).indicator φ) :=
    hφ.indicator (measurableSet_firstMaxSet s r hF i)
  refine ⟨fun i ↦ (firstMaxSet s r F i).indicator φ, hg,
    funext fun ω ↦ sum_indicator_firstMaxSet hs hr F φ ω, ?_⟩
  calc ∫⁻ ω, (∑ i ∈ s, P⁻[(firstMaxSet s r F i).indicator φ | ℱ i] ω) * h ω ∂P
      = ∑ i ∈ s, ∫⁻ ω, (firstMaxSet s r F i).indicator φ ω * F i ω ∂P := by
        simp_rw [Finset.sum_mul]
        rw [lintegral_finsetSum' _ fun i _ ↦
          (measurable_condLExp' (ℱ i) P _).aemeasurable.fun_mul hh]
        exact Finset.sum_congr rfl fun i hi ↦
          haveI := hσ i hi
          lintegral_condLExp_mul (hℱ i hi) (hg i).aemeasurable hh
    _ = ∫⁻ ω, φ ω * ⨆ i ∈ s, F i ω ∂P := by
        rw [← lintegral_finsetSum _ fun i _ ↦ (hg i).fun_mul (hF i)]
        exact lintegral_congr fun ω ↦ sum_indicator_firstMaxSet_mul hs hr F φ ω

/-- The weighted integral identity also holds on every set in the conditioning
sigma-algebra. -/
theorem setLIntegral_mul_condLExp (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hG : Measurable[m] G)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, G ω * P⁻[Z | m] ω ∂P = ∫⁻ ω in s, G ω * Z ω ∂P := by
  simpa only [← Set.indicator_mul_left, lintegral_indicator (hm s hs)] using
    lintegral_mul_condLExp hm hZ (hG.indicator hs)

/-- The real conditional probability `P[1_A | m]` of a null-measurable set `A` of finite measure,
read in `ℝ≥0∞`, is almost everywhere the nonnegative conditional expectation of `1_A`. -/
theorem ofReal_condExp_indicator_ae_eq_condLExp {A : Set Ω}
    (hA : @NullMeasurableSet Ω m₀ A P) (hPA : P A ≠ ∞) :
    (fun ω ↦ ENNReal.ofReal (P[A.indicator (1 : Ω → ℝ) | m] ω)) =ᵐ[P]
      P⁻[A.indicator 1 | m] := by
  have hind : (fun ω ↦ ENNReal.ofReal (A.indicator (1 : Ω → ℝ) ω)) = A.indicator 1 := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← hind]
  exact (condLExp_ofReal m ((integrableOn_const hPA).integrable_indicator₀ hA)
    (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).symm

/-- Over a null-measurable set `A` of finite measure, the lower integral of an `m`-measurable
function `G` equals its lower integral against the conditional probability `P[1_A | m]`, for a
sub-sigma-algebra `m` on which the trimmed measure is σ-finite. -/
theorem setLIntegral_eq_lintegral_ofReal_condExp_mul (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {A : Set Ω} (hA : @NullMeasurableSet Ω m₀ A P) (hPA : P A ≠ ∞) (hG : Measurable[m] G) :
    ∫⁻ ω in A, G ω ∂P = ∫⁻ ω, ENNReal.ofReal (P[A.indicator (1 : Ω → ℝ) | m] ω) * G ω ∂P := by
  calc
    _ = ∫⁻ ω, G ω * A.indicator 1 ω ∂P := by
      rw [← lintegral_indicator₀ hA]
      simp_rw [← Set.indicator_mul_right, Pi.one_apply, mul_one]
    _ = ∫⁻ ω, G ω * P⁻[A.indicator 1 | m] ω ∂P :=
      (lintegral_mul_condLExp hm (measurable_const.aemeasurable.indicator₀ hA) hG).symm
    _ = _ := lintegral_congr_ae ((ofReal_condExp_indicator_ae_eq_condLExp (m := m)
      hA hPA).mono fun ω h ↦ by simp only [h, mul_comm])

/-- Pull an arbitrary nonnegative measurable factor out of conditional expectation.
Neither boundedness nor integrability of the factor is required. -/
theorem condLExp_mul_of_measurable_left (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hG : Measurable[m] G) (hX : AEMeasurable[m₀] X P) :
    P⁻[G * X | m] =ᵐ[P] G * P⁻[X | m] := by
  refine (ae_eq_condLExp hm P _ (hG.mul (measurable_condLExp _ _ _)) ?_).symm
  intro s hs
  exact setLIntegral_mul_condLExp hm hX hG hs

/-- Nonnegative Bayes' formula in multiplication form. It remains valid where the
conditional density vanishes, and allows observables of infinite expectation. -/
theorem condLExp_withDensity_mul (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    [SigmaFinite ((P.withDensity Z).trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hX : AEMeasurable[m₀] X (P.withDensity Z)) :
    P⁻[Z | m] * (P.withDensity Z)⁻[X | m] =ᵐ[P] P⁻[Z * X | m] := by
  refine ae_eq_condLExp hm P _ ((measurable_condLExp _ _ _).mul
    (measurable_condLExp _ _ _)) ?_
  intro s hs
  calc
    _ = ∫⁻ ω in s, (P.withDensity Z)⁻[X | m] ω * Z ω ∂P := by
      simpa only [Pi.mul_apply, mul_comm] using
        setLIntegral_mul_condLExp hm hZ (measurable_condLExp m (P.withDensity Z) X) hs
    _ = ∫⁻ ω in s, (P.withDensity Z)⁻[X | m] ω ∂P.withDensity Z := by
      rw [setLIntegral_withDensity_eq_lintegral_mul₀ hZ
        (measurable_condLExp' _ _ _).aemeasurable (hm s hs)]
      simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ω in s, X ω ∂P.withDensity Z := setLIntegral_condLExp hm _ _ hs
    _ = _ := setLIntegral_withDensity_eq_lintegral_mul₀' hZ hX (hm s hs)

/-- The conditional density is nonzero almost everywhere for the measure it defines.
It may vanish on a set of positive base measure when the two measures are not equivalent. -/
theorem condLExp_ne_zero_withDensity (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] :
    ∀ᵐ ω ∂P.withDensity Z, P⁻[Z | m] ω ≠ 0 := by
  have h : ∀ᵐ ω ∂(P.trim hm).withDensity P⁻[Z | m], P⁻[Z | m] ω ≠ 0 :=
    (ae_withDensity_iff (measurable_condLExp _ _ _)).2 (Filter.Eventually.of_forall
      (fun _ h ↦ h))
  rw [← trim_withDensity_eq_withDensity_condLExp hm] at h
  exact ae_of_ae_trim hm h

/-- Nonnegative Bayes' formula for a density change with sigma-finite trimmed measure.
The quotient identity holds almost everywhere for the new measure, without assuming
strict positivity of the density. Under equivalence it therefore also holds almost
everywhere for the base measure. No integrability of the observable is required. -/
theorem condLExp_withDensity (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    [SigmaFinite ((P.withDensity Z).trim hm)]
    (hZ : AEMeasurable[m₀] Z P) (hX : AEMeasurable[m₀] X (P.withDensity Z)) :
    (P.withDensity Z)⁻[X | m] =ᵐ[P.withDensity Z] P⁻[Z * X | m] / P⁻[Z | m] := by
  have htop : ∀ᵐ ω ∂P.trim hm, P⁻[Z | m] ω ≠ ∞ := by
    have : SigmaFinite ((P.trim hm).withDensity P⁻[Z | m]) := by
      rw [← trim_withDensity_eq_withDensity_condLExp hm]
      infer_instance
    filter_upwards [Measure.rnDeriv_ne_top ((P.trim hm).withDensity P⁻[Z | m]) (P.trim hm),
      Measure.rnDeriv_withDensity (P.trim hm) (measurable_condLExp _ _ _)] with ω hfinite heq
    rwa [heq] at hfinite
  filter_upwards [(withDensity_absolutelyContinuous P Z).ae_eq
    (condLExp_withDensity_mul hm hZ hX), condLExp_ne_zero_withDensity hm,
    (withDensity_absolutelyContinuous P Z).ae_le (ae_of_ae_trim hm htop)] with ω hmul hzero hfinite
  exact (ENNReal.eq_div_iff hzero hfinite).2 hmul

/-- **Domination by a conditional expectation.** On a sigma-finite sub-sigma-algebra, an
`m`-measurable `X` lies almost everywhere below `E[Y | m]` exactly when it is dominated by `Y` in
set integrals over the `m`-measurable sets: `∫_s X ≤ ∫_s Y`. -/
theorem ae_le_condLExp_iff_forall_setLIntegral_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {Y : Ω → ℝ≥0∞} (hX : Measurable[m] X) :
    X ≤ᵐ[P] P⁻[Y | m] ↔
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P := by
  refine ⟨fun h s hs ↦ ?_, fun hXY ↦ ?_⟩
  · rw [← setLIntegral_condLExp hm P Y hs]
    exact lintegral_mono_ae (ae_restrict_of_ae h)
  · refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite hX
      fun t ht _ ↦ ?_)
    rw [setLIntegral_trim hm hX ht, setLIntegral_condLExp_trim hm P Y ht]
    exact hXY t ht

/-- If `F` vanishes off `t`, then a bound of a set integral of `F` by one of `G` need only be proved
for the restriction of the measure to `t`. -/
private theorem setLIntegral_le_of_setLIntegral_restrict_le {F G : Ω → ℝ≥0∞} {s t : Set Ω}
    (ht : MeasurableSet[m₀] t) (hF : ∀ ω ∈ tᶜ, F ω = 0)
    (h : ∫⁻ ω in s, F ω ∂P.restrict t ≤ ∫⁻ ω in s, G ω ∂P.restrict t) :
    ∫⁻ ω in s, F ω ∂P ≤ ∫⁻ ω in s, G ω ∂P := by
  have hsupp : F.support ⊆ t := fun ω hω ↦ by_contra fun h ↦ hω (hF ω h)
  rw [← setLIntegral_eq_of_support_subset hsupp, Measure.restrict_comm ht]
  exact h.trans (lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self s) le_rfl)

/-- **Suprema preserve domination in set integrals.** Let `X i` and `Y i` be countable families of
functions, each `X i` being finitely strongly measurable for the trimmed measure `P.trim hm`, that
is, `m`-measurable with sigma-finite support, and dominated by `Y i` in set integrals over the
`m`-measurable sets. Then `⨆ i, X i` is dominated by `⨆ i, Y i` in the same sense. For instance, the
supremum of countably many nonnegative submartingales is dominated by its value at a later time, as
Doob's inequalities require. If `P.trim hm` is sigma-finite, every `m`-measurable `X i` is
allowed. -/
theorem setLIntegral_iSup_le_of_forall_setLIntegral_le {ι : Type*} [Countable ι] (hm : m ≤ m₀)
    {X Y : ι → Ω → ℝ≥0∞} (hX : ∀ i, FinStronglyMeasurable (X i) (P.trim hm))
    (hXY : ∀ i s, MeasurableSet[m] s → ∫⁻ ω in s, X i ω ∂P ≤ ∫⁻ ω in s, Y i ω ∂P)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ⨆ i, X i ω ∂P ≤ ∫⁻ ω in s, ⨆ i, Y i ω ∂P := by
  -- Restrict the measure to the support `t` of the supremum, on which it is sigma-finite.
  obtain ⟨t, ht, hXt, hσ⟩ := (FinStronglyMeasurable.iSup hX).exists_set_sigmaFinite
  rw [restrict_trim hm P ht] at hσ
  refine setLIntegral_le_of_setLIntegral_restrict_le (hm t ht) hXt ?_
  have hXY' (i : ι) : X i ≤ᵐ[P.restrict t] (P.restrict t)⁻[Y i | m] :=
    (ae_le_condLExp_iff_forall_setLIntegral_le hm (hX i).measurable).2 fun r hr ↦ by
      simpa only [Measure.restrict_restrict (hm r hr)] using hXY i _ (hr.inter ht)
  have h : ∀ᵐ ω ∂P.restrict t, ∀ i, X i ω ≤ (P.restrict t)⁻[fun ω ↦ ⨆ i, Y i ω | m] ω :=
    ae_all_iff.2 fun i ↦ (hXY' i).trans
      (condLExp_mono (.of_forall fun ω ↦ le_iSup (fun i ↦ Y i ω) i))
  calc ∫⁻ ω in s, ⨆ i, X i ω ∂P.restrict t
      ≤ ∫⁻ ω in s, (P.restrict t)⁻[fun ω ↦ ⨆ i, Y i ω | m] ω ∂P.restrict t :=
        lintegral_mono_ae (ae_restrict_of_ae (h.mono fun _ hω ↦ iSup_le hω))
    _ = ∫⁻ ω in s, ⨆ i, Y i ω ∂P.restrict t := setLIntegral_condLExp hm _ _ hs

/-- **Truncation preserves domination in set integrals.** Let `X` be finitely strongly measurable
for the trimmed measure `P.trim hm`, that is, `m`-measurable with sigma-finite support. If
`∫_s X ≤ ∫_s Y` for every `m`-measurable set `s`, then `∫_s (X - c) ≤ ∫_s (Y - c)` for every such
`s` and every `c`, with truncated subtraction. If `P.trim hm` is sigma-finite, every `m`-measurable
`X` is allowed.

The support of `X` must be sigma-finite: for the trivial sigma-algebra under a measure of infinite
mass, the constants `X = 2` and `Y = 1` satisfy the hypothesis on set integrals, while `X - 1` has
infinite integral and `Y - 1` vanishes. -/
theorem setLIntegral_tsub_le_of_forall_setLIntegral_le (hm : m ≤ m₀) {Y : Ω → ℝ≥0∞}
    (hX : FinStronglyMeasurable X (P.trim hm))
    (hXY : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P) (c : ℝ≥0∞)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, (X ω - c) ∂P ≤ ∫⁻ ω in s, (Y ω - c) ∂P := by
  -- Restrict the measure to the support `t` of `X`, on which it is sigma-finite.
  obtain ⟨t, ht, hXt, hσ⟩ := hX.exists_set_sigmaFinite
  rw [restrict_trim hm P ht] at hσ
  refine setLIntegral_le_of_setLIntegral_restrict_le (hm t ht)
    (fun ω hω ↦ by rw [hXt ω hω, zero_tsub]) ?_
  -- `X` lies below the conditional expectation of `Y`, which lies below that of `Y - c` plus `c`.
  have hXle : X ≤ᵐ[P.restrict t] (P.restrict t)⁻[Y | m] :=
    (ae_le_condLExp_iff_forall_setLIntegral_le hm hX.measurable).2 fun r hr ↦ by
      simpa only [Measure.restrict_restrict (hm r hr)] using hXY _ (hr.inter ht)
  have hmono : (P.restrict t)⁻[Y | m] ≤ᵐ[P.restrict t]
      (P.restrict t)⁻[(fun ω ↦ Y ω - c) + fun _ ↦ c | m] :=
    condLExp_mono (Filter.Eventually.of_forall fun ω ↦ le_tsub_add)
  have hadd := condLExp_add_right (mΩ := m) (P := P.restrict t) (fun ω ↦ Y ω - c)
    (aemeasurable_const (b := c) (μ := P.restrict t))
  rw [condLExp_const hm _ c] at hadd
  calc ∫⁻ ω in s, (X ω - c) ∂P.restrict t
      ≤ ∫⁻ ω in s, (P.restrict t)⁻[fun ω ↦ Y ω - c | m] ω ∂P.restrict t := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hXle, hmono, hadd] with ω h₁ h₂ h₃
        rw [h₃] at h₂
        exact tsub_le_iff_right.2 (h₁.trans h₂)
    _ = ∫⁻ ω in s, (Y ω - c) ∂P.restrict t := setLIntegral_condLExp hm _ _ hs

/-- **An `L∞` bound from set integrals.** If `∫_s X ≤ ∫_s Y` for every `m`-measurable set `s` of
finite measure, then the `L∞` seminorm of `X` is at most that of `Y`. Instead of sigma-finiteness of
the trimmed measure `P.trim hm`, it suffices that `X` be finitely strongly measurable for it, that
is, `m`-measurable with sigma-finite support. No measurability of `Y` is needed. -/
theorem eLpNorm_top_le_of_forall_setLIntegral_le (hm : m ≤ m₀) {Y : Ω → ℝ≥0∞}
    (hX : FinStronglyMeasurable X (P.trim hm))
    (hXY : ∀ s, MeasurableSet[m] s → P s < ∞ → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P) :
    eLpNorm X ∞ P ≤ eLpNorm Y ∞ P := by
  have hXm : Measurable[m] X := hX.measurable
  obtain ⟨t, ht, hXt, hσ⟩ := hX.exists_set_sigmaFinite
  -- On the support `t`, compare `X` with the constant `essSup Y` for the trimmed measure.
  have hle : X ≤ᵐ[(P.trim hm).restrict t] fun _ ↦ eLpNormEssSup Y P := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hXm fun s hs hst ↦ ?_
    have hs' := hs.inter ht
    rw [Measure.restrict_apply hs, trim_measurableSet_eq hm hs'] at hst
    rw [Measure.restrict_restrict hs, setLIntegral_trim hm hXm hs',
      setLIntegral_trim hm measurable_const hs']
    exact (hXY _ hs' hst).trans <| lintegral_mono_ae <| ae_restrict_of_ae <|
      ae_le_eLpNormEssSup (f := Y)
  rw [eLpNorm_exponent_top (hXm.mono hm le_rfl).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound ?_).trans eLpNormEssSup_le_eLpNorm_top
  filter_upwards [ae_of_ae_trim hm (ae_imp_of_ae_restrict hle)] with ω hω
  by_cases hωt : ω ∈ t
  · exact hω hωt
  · rw [hXt ω hωt, eNorm_zero]
    exact zero_le

/-- **A localized conditional bound from set integrals.** On a conditioning set `S`, a bound
`∫_A X ≤ b P(A)` on the sets `A ⊆ S` of the conditioning sigma-algebra of finite measure bounds
the conditional expectation of `X` by `b` almost everywhere on `S`. -/
theorem ae_condLExp_le_of_setLIntegral_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {S : Set Ω} (hS : MeasurableSet[m] S) (b : ℝ≥0∞)
    (h : ∀ A, MeasurableSet[m] A → A ⊆ S → P A < ∞ → ∫⁻ ω in A, X ω ∂P ≤ b * P A) :
    ∀ᵐ ω ∂P, ω ∈ S → P⁻[X | m] ω ≤ b := by
  have hle : S.indicator P⁻[X | m] ≤ᵐ[P.trim hm] S.indicator fun _ => b := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      ((measurable_condLExp _ _ _).indicator hS) fun s hs hsP => ?_
    -- Both sides are integrals over `S ∩ s` for the trimmed measure.
    simp only [lintegral_indicator hS, Measure.restrict_restrict hS]
    rw [setLIntegral_condLExp_trim hm _ _ (hS.inter hs), setLIntegral_const,
      trim_measurableSet_eq hm (hS.inter hs)]
    refine h _ (hS.inter hs) inter_subset_left ?_
    rw [trim_measurableSet_eq hm hs] at hsP
    exact (measure_mono inter_subset_right).trans_lt hsP
  filter_upwards [ae_le_of_ae_le_trim hle] with ω hω hωS
  simpa [indicator_of_mem hωS] using hω

/-- **A conditional bound from set integrals.** Let `0 ≤ r` and `C ≥ 0`. If on every set `A`
of the conditioning sigma-algebra of finite measure

`∫_A X dP ≤ C (∫_A Z dP) ^ r P(A) ^ (1 - r)`,

then `E[X | m] ≤ C E[Z | m] ^ r` almost everywhere. When `m ≤ m₀` and `P.trim hm` is
sigma-finite, for `0 ≤ r ≤ 1` the converse holds by Hölder's inequality, so the set inequalities
characterize the conditional one. This is how a
bound for the averages of `X` over conditioning sets, such as a localized weak-type estimate
combined with Kolmogorov's inequality, becomes a pointwise bound for its conditional
expectation. Off the sigma-finite setting the conditional expectation vanishes and the bound
is trivial. -/
theorem condLExp_le_mul_condLExp_rpow_of_setLIntegral_le {r : ℝ} (hr : 0 ≤ r) (C : ℝ≥0)
    (h : ∀ A, MeasurableSet[m] A → P A < ∞ →
      ∫⁻ ω in A, X ω ∂P ≤ C * (∫⁻ ω in A, Z ω ∂P) ^ r * P A ^ (1 - r)) :
    P⁻[X | m] ≤ᵐ[P] fun ω => C * P⁻[Z | m] ω ^ r := by
  by_cases hm : m ≤ m₀
  swap; · simp_rw [condLExp_of_not_le hm]; exact .of_forall fun _ => zero_le
  by_cases hσ : SigmaFinite (P.trim hm)
  swap; · simp_rw [condLExp_of_not_sigmaFinite hm hσ]; exact .of_forall fun _ => zero_le
  -- On the conditioning set `{E[Z | m] ≤ c}` the hypothesis bounds every average of `X` by
  -- `C c ^ r`, so the conditional expectation of `X` is at most `C c ^ r` there.
  have hlevel (c : ℝ≥0∞) : ∀ᵐ ω ∂P, P⁻[Z | m] ω ≤ c → P⁻[X | m] ω ≤ C * c ^ r := by
    refine ae_condLExp_le_of_setLIntegral_le hm
      (measurableSet_le (measurable_condLExp _ _ _) measurable_const) _ fun A hA hAS hAP => ?_
    rcases eq_or_ne (P A) 0 with hA0 | hA0
    · rw [Measure.restrict_eq_zero.2 hA0, lintegral_zero_measure]
      exact zero_le
    have hZ : ∫⁻ ω in A, Z ω ∂P ≤ c * P A := by
      rw [← setLIntegral_condLExp hm _ _ hA, ← setLIntegral_const]
      exact setLIntegral_mono' (hm A hA) fun ω hω => hAS hω
    have hPA : P A ^ r * P A ^ (1 - r) = P A := by
      rw [← ENNReal.rpow_add _ _ hA0 hAP.ne, add_sub_cancel, ENNReal.rpow_one]
    calc ∫⁻ ω in A, X ω ∂P ≤ C * (∫⁻ ω in A, Z ω ∂P) ^ r * P A ^ (1 - r) := h A hA hAP
      _ ≤ C * (c * P A) ^ r * P A ^ (1 - r) := by gcongr
      _ = C * c ^ r * (P A ^ r * P A ^ (1 - r)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr]
        ring
      _ = C * c ^ r * P A := by rw [hPA]
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ,
      P⁻[Z | m] ω ≤ (Real.toNNReal q : ℝ≥0∞) → P⁻[X | m] ω ≤ C * (Real.toNNReal q : ℝ≥0∞) ^ r :=
    ae_all_iff.2 fun q => hlevel _
  filter_upwards [hrat, hlevel ∞] with ω hq htop
  rcases eq_or_ne (P⁻[Z | m] ω) ∞ with hZ | hZ
  · rw [hZ]
    exact htop le_top
  -- Approximate `E[Z | m] ω` from above by rationals, using continuity of `c ↦ C c ^ r`.
  by_contra! hlt
  have hopen : IsOpen {c : ℝ≥0∞ | (C : ℝ≥0∞) * c ^ r < P⁻[X | m] ω} :=
    isOpen_lt ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ENNReal.continuous_rpow_const) continuous_const
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hlt) ⟨∞, hZ.lt_top⟩
  obtain ⟨q, -, hzq, hqu⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hu
  exact (hsub ⟨hzq.le, hqu⟩).not_ge (hq q hzq.le)

/-- **Conditional Jensen inequality for powers.** For `1 ≤ p`,
`E[X | m] ≤ E[X ^ p | m] ^ (1 / p)` almost everywhere. On each conditioning set `A` of finite
measure Hölder's inequality gives `∫_A X ≤ (∫_A X ^ p) ^ (1 / p) P(A) ^ (1 - 1 / p)`, and
`TauCeti.MeasureTheory.condLExp_le_mul_condLExp_rpow_of_setLIntegral_le` turns these bounds into
the conditional one. -/
theorem condLExp_le_rpow_condLExp_rpow (hX : AEMeasurable[m₀] X P) {p : ℝ} (hp : 1 ≤ p) :
    P⁻[X | m] ≤ᵐ[P] fun ω ↦ P⁻[fun ω ↦ X ω ^ p | m] ω ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simpa using condLExp_le_mul_condLExp_rpow_of_setLIntegral_le (m := m) (X := X)
    (Z := fun ω ↦ X ω ^ p) (inv_nonneg.2 hp0.le) 1 fun A _ _ ↦ by
    have hXA := hX.restrict (s := A).aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := .ofReal p)
      (ENNReal.one_le_ofReal.2 hp) hXA
    rw [eLpNorm_one_eq_lintegral_eNorm hXA, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hp0) ENNReal.ofReal_ne_top hXA, Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hp0.le] at h
    simpa [one_div] using h

/-- **The nonnegative conditional expectation is a contraction on `Lᵖ`** for `1 ≤ p ≤ ∞`:
`‖E[X | m]‖ₚ ≤ ‖X‖ₚ`, including infinite norms. For finite `p` this integrates the conditional
Jensen inequality `TauCeti.MeasureTheory.condLExp_le_rpow_condLExp_rpow`; for `p = ∞` the
conditional expectation of `X` is at most that of the constant `‖X‖_∞`. -/
theorem eLpNorm_condLExp_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] (hX : AEMeasurable[m₀] X P)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm P⁻[X | m] p P ≤ eLpNorm X p P := by
  have hE := (measurable_condLExp' m P X).aestronglyMeasurable (μ := P)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hE, eLpNorm_exponent_top hX.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [condLExp_mono (mΩ := m) (ae_le_eLpNormEssSup (f := X) (μ := P))] with ω hω
    simpa [condLExp_const hm] using hω
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hE,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hX.aestronglyMeasurable]
  gcongr ?_ ^ _
  simp only [eNorm_eq_self]
  calc ∫⁻ ω, P⁻[X | m] ω ^ p.toReal ∂P
      ≤ ∫⁻ ω, P⁻[fun ω ↦ X ω ^ p.toReal | m] ω ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [condLExp_le_rpow_condLExp_rpow (m := m) hX hp1] with ω hω
        grw [hω, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]
    _ = _ := lintegral_condLExp hm P _

/-- **Conditional Jensen inequality for the extended norm.** The extended norm of the Bochner
conditional expectation is at most the nonnegative conditional expectation of the extended norm.
No integrability is needed: otherwise the Bochner conditional expectation vanishes. -/
theorem eNorm_condExp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ω → E) : (‖P[f | m] ·‖ₑ) ≤ᵐ[P] P⁻[(‖f ·‖ₑ) | m] := by
  by_cases hf : Integrable f P
  · filter_upwards [norm_condExp_le (m := m) f, condLExp_ofReal m hf.norm
      (.of_forall fun _ => norm_nonneg _)] with ω hω hL
    simp only [← ofReal_norm] at hL ⊢
    exact (ENNReal.ofReal_le_ofReal hω).trans_eq hL.symm
  · filter_upwards with ω
    simp [condExp_of_not_integrable hf]

/-- **Conditional oscillation about the conditional expectation.** The nonnegative conditional
expectation of `‖f - E[f | m]‖` is at most twice that of `‖f‖`. -/
theorem condLExp_eNorm_sub_condExp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Ω → E) :
    P⁻[fun x => ‖f x - P[f | m] x‖ₑ | m] ≤ᵐ[P] 2 * P⁻[fun x => ‖f x‖ₑ | m] := by
  by_cases hm : m ≤ m₀
  swap; · filter_upwards with ω; simp [condLExp_of_not_le hm]
  by_cases hσ : SigmaFinite (P.trim hm)
  swap; · filter_upwards with ω; simp [condLExp_of_not_sigmaFinite hm hσ]
  -- `‖E[f | m]‖` is `m`-measurable, so it is its own conditional expectation.
  have hself : P⁻[fun x => ‖P[f | m] x‖ₑ | m] = fun x => ‖P[f | m] x‖ₑ :=
    condLExp_eq_self hm P stronglyMeasurable_condExp.eNorm
  have hcond : AEMeasurable (fun x => ‖P[f | m] x‖ₑ) P :=
    (stronglyMeasurable_condExp.mono hm).eNorm.aemeasurable
  filter_upwards [condLExp_mono (mΩ := m) (Filter.Eventually.of_forall fun x =>
      (eNorm_sub_le : ‖f x - P[f | m] x‖ₑ ≤ _)),
    condLExp_add_right (mΩ := m) (fun x => ‖f x‖ₑ) hcond,
    eNorm_condExp_le (m := m) (P := P) f] with ω hmono hadd hcontr
  calc P⁻[fun x => ‖f x - P[f | m] x‖ₑ | m] ω
      ≤ P⁻[fun x => ‖f x‖ₑ + ‖P[f | m] x‖ₑ | m] ω := hmono
    _ = P⁻[fun x => ‖f x‖ₑ | m] ω + P⁻[fun x => ‖P[f | m] x‖ₑ | m] ω := hadd
    _ ≤ P⁻[fun x => ‖f x‖ₑ | m] ω + P⁻[fun x => ‖f x‖ₑ | m] ω := by
        rw [hself]
        exact add_le_add_right hcontr _
    _ = (2 * P⁻[fun x => ‖f x‖ₑ | m]) ω := by rw [Pi.mul_apply, Pi.ofNat_apply, two_mul]

/-! ### Conditional moments from set integrals -/

/-- **Conditional Kolmogorov inequality.** Let `0 ≤ s < p`. If on every set `A` of the
conditioning sigma-algebra with finite measure the superlevel sets of `φ` satisfy the weak-type
bound `P (A ∩ {φ > t}) ≤ t ^ (-p) ∫_A h` at every height `t > 0`, then

`E[φ ^ s | m] ≤ p / (p - s) · E[h | m] ^ (s / p)`

almost everywhere. Kolmogorov's inequality on each such set bounds the average of `φ ^ s` there,
and `TauCeti.MeasureTheory.condLExp_le_mul_condLExp_rpow_of_setLIntegral_le` turns these
averages into the conditional bound. -/
theorem condLExp_rpow_le_of_measure_lt_le {s p : ℝ} (hs : 0 ≤ s) (hsp : s < p)
    {φ h : Ω → ℝ≥0∞}
    (hφ : ∀ A, MeasurableSet[m] A → P A < ∞ → ∀ t, 0 < t →
      P.restrict A {x | ENNReal.ofReal t < φ x} ≤
        ENNReal.ofReal (t ^ (-p)) * ∫⁻ x in A, h x ∂P) :
    P⁻[fun x => φ x ^ s | m] ≤ᵐ[P]
      fun ω => ENNReal.ofReal (p / (p - s)) * P⁻[h | m] ω ^ (s / p) := by
  refine condLExp_le_mul_condLExp_rpow_of_setLIntegral_le
    (div_nonneg hs (hs.trans_lt hsp).le) (p / (p - s)).toNNReal fun A hA hAP => ?_
  rw [ENNReal.ofNNReal_toNNReal, ← Measure.restrict_apply_univ A]
  -- the ambient sigma-algebra `m₀` is passed explicitly: instance search would find `m`
  exact @lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow Ω m₀ (P.restrict A) _ _ _ hs hsp _
    (hφ A hA hAP)

/-- **A pointwise bound by conditional `δ`-moments.** Let `0 < δ ≤ 1`, let `‖g‖ ^ δ` be
almost everywhere measurable and let `‖y‖ ^ δ` be almost everywhere measurable for the
conditioning sigma-algebra `m`, on which `P` is sigma-finite. Then almost everywhere

`‖y‖ ≤ 2 ^ (1 / δ - 1) ((E[‖g‖ ^ δ | m]) ^ (1 / δ) + (E[‖g - y‖ ^ δ | m]) ^ (1 / δ))`.

For `y = E[g | m]` the second term is a conditional oscillation of `g`, which gives the
conditional sharp maximal bound for martingales; other choices of `y`, such as a truncation of a
martingale transform, give the corresponding estimate for them. -/
theorem ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp {E : Type*} [NormedAddCommGroup E]
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g y : Ω → E}
    (hg : AEMeasurable[m₀] (fun x => ‖g x‖ₑ ^ δ) P)
    (hy : AEStronglyMeasurable[m] (fun x => ‖y x‖ₑ ^ δ) P) :
    ∀ᵐ ω ∂P, ‖y ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) *
      ((P⁻[fun x => ‖g x‖ₑ ^ δ | m] ω) ^ (1 / δ) +
        (P⁻[fun x => ‖g x - y x‖ₑ ^ δ | m] ω) ^ (1 / δ)) := by
  have hpow : ∀ x, ‖y x‖ₑ ^ δ ≤ ‖g x‖ₑ ^ δ + ‖g x - y x‖ₑ ^ δ := fun x => by
    calc ‖y x‖ₑ ^ δ = ‖g x - (g x - y x)‖ₑ ^ δ := by rw [sub_sub_cancel]
      _ ≤ (‖g x‖ₑ + ‖g x - y x‖ₑ) ^ δ := by gcongr; exact eNorm_sub_le
      _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ hδ.le hδ1
  -- Replace `‖y‖ ^ δ` by an `m`-measurable version, which is conditioned to itself.
  obtain ⟨z, hzm, hz⟩ := hy
  have hself : P⁻[fun x => ‖y x‖ₑ ^ δ | m] =ᵐ[P] fun x => ‖y x‖ₑ ^ δ := by
    filter_upwards [condLExp_congr_ae (mΩ := m) hz, hz] with x hx hx'
    rw [hx, condLExp_eq_self hm P hzm.measurable, hx']
  have hadd := condLExp_add_left (mΩ := m) (fun x => ‖g x - y x‖ₑ ^ δ) hg
  filter_upwards [hself, condLExp_mono (mΩ := m) (Filter.Eventually.of_forall hpow), hadd]
    with ω hω hmono hω'
  have hδ' : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ, one_mul]; exact hδ1
  calc ‖y ω‖ₑ = (‖y ω‖ₑ ^ δ) ^ (1 / δ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hδ.ne', ENNReal.rpow_one]
    _ ≤ (P⁻[fun x => ‖g x‖ₑ ^ δ | m] ω + P⁻[fun x => ‖g x - y x‖ₑ ^ δ | m] ω) ^ (1 / δ) := by
        gcongr
        rw [← hω]
        exact hmono.trans_eq hω'
    _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hδ'

end TauCeti.MeasureTheory
