/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.MultiplierBound
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.Probability.Process.RunningMax
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Martingale.Convergence.PurelyInfinite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Normalized coefficients of martingale transforms

Let `ℱ` be a filtration indexed by `ℤ` on which the measure is σ-finite at every level. A
martingale transform with operator-valued coefficients acts on a martingale `f` by
`z (f_{-∞}) + ∑ⱼ vⱼ (fⱼ - fⱼ₋₁)`, where each coefficient field `vⱼ : Ω → E →L[ℝ] Y` is predictable
(strongly `ℱ (j - 1)`-measurable on each vector) and the tail coefficient `z` is measurable for
the tail σ-algebra `⨅ j, ℱ j`. Different coefficients can define the same transform: the
difference `fⱼ - fⱼ₋₁` vanishes on every `ℱ (j - 1)`-measurable set on which `ℱ j` adds no sets
modulo null sets, and the backward limit `f_{-∞}` vanishes on the purely infinite part of the
tail. Bounds for the transform therefore cannot control the coefficients there.

This file replaces the coefficients by normalized ones that vanish on these parts, do not change
the transform, and are controlled by every bound on the transform:

* `TauCeti.exists_normalized_coefficients`: each `vⱼ` is replaced by a predictable `v'ⱼ` that
  vanishes on the essential union of the nonsplitting sets (`TauCeti.exists_isNonsplitting_maximal`)
  and agrees with `vⱼ` on every martingale difference. If the transform of a single difference
  `d • x`, with `d` a real `ℱ j`-measurable function, `|d| ≤ 1` and `E[d | ℱ (j - 1)] = 0`, obeys
  `‖vⱼ (d • x)‖_p ≤ K ‖d • x‖_p`, then `‖v'ⱼ x‖ ≤ K ‖x‖` almost everywhere; a weak-type bound
  `‖vⱼ (d • x)‖_{p, ∞} ≤ K ‖d • x‖_p` gives `‖v'ⱼ x‖ ≤ 2 ^ (1 / p) K ‖x‖`.
* `TauCeti.exists_normalized_tail_coefficient`: `z` is replaced by a tail-measurable `z'` that
  vanishes on the purely infinite part of the tail and agrees with `z` on the initial value of
  every martingale with an `Lᵖ` level, `1 ≤ p < ∞`, that is constant before that initial time. If
  the transform of the constant process `1_A • x`, for tail events `A` of finite measure, obeys
  `‖z (1_A • x)‖_{p, ∞} ≤ K ‖1_A • x‖_p`, then `‖z' x‖ ≤ K ‖x‖` almost everywhere.

The single differences `d • x` and the constant processes `1_A • x` are martingales with finitely
many nonzero differences, so a bound for the transform on such finite tests, in `Lᵖ` or weak `Lᵖ`
and with the `Lᵖ` norm of either the running maximum or the terminal value on the right, gives
these hypotheses:

* `TauCeti.le_mul_eLpNorm_smul_of_transform_le`: a bound for the transforms of all finite tests
  (`TauCeti.martingaleTransform`), by the `Lᵖ` norm of their running maximum, gives the same bound
  for the single differences.
* `TauCeti.exists_normalized_transform_coefficients`: a single choice of normalized coefficients
  `z'` and `v'` that define the same transform of every finite test, and whose evaluations are
  bounded by `K ‖x‖` whenever the transform has the strong bound `K` on finite tests at some
  exponent `1 ≤ p < ∞`. A weak-type bound `K` gives `‖z' x‖ ≤ K ‖x‖` and
  `‖v'ⱼ x‖ ≤ 2 ^ (1 / p) K ‖x‖`.
* `TauCeti.MartingaleOnCover.ae_eNorm_clm_apply_sub_le`,
  `TauCeti.MartingaleOnCover.ae_eNorm_clm_apply_le`: for the original coefficients, the
  weak-type bound on finite tests gives `‖vⱼ (fⱼ - fⱼ₋₁)‖ ≤ 2 ^ (1 / p) K ‖fⱼ - fⱼ₋₁‖` along every
  martingale on a cover, and `‖z (f a)‖ ≤ K ‖f a‖` when `f` is constant up to time `a` and has
  an `Lʳ` level, `1 ≤ r < ∞`.

These are the coefficient bounds that the good-λ and variation estimates for maximal transforms
take as hypotheses. The bounds on `v'` come from
`TauCeti.MeasureTheory.ae_restrict_compl_eNorm_le_of_eLpNorm_smul_le` and
`TauCeti.MeasureTheory.ae_restrict_compl_eNorm_le_two_rpow_mul_of_eLorentzNorm_smul_le`, and the
bound on `z'` from
`TauCeti.MeasureTheory.ae_restrict_sigmaFiniteSet_eNorm_le_of_eLorentzNorm_indicator_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.5, 3.5.10–3.5.12 (pp. 226–229).
-/

public section

open MeasureTheory TauCeti.MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Filtration ℤ m₀}

/-- **Normalized coefficients of a martingale transform.** Let `ℱ` be a σ-finite filtration indexed
by `ℤ` and let `v j : Ω → E →L[ℝ] Y` be predictable coefficient fields: `ω ↦ v j ω x` is strongly
`ℱ (j - 1)`-measurable for every `x`. There are predictable fields `v' j`, each the restriction
`(N j).indicator (v j)` of `v j` to an `ℱ (j - 1)`-measurable set `N j`, such that

* `v' j` vanishes almost everywhere on every `ℱ (j - 1)`-measurable set on which `ℱ j` adds no
  sets modulo null sets;
* `v' j` and `v j` agree almost everywhere on the differences `f j - f (j - 1)` of every martingale
  on a cover, so they define the same transform;
* if `‖v j (d • x)‖_p ≤ K ‖d • x‖_p` for every real `ℱ j`-measurable `d` with `|d| ≤ 1`, `d`
  integrable and `E[d | ℱ (j - 1)] = 0`, where `p ≠ 0`, then `‖v' j x‖ ≤ K ‖x‖` almost everywhere;
* if `‖v j (d • x)‖_{p, ∞} ≤ K ‖d • x‖_p` for all such `d`, where `0 < p < ∞`, then
  `‖v' j x‖ ≤ 2 ^ (1 / p) K ‖x‖` almost everywhere. -/
theorem exists_normalized_coefficients [SigmaFiniteFiltration μ ℱ] (v : ℤ → Ω → E →L[ℝ] Y)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x) :
    ∃ v' : ℤ → Ω → E →L[ℝ] Y, (∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v' j ω x) ∧
      (∃ N : ℤ → Set Ω, (∀ j, MeasurableSet[ℱ (j - 1)] (N j)) ∧
        ∀ j, v' j = (N j).indicator (v j)) ∧
      (∀ j A, MeasurableSet[ℱ (j - 1)] A → IsNonsplitting (ℱ (j - 1)) (ℱ j) μ A →
        ∀ᵐ ω ∂μ.restrict A, v' j ω = 0) ∧
      (∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → ∀ j,
        (fun ω ↦ v' j ω (f j ω - f (j - 1) ω)) =ᵐ[μ] fun ω ↦ v j ω (f j ω - f (j - 1) ω)) ∧
      (∀ j (x : E) (p K : ℝ≥0∞), p ≠ 0 →
        (∀ d : Ω → ℝ, StronglyMeasurable[ℱ j] d → (∀ ω, |d ω| ≤ 1) → Integrable d μ →
          μ[d | ℱ (j - 1)] =ᵐ[μ] 0 →
            eLpNorm (fun ω ↦ v j ω (d ω • x)) p μ ≤ K * eLpNorm (fun ω ↦ d ω • x) p μ) →
        ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ K * ‖x‖ₑ) ∧
      (∀ j (x : E) (p K : ℝ≥0∞), p ≠ 0 → p ≠ ∞ →
        (∀ d : Ω → ℝ, StronglyMeasurable[ℱ j] d → (∀ ω, |d ω| ≤ 1) → Integrable d μ →
          μ[d | ℱ (j - 1)] =ᵐ[μ] 0 →
            eLorentzNorm (fun ω ↦ v j ω (d ω • x)) p ∞ μ ≤ K * eLpNorm (fun ω ↦ d ω • x) p μ) →
        ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ 2 ^ (p⁻¹).toReal * K * ‖x‖ₑ) := by
  have hle (j : ℤ) : ℱ (j - 1) ≤ ℱ j := ℱ.mono (by omega)
  choose N hNm hNs hN using fun j ↦ exists_isNonsplitting_maximal (μ := μ) (ℱ.le (j - 1)) (hle j)
  have hN₀ (j : ℤ) : MeasurableSet (N j) := ℱ.le (j - 1) _ (hNm j)
  -- Off `N j` the normalized field is `v j`; on `N j` it vanishes, so a bound for `v j x`
  -- almost everywhere off `N j` is a bound for the normalized field everywhere.
  have hbound (j : ℤ) (x : E) {C : ℝ≥0∞} (h : ∀ᵐ ω ∂μ.restrict (N j)ᶜ, ‖v j ω x‖ₑ ≤ C) :
      ∀ᵐ ω ∂μ, ‖(N j)ᶜ.indicator (v j) ω x‖ₑ ≤ C := by
    refine ae_of_ae_restrict_of_ae_restrict_compl (N j) ?_ ?_
    · filter_upwards [ae_restrict_mem (hN₀ j)] with ω hω
      simp [hω]
    · filter_upwards [h, ae_restrict_mem (hN₀ j).compl] with ω hω hωN
      rwa [ContinuousLinearMap.indicator_apply, indicator_of_mem hωN]
  -- The tests for `v j` are tests for the multiplier `ω ↦ v j ω x`.
  have htest (j : ℤ) (x : E) {d : Ω → ℝ} (hd : StronglyMeasurable[ℱ j] d) (p : ℝ≥0∞) :
      (fun ω ↦ v j ω (d ω • x)) = (fun ω ↦ d ω • v j ω x) ∧
        eLpNorm (fun ω ↦ d ω • x) p μ = eLpNorm d p μ * ‖x‖ₑ :=
    ⟨funext fun ω ↦ (v j ω).map_smul _ _,
      ((hd.mono (ℱ.le j)).aestronglyMeasurable).eLpNorm_smul_const x p⟩
  refine ⟨fun j ↦ (N j)ᶜ.indicator (v j), fun j x ↦ ?_, ⟨fun j ↦ (N j)ᶜ, fun j ↦ (hNm j).compl,
    fun _ ↦ rfl⟩, fun j A hA hAs ↦ ?_,
    fun f hf j ↦ ?_, fun j x p K hp h ↦ hbound j x ?_, fun j x p K hp hptop h ↦ hbound j x ?_⟩
  · simp_rw [ContinuousLinearMap.indicator_apply]
    exact (hv j x).indicator (hNm j).compl
  · have hAN : ∀ᵐ ω ∂μ, ω ∉ A \ N j := measure_eq_zero_iff_ae_notMem.1 (hN j A hA hAs)
    filter_upwards [ae_restrict_of_ae hAN, ae_restrict_mem (ℱ.le (j - 1) _ hA)] with ω hω hωA
    exact indicator_of_notMem (fun h ↦ hω ⟨hωA, h⟩) _
  · -- On `N j` the difference vanishes almost everywhere; off `N j` the two fields agree.
    refine ae_of_ae_restrict_of_ae_restrict_compl (N j) ?_ ?_
    · filter_upwards [hf.ae_eq_restrict_of_isNonsplitting (by omega) (hNm j) (hNs j)] with ω hω
      simp [hω]
    · filter_upwards [ae_restrict_mem (hN₀ j).compl] with ω hω
      rw [indicator_of_mem hω]
  · refine ae_restrict_compl_eNorm_le_of_eLpNorm_smul_le (hle j) (ℱ.le j) (hNm j) (hN j) (hv j x)
      hp fun d hd hd1 hdi hdc ↦ ?_
    have := h d hd hd1 hdi hdc
    rwa [(htest j x hd p).1, (htest j x hd p).2, mul_comm (eLpNorm d p μ), ← mul_assoc] at this
  · rw [mul_assoc]
    refine ae_restrict_compl_eNorm_le_two_rpow_mul_of_eLorentzNorm_smul_le (hle j) (ℱ.le j)
      (hNm j) (hN j) (hv j x) hp hptop fun d hd hd1 hdi hdc ↦ ?_
    have := h d hd hd1 hdi hdc
    rwa [(htest j x hd p).1, (htest j x hd p).2, mul_comm (eLpNorm d p μ), ← mul_assoc] at this

/-- **Normalized tail coefficient of a martingale transform.** Let `ℱ` be a σ-finite filtration
indexed by `ℤ` and let `z : Ω → E →L[ℝ] Y` be a coefficient field measurable for the tail
σ-algebra: `ω ↦ z ω x` is strongly `⨅ j, ℱ j`-measurable for every `x`. There is such a field
`z'`, the restriction `S.indicator z` of `z` to a tail event `S`, such that

* `z'` vanishes almost everywhere on every tail event all of whose tail-measurable subsets of finite
  measure are null;
* `z'` and `z` agree almost everywhere on the initial value `f a` of every martingale on a cover
  with a level in `Lᵖ`, `1 ≤ p < ∞`, that is constant up to time `a`;
* if `‖z (1_A • x)‖_{p, ∞} ≤ K ‖1_A • x‖_p` for every tail event `A` of finite measure, where
  `0 < p < ∞`, then `‖z' x‖ ≤ K ‖x‖` almost everywhere. -/
theorem exists_normalized_tail_coefficient [SigmaFiniteFiltration μ ℱ] (z : Ω → E →L[ℝ] Y)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x) :
    ∃ z' : Ω → E →L[ℝ] Y, (∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z' ω x) ∧
      (∃ S, MeasurableSet[⨅ j, ℱ j] S ∧ z' = S.indicator z) ∧
      (∀ A, MeasurableSet[⨅ j, ℱ j] A →
        (∀ B ⊆ A, MeasurableSet[⨅ j, ℱ j] B → μ B ≠ ∞ → μ B = 0) →
        ∀ᵐ ω ∂μ.restrict A, z' ω = 0) ∧
      (∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → ∀ (p : ℝ≥0∞) (n : ℤ), 1 ≤ p → p ≠ ∞ →
        MemLp (f n) p μ → ∀ a, (∀ j ≤ a, f j =ᵐ[μ] f a) →
        (fun ω ↦ z' ω (f a ω)) =ᵐ[μ] fun ω ↦ z ω (f a ω)) ∧
      (∀ (x : E) (p K : ℝ≥0∞), p ≠ 0 → p ≠ ∞ →
        (∀ A, MeasurableSet[⨅ j, ℱ j] A → μ A ≠ ∞ →
          eLorentzNorm (fun ω ↦ z ω (A.indicator (fun _ ↦ x) ω)) p ∞ μ ≤
            K * eLpNorm (A.indicator fun _ ↦ x) p μ) →
        ∀ᵐ ω ∂μ, ‖z' ω x‖ₑ ≤ K * ‖x‖ₑ) := by
  set hle : ⨅ j, ℱ j ≤ m₀ := iInf_le_of_le 0 (ℱ.le 0)
  have := sFinite_trim_iInf (μ := μ) hle
  -- `S` is the σ-finite part of the tail and `Sᶜ` its purely infinite part.
  set S := (μ.trim hle).sigmaFiniteSet
  have hS : MeasurableSet[⨅ j, ℱ j] S := measurableSet_sigmaFiniteSet
  have hS₀ : MeasurableSet S := hle S hS
  refine ⟨S.indicator z, fun x ↦ ?_, ⟨S, hS, rfl⟩, fun A hA hAfin ↦ ?_,
    fun f hf p n hp hptop hn a ha ↦ ?_, fun x p K hp0 hptop h ↦ ?_⟩
  · simp_rw [ContinuousLinearMap.indicator_apply]
    exact (hz x).indicator hS
  · -- `A ∩ S` is null, since every tail event in `A` has measure `0` or `∞`.
    have hAS : μ (A ∩ S) = 0 := by
      rw [← trim_measurableSet_eq hle (hA.inter hS)]
      exact measure_inter_eq_zero_of_forall_measure_eq_zero_or_top (μ := μ.trim hle) hA
        fun u hu hum ↦ by
          rw [trim_measurableSet_eq hle hum]
          exact or_iff_not_imp_right.2 (hAfin u hu hum)
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hAS),
      ae_restrict_mem (hle A hA)] with ω hω hωA
    exact indicator_of_notMem (fun h ↦ hω ⟨hωA, h⟩) _
  · -- On the purely infinite part `Sᶜ` of the tail, `f a` vanishes.
    have hSc := restrict_compl_sigmaFiniteSet_trim_iInf_eq_zero_or_top (μ := μ) hle
    refine ae_of_ae_restrict_of_ae_restrict_compl S ?_ ?_
    · filter_upwards [ae_restrict_mem hS₀] with ω hω
      rw [indicator_of_mem hω]
    · filter_upwards [hf.ae_eq_restrict_zero_of_forall_le_ae_eq hSc hp hptop hn ha,
        ae_restrict_mem hS₀.compl] with ω hfa hωS
      simp [indicator_of_notMem hωS, hfa]
  · -- The tests for `z` are tests for the multiplier `ω ↦ z ω x` on indicators of tail events.
    have hmul := ae_restrict_sigmaFiniteSet_eNorm_le_of_eLorentzNorm_indicator_le (μ := μ) hle
      (hz x) hp0 hptop (K := K * ‖x‖ₑ) fun A hA hμA ↦ ?_
    · refine ae_of_ae_restrict_of_ae_restrict_compl S ?_ ?_
      · filter_upwards [hmul, ae_restrict_mem hS₀] with ω hω hωS
        rwa [ContinuousLinearMap.indicator_apply, indicator_of_mem hωS]
      · filter_upwards [ae_restrict_mem hS₀.compl] with ω hωS
        simp [indicator_of_notMem hωS]
    · have hzA : (fun ω ↦ z ω (A.indicator (fun _ ↦ x) ω)) = A.indicator fun ω ↦ z ω x :=
        funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
      have := h A hA hμA
      rwa [hzA, eLpNorm_indicator_const (hle A hA).nullMeasurableSet hp0 hptop, one_div,
        ← ENNReal.toReal_inv, ← mul_assoc] at this

/-! ### Normalization controlled by finite tests -/

section FiniteTests

variable [SigmaFiniteFiltration μ ℱ] {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {N : (Ω → Y) → ℝ≥0∞} {p K : ℝ≥0∞}

/-- **Finite-test bounds on single differences.** Let `N` be any gauge on `Y`-valued functions, for
instance `‖·‖_p` or `‖·‖_{p, ∞}`, and `1 ≤ p`. Suppose that every martingale on a cover `g` that is
constant up to time `a` and from time `b ≥ a` on, with `g b ∈ Lᵖ`, has a transform with
`N (z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))) ≤ K ‖g★‖_p`, where `g★` is the running maximum
(`TauCeti.runningMax`) up to time `b`. Then the single difference `d • x` revealed at time `j`,
for a real `ℱ j`-measurable integrable `d` with `|d| ≤ 1` and `E[d | ℱ (j - 1)] = 0`, satisfies
`N (v j (d • x)) ≤ K ‖d • x‖_p`. These are the tests of `TauCeti.exists_normalized_coefficients`. -/
theorem le_mul_eLpNorm_smul_of_transform_le (hp : 1 ≤ p)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      N (martingaleTransform z v a g b) ≤ K * eLpNorm (runningMax g b) p μ)
    {j : ℤ} {d : Ω → ℝ} (hd : StronglyMeasurable[ℱ j] d) (hd1 : ∀ᵐ ω ∂μ, |d ω| ≤ 1)
    (hdi : Integrable d μ) (hd0 : μ[d | ℱ (j - 1)] =ᵐ[μ] 0) (x : E) :
    N (fun ω ↦ v j ω (d ω • x)) ≤ K * eLpNorm (fun ω ↦ d ω • x) p μ := by
  have hdx : Integrable (fun ω ↦ d ω • x) μ := hdi.smul_const x
  have hmem : MemLp (fun ω ↦ d ω • x) p μ :=
    (memLp_one_iff_integrable.2 hdx).of_le_of_le
      (memLp_top_of_bound hdx.aestronglyMeasurable ‖x‖ (hd1.mono fun ω hω ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg x) (by simpa using hω)))
      one_ne_zero hp le_top
  have hc : μ[fun ω ↦ d ω • x | ℱ (j - 1)] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right (m := ℱ (j - 1))
      (g := fun _ ↦ x) hdi hdx aestronglyMeasurable_const, hd0] with ω hω h0
    exact hω.trans (by simp [h0])
  -- The single difference: zero before time `j` and `d • x` from time `j` on.
  set u : ℤ → Ω → E := fun i ↦ if j ≤ i then fun ω ↦ d ω • x else 0
  have hu : MartingaleOnCover u ℱ μ := martingaleOnCover_ite (hd.smul_const x) hdx hc
  have huj : u j = fun ω ↦ d ω • x := by simp [u]
  have hT : martingaleTransform z v (j - 1) u j = fun ω ↦ v j ω (d ω • x) := by
    have hIoc : Finset.Ioc (j - 1) j = {j} := by
      rw [Finset.Ioc_sub_one_left_eq_Icc, Finset.Icc_self]
    funext ω
    simp [martingaleTransform_apply, u, hIoc]
  have hM : runningMax u j = fun ω ↦ ‖d ω • x‖ₑ := by
    funext ω
    refine le_antisymm (runningMax_le_iff.2 fun i _ ↦ ?_) ?_
    · by_cases hji : j ≤ i <;> simp [u, hji]
    · have h := eNorm_le_runningMax (f := u) (ω := ω) (le_refl j)
      rwa [huj] at h
  -- Before time `j` the single difference vanishes.
  have hzero (i : ℤ) (hi : i ≤ j - 1) : u i = 0 := by simp [u, show ¬ j ≤ i by omega]
  have h := hK (sub_le_self j zero_le_one) hu
    (fun i hi ↦ (hzero i hi).trans (hzero (j - 1) le_rfl).symm)
    (fun i hi ↦ by simp [u, hi]) (huj ▸ hmem)
  rwa [hT, hM, eLpNorm_eNorm _ hdx.aestronglyMeasurable] at h

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- A bound `N (T g) ≤ K ‖g★‖_p` on the transforms of all finite tests `g`, applied to the constant
process `1_A • x` for a tail event `A` of finite measure, bounds `N (z (1_A • x))` by
`K ‖1_A • x‖_p`. -/
private theorem le_mul_eLpNorm_indicator_of_transform_le
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      N (martingaleTransform z v a g b) ≤ K * eLpNorm (runningMax g b) p μ)
    {A : Set Ω} (hA : MeasurableSet[⨅ j, ℱ j] A) (hμA : μ A ≠ ∞) (x : E) :
    N (fun ω ↦ z ω (A.indicator (fun _ ↦ x) ω)) ≤ K * eLpNorm (A.indicator fun _ ↦ x) p μ := by
  have hA₀ : MeasurableSet A := iInf_le_of_le 0 (ℱ.le 0) A hA
  set c : Ω → E := A.indicator fun _ ↦ x
  have hint : Integrable c μ := (integrable_indicator_iff hA₀).2 (integrableOn_const hμA)
  -- The constant process `c = 1_A • x` is a martingale on a cover.
  have hu : MartingaleOnCover (fun _ : ℤ ↦ c) ℱ μ :=
    MartingaleOnCover.const (stronglyMeasurable_const.indicator hA) fun _ ↦ hint.sigmaIntegrable
  have hM : runningMax (fun _ : ℤ ↦ c) 0 = fun ω ↦ ‖c ω‖ₑ :=
    funext fun ω ↦ le_antisymm (runningMax_le_iff.2 fun _ _ ↦ le_rfl)
      (eNorm_le_runningMax (f := fun _ : ℤ ↦ c) le_rfl)
  have h := hK (le_refl (0 : ℤ)) hu (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (memLp_indicator_const p hA₀.nullMeasurableSet x (.inr hμA))
  rwa [hM, eLpNorm_eNorm _ hint.aestronglyMeasurable,
    funext (martingaleTransform_of_le z v le_rfl _)] at h

/-- **Normalized coefficients controlled by finite tests.** Let `ℱ` be a σ-finite filtration
indexed by `ℤ`, `z : Ω → E →L[ℝ] Y` a coefficient field measurable for the tail σ-algebra
`⨅ j, ℱ j` and `v j : Ω → E →L[ℝ] Y` predictable coefficient fields, on each vector. There are
fields `z'` and `v'` of the same kind, the restrictions `S.indicator z` and `(N j).indicator (v j)`
of `z` to a tail event `S` and of `v j` to an `ℱ (j - 1)`-measurable set `N j`, such that

* `z'` vanishes almost everywhere on the purely infinite part of the tail, and `v' j` on every
  `ℱ (j - 1)`-measurable set on which `ℱ j` adds no sets modulo null sets;
* the transforms `z' (f a) + ∑_{a < j ≤ k} v' j (f j - f (j - 1))` and
  `z (f a) + ∑_{a < j ≤ k} v j (f j - f (j - 1))` (`TauCeti.martingaleTransform`) agree almost
  everywhere for every martingale on a cover `f` that is almost everywhere constant up to time `a`
  and has a level in `Lᵖ`, `1 ≤ p < ∞`;
* every bound on finite tests controls the normalized coefficients on each vector. Let
  `1 ≤ p < ∞`, and suppose that every martingale on a cover `g` that is constant up to time `a` and
  from time `b ≥ a` on, with `g b ∈ Lᵖ`, has a transform with
  `‖z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))‖_p ≤ K ‖g★‖_p`, where `g★` is the running maximum
  (`TauCeti.runningMax`) up to time `b`. Then `‖z' x‖ ≤ K ‖x‖` and `‖v' j x‖ ≤ K ‖x‖` almost
  everywhere, for every `x`. A weak-type bound with `‖·‖_{p, ∞}` on the left gives
  `‖z' x‖ ≤ K ‖x‖` and `‖v' j x‖ ≤ 2 ^ (1 / p) K ‖x‖`.

Since `‖g b‖_p ≤ ‖g★‖_p`, bounds by the terminal value are special cases of these hypotheses. -/
theorem exists_normalized_transform_coefficients
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x) :
    ∃ (z' : Ω → E →L[ℝ] Y) (v' : ℤ → Ω → E →L[ℝ] Y),
      (∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z' ω x) ∧
      (∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v' j ω x) ∧
      (∃ S, MeasurableSet[⨅ j, ℱ j] S ∧ z' = S.indicator z) ∧
      (∃ N : ℤ → Set Ω, (∀ j, MeasurableSet[ℱ (j - 1)] (N j)) ∧
        ∀ j, v' j = (N j).indicator (v j)) ∧
      (∀ A, MeasurableSet[⨅ j, ℱ j] A →
        (∀ B ⊆ A, MeasurableSet[⨅ j, ℱ j] B → μ B ≠ ∞ → μ B = 0) →
        ∀ᵐ ω ∂μ.restrict A, z' ω = 0) ∧
      (∀ j A, MeasurableSet[ℱ (j - 1)] A → IsNonsplitting (ℱ (j - 1)) (ℱ j) μ A →
        ∀ᵐ ω ∂μ.restrict A, v' j ω = 0) ∧
      (∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → ∀ (p : ℝ≥0∞) (n : ℤ), 1 ≤ p → p ≠ ∞ →
        MemLp (f n) p μ → ∀ a, (∀ j ≤ a, f j =ᵐ[μ] f a) → ∀ k,
          martingaleTransform z' v' a f k =ᵐ[μ] martingaleTransform z v a f k) ∧
      (∀ (p K : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
        (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
          (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
          eLpNorm (martingaleTransform z v a g b) p μ ≤ K * eLpNorm (runningMax g b) p μ) →
        ∀ x, (∀ᵐ ω ∂μ, ‖z' ω x‖ₑ ≤ K * ‖x‖ₑ) ∧ ∀ j, ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ K * ‖x‖ₑ) ∧
      (∀ (p K : ℝ≥0∞), 1 ≤ p → p ≠ ∞ →
        (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
          (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
          eLorentzNorm (martingaleTransform z v a g b) p ∞ μ ≤
            K * eLpNorm (runningMax g b) p μ) →
        ∀ x, (∀ᵐ ω ∂μ, ‖z' ω x‖ₑ ≤ K * ‖x‖ₑ) ∧
          ∀ j, ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ 2 ^ (p⁻¹).toReal * K * ‖x‖ₑ) := by
  obtain ⟨z', hz'm, hz'z, hz'0, hz'f, hz'b⟩ := exists_normalized_tail_coefficient (μ := μ) z hz
  obtain ⟨v', hv'm, hv'v, hv'0, hv'f, hv's, hv'w⟩ := exists_normalized_coefficients (μ := μ) v hv
  refine ⟨z', v', hz'm, hv'm, hz'z, hv'v, hz'0, hv'0, fun f hf p n hp hptop hn a ha k ↦ ?_,
    fun p K hp hptop hK x ↦ ⟨hz'b x p K (one_pos.trans_le hp).ne' hptop fun A hA hμA ↦ ?_,
      fun j ↦ hv's j x p K (one_pos.trans_le hp).ne' fun d hd hd1 hdi hd0 ↦
        le_mul_eLpNorm_smul_of_transform_le (N := (eLpNorm · p μ)) hp hK hd (.of_forall hd1) hdi
          hd0 x⟩,
    fun p K hp hptop hK x ↦ ⟨hz'b x p K (one_pos.trans_le hp).ne' hptop fun A hA hμA ↦
        le_mul_eLpNorm_indicator_of_transform_le (N := (eLorentzNorm · p ∞ μ)) hK hA hμA x,
      fun j ↦ hv'w j x p K (one_pos.trans_le hp).ne' hptop fun d hd hd1 hdi hd0 ↦
        le_mul_eLpNorm_smul_of_transform_le (N := (eLorentzNorm · p ∞ μ)) hp hK hd
          (.of_forall hd1) hdi hd0 x⟩⟩
  · filter_upwards [hz'f f hf p n hp hptop hn a ha,
      (eventually_all_finset (Finset.Ioc a k)).2 fun j _ ↦ hv'f f hf j] with ω hω hωj
    simp only [martingaleTransform_apply, hω, Finset.sum_congr rfl hωj]
  · -- A strong bound is also a weak one.
    exact eLorentzNorm_top_le_eLpNorm.trans
      (le_mul_eLpNorm_indicator_of_transform_le (N := (eLpNorm · p μ)) hK hA hμA x)

/-- **Coefficient bounds on martingale differences.** Let `1 ≤ p < ∞` and suppose that every
martingale on a cover `g` that is constant up to time `a` and from time `b ≥ a` on, with
`g b ∈ Lᵖ`, has a transform with
`‖z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))‖_{p, ∞} ≤ K ‖g★‖_p`, where `g★` is the running
maximum (`TauCeti.runningMax`) up to time `b`. If the coefficients `v j` are predictable, then
every martingale on a cover `f` satisfies
`‖v j (f j - f (j - 1))‖ ≤ 2 ^ (1 / p) K ‖f j - f (j - 1)‖` almost everywhere. -/
theorem MartingaleOnCover.ae_eNorm_clm_apply_sub_le {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLorentzNorm (martingaleTransform z v a g b) p ∞ μ ≤ K * eLpNorm (runningMax g b) p μ)
    (j : ℤ) :
    ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ₑ ≤
      2 ^ (p⁻¹).toReal * K * ‖f j ω - f (j - 1) ω‖ₑ := by
  obtain ⟨v', -, -, -, hv'f, -, hv'w⟩ := exists_normalized_coefficients (μ := μ) v hv
  have hC : (((2 : ℝ≥0) ^ (p⁻¹).toReal * K : ℝ≥0) : ℝ≥0∞) = 2 ^ (p⁻¹).toReal * K := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, ENNReal.coe_ofNat]
  have hL (x : E) : ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ ((2 ^ (p⁻¹).toReal * K : ℝ≥0) : ℝ≥0∞) * ‖x‖ₑ :=
    hC ▸ hv'w j x p K (one_pos.trans_le hp).ne' hptop fun d hd hd1 hdi hd0 ↦
      le_mul_eLpNorm_smul_of_transform_le (N := (eLorentzNorm · p ∞ μ)) hp hK hd (.of_forall hd1)
        hdi hd0 x
  filter_upwards [hv'f f hf j,
    ae_eNorm_apply_le_mul_of_forall hL (hf.aestronglyMeasurable_sub j (j - 1))] with ω hω hω'
  rw [← hω, ← hC]
  exact hω'

/-- **Coefficient bounds on initial values.** Let `0 < p < ∞` and suppose that every martingale
on a cover `g` that is constant up to time `a` and from time `b ≥ a` on, with `g b ∈ Lᵖ`, has a
transform with `‖z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))‖_{p, ∞} ≤ K ‖g★‖_p`, as in
`TauCeti.MartingaleOnCover.ae_eNorm_clm_apply_sub_le`. Let the coefficient `z` be measurable for
the tail σ-algebra `⨅ j, ℱ j` on each vector. Then every martingale on a cover `f` that is almost
everywhere constant up to time `a` and has a level in `Lʳ`, `1 ≤ r < ∞`, satisfies
`‖z (f a)‖ ≤ K ‖f a‖` almost everywhere. -/
theorem MartingaleOnCover.ae_eNorm_clm_apply_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    {a : ℤ} (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) {r : ℝ≥0∞} (hr : 1 ≤ r) (hrtop : r ≠ ∞) {n : ℤ}
    (hn : MemLp (f n) r μ) (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hp : p ≠ 0) (hptop : p ≠ ∞) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLorentzNorm (martingaleTransform z v a g b) p ∞ μ ≤ K * eLpNorm (runningMax g b) p μ) :
    ∀ᵐ ω ∂μ, ‖z ω (f a ω)‖ₑ ≤ K * ‖f a ω‖ₑ := by
  obtain ⟨z', -, -, -, hz'f, hz'b⟩ := exists_normalized_tail_coefficient (μ := μ) z hz
  have hL (x : E) : ∀ᵐ ω ∂μ, ‖z' ω x‖ₑ ≤ K * ‖x‖ₑ :=
    hz'b x p K hp hptop fun A hA hμA ↦
      le_mul_eLpNorm_indicator_of_transform_le (N := (eLorentzNorm · p ∞ μ)) hK hA hμA x
  filter_upwards [hz'f f hf r n hr hrtop hn a hfa,
    ae_eNorm_apply_le_mul_of_forall hL
      ((hf.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable] with ω hω hω'
  rw [← hω]
  exact hω'

end FiniteTests

end TauCeti
