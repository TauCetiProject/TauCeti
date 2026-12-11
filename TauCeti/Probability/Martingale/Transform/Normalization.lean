/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.MultiplierBound
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.Martingale.Convergence.PurelyInfinite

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
these hypotheses. The bounds on `v'` come from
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
open scoped ENNReal

namespace TauCeti

variable {Ω E Y : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Filtration ℤ m₀}

/-- **Normalized coefficients of a martingale transform.** Let `ℱ` be a σ-finite filtration indexed
by `ℤ` and let `v j : Ω → E →L[ℝ] Y` be predictable coefficient fields: `ω ↦ v j ω x` is strongly
`ℱ (j - 1)`-measurable for every `x`. There are predictable fields `v' j`, each equal pointwise to
`v j` or to `0`, such that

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
      (∀ j ω, v' j ω = v j ω ∨ v' j ω = 0) ∧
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
  have happ (j : ℤ) (ω : Ω) (x : E) :
      (N j)ᶜ.indicator (v j) ω x = (N j)ᶜ.indicator (fun ω ↦ v j ω x) ω := by
    by_cases hω : ω ∈ N j <;> simp [hω]
  -- Off `N j` the normalized field is `v j`; on `N j` it vanishes, so a bound for `v j x`
  -- almost everywhere off `N j` is a bound for the normalized field everywhere.
  have hbound (j : ℤ) (x : E) {C : ℝ≥0∞} (h : ∀ᵐ ω ∂μ.restrict (N j)ᶜ, ‖v j ω x‖ₑ ≤ C) :
      ∀ᵐ ω ∂μ, ‖(N j)ᶜ.indicator (v j) ω x‖ₑ ≤ C := by
    refine ae_of_ae_restrict_of_ae_restrict_compl (N j) ?_ ?_
    · filter_upwards [ae_restrict_mem (hN₀ j)] with ω hω
      simp [hω]
    · filter_upwards [h, ae_restrict_mem (hN₀ j).compl] with ω hω hωN
      rwa [happ, indicator_of_mem hωN]
  -- The tests for `v j` are tests for the multiplier `ω ↦ v j ω x`.
  have htest (j : ℤ) (x : E) {d : Ω → ℝ} (hd : StronglyMeasurable[ℱ j] d) (p : ℝ≥0∞) :
      (fun ω ↦ v j ω (d ω • x)) = (fun ω ↦ d ω • v j ω x) ∧
        eLpNorm (fun ω ↦ d ω • x) p μ = eLpNorm d p μ * ‖x‖ₑ :=
    ⟨funext fun ω ↦ (v j ω).map_smul _ _,
      ((hd.mono (ℱ.le j)).aestronglyMeasurable).eLpNorm_smul_const x p⟩
  refine ⟨fun j ↦ (N j)ᶜ.indicator (v j), fun j x ↦ ?_, fun j ω ↦ ?_, fun j A hA hAs ↦ ?_,
    fun f hf j ↦ ?_, fun j x p K hp h ↦ hbound j x ?_, fun j x p K hp hptop h ↦ hbound j x ?_⟩
  · simp_rw [happ]
    exact (hv j x).indicator (hNm j).compl
  · by_cases hω : ω ∈ N j <;> simp [hω]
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
`z'`, equal pointwise to `z` or to `0`, such that

* `z'` vanishes almost everywhere on every tail event all of whose tail-measurable subsets of finite
  measure are null;
* `z'` and `z` agree almost everywhere on the initial value `f a` of every martingale on a cover
  with a level in `Lᵖ`, `1 ≤ p < ∞`, that is constant up to time `a`;
* if `‖z (1_A • x)‖_{p, ∞} ≤ K ‖1_A • x‖_p` for every tail event `A` of finite measure, where
  `0 < p < ∞`, then `‖z' x‖ ≤ K ‖x‖` almost everywhere. -/
theorem exists_normalized_tail_coefficient [SigmaFiniteFiltration μ ℱ] (z : Ω → E →L[ℝ] Y)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x) :
    ∃ z' : Ω → E →L[ℝ] Y, (∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z' ω x) ∧
      (∀ ω, z' ω = z ω ∨ z' ω = 0) ∧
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
  -- The tail trim is s-finite, as a trim of the σ-finite trim at level `0`.
  have : SFinite (μ.trim hle) := by
    have : SFinite ((μ.trim (ℱ.le 0)).trim (iInf_le (fun j ↦ ℱ j) 0)) := inferInstance
    rwa [trim_trim] at this
  -- `S` is the σ-finite part of the tail and `Sᶜ` its purely infinite part.
  set S := (μ.trim hle).sigmaFiniteSet
  have hS : MeasurableSet[⨅ j, ℱ j] S := measurableSet_sigmaFiniteSet
  have hS₀ : MeasurableSet S := hle S hS
  have happ (ω : Ω) (x : E) : S.indicator z ω x = S.indicator (fun ω ↦ z ω x) ω := by
    by_cases hω : ω ∈ S <;> simp [hω]
  refine ⟨S.indicator z, fun x ↦ ?_, fun ω ↦ ?_, fun A hA hAfin ↦ ?_,
    fun f hf p n hp hptop hn a ha ↦ ?_, fun x p K hp0 hptop h ↦ ?_⟩
  · simp_rw [happ]
    exact (hz x).indicator hS
  · by_cases hω : ω ∈ S <;> simp [hω]
  · -- `A ∩ S` is null, since every tail event in `A` has measure `0` or `∞`.
    have hAS : μ (A ∩ S) = 0 := by
      rw [← trim_measurableSet_eq hle (hA.inter hS)]
      exact @measure_inter_eq_zero_of_forall_measure_eq_zero_or_top Ω (⨅ j, ℱ j) (μ.trim hle) A S
        hA (fun u hu hum ↦ by
          rw [trim_measurableSet_eq hle hum]
          exact or_iff_not_imp_right.2 (hAfin u hu hum)) _
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hAS),
      ae_restrict_mem (hle A hA)] with ω hω hωA
    exact indicator_of_notMem (fun h ↦ hω ⟨hωA, h⟩) _
  · -- On the purely infinite part `Sᶜ` of the tail, `f a` vanishes.
    have hSc (A : Set Ω) (hA : MeasurableSet[⨅ j, ℱ j] A) :
        μ.restrict Sᶜ A = 0 ∨ μ.restrict Sᶜ A = ∞ := by
      have h := restrict_compl_sigmaFiniteSet_eq_zero_or_top (μ.trim hle) A
      rwa [restrict_trim hle μ hS.compl, trim_measurableSet_eq hle hA] at h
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
        rwa [happ, indicator_of_mem hωS]
      · filter_upwards [ae_restrict_mem hS₀.compl] with ω hωS
        simp [indicator_of_notMem hωS]
    · have hzA : (fun ω ↦ z ω (A.indicator (fun _ ↦ x) ω)) = A.indicator fun ω ↦ z ω x :=
        funext fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]
      have := h A hA hμA
      rwa [hzA, eLpNorm_indicator_const (hle A hA).nullMeasurableSet hp0 hptop, one_div,
        ← ENNReal.toReal_inv, ← mul_assoc] at this

end TauCeti
