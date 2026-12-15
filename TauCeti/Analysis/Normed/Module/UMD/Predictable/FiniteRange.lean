/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
public import TauCeti.Probability.Martingale.Transform.Simple
import TauCeti.Probability.Martingale.Burkholder.Simple

/-!
# Predictable phase bounds for finite-range martingales

A UMD cube bound controls predictable phase transforms of finite-range martingales
with the same constant. The initial coefficient may be measurable at the initial
level, and each later coefficient is measurable at the preceding level. Coefficients
have finite ranges through the horizon; their phase condition holds almost everywhere.
This includes all finite probability models with arbitrary atom masses.

The measure may be infinite, provided its restriction to the initial sigma-algebra is
sigma-finite. Adaptation, local centering, finite ranges and coefficient conditions
are required only through the terminal time; global integrability is unnecessary.
The exponent may be any finite extended exponent, including zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 300–301 and 329–336.
* The Tau Ceti contributors, [General-filtration deterministic transfer]
  (https://github.com/TauCetiProject/TauCeti/pull/59912), source of the finite-range
  envelope argument generalized here to predictable coefficients.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

/-- A cube bound controls predictable phase transforms of adapted simple paths whose
increments are centered on finite-measure events through the horizon. The initial phase
is measurable at time zero; subsequent phases are measurable at the preceding time.
The initial conditioning measure is sigma-finite, and phases need only hold almost everywhere. -/
theorem CubeBound.eLpNorm_predictableTransform_phase_le [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hp : p ≠ ∞)
    (X : (j : ℕ) → @SimpleFunc Ω (F j) E)
    (a₀ : @SimpleFunc Ω (F 0) 𝕜) (a : (j : ℕ) → @SimpleFunc Ω (F j) 𝕜)
    (hX : ∀ j < n, ∀ A, MeasurableSet[F j] A → μ A < ∞ →
      ∫ ω in A, (X (j + 1) ω - X j ω) ∂μ = 0)
    (ha₀ : ∀ᵐ ω ∂μ, ‖a₀ ω‖ = 1) (ha : ∀ j < n, ∀ᵐ ω ∂μ, ‖a j ω‖ = 1) :
    eLpNorm (SimpleFunc.predictableTransform
      (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
        (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (X 0))) X a n) p μ ≤ C * eLpNorm (X n) p μ := by
  let Y := SimpleFunc.predictableTransform
    (@SimpleFunc.map Ω (𝕜 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕜 E (F 0) a₀ (X 0))) X a
  by_cases hp0 : p = 0
  · subst p
    exact (eLpNorm_exponent_zero
      ((Y n).stronglyMeasurable.mono (F.le n)).aestronglyMeasurable).le.trans zero_le
  have hpos := ENNReal.toReal_pos hp0 hp
  have hC' : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    rwa [ENNReal.ofReal_toReal hp]
  exact (hC'.zigzagConcave_burkholderEnvelope hpos).eLpNorm_simple_martingale_transform_le
    hp C (hC'.le_burkholderEnvelope hpos) (Nat.zero_le n)
    (fun j _ hj ↦ hX j hj) (fun j _ hj ↦ ha j hj)
    (fun j _ _ ↦ .of_forall fun ω ↦ SimpleFunc.predictableTransform_succ_apply _ _ _ j ω)
    (ha₀.mono fun ω hω ↦ by
      simpa only [Y, SimpleFunc.coe_predictableTransform, scalarTransform_zero, Nat.rec_zero]
        using hC'.burkholderEnvelope_nonpos_of_norm_eq_one hpos (X 0 ω) hω)

/-- A cube bound controls finite-range predictable phase transforms of adapted finite-range
paths with locally centered increments, including a measurable initial phase. The initial
conditioning measure is sigma-finite; the ambient measure need not be finite. All path and
coefficient conditions apply only through `n`, and phases need only hold almost everywhere. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_phase_le_of_finite_range
    [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) {f : ℕ → Ω → E}
    (hf : ∀ j ≤ n, StronglyMeasurable[F j] (f j))
    (hcenter : ∀ j < n, ∀ A, MeasurableSet[F j] A → μ A < ∞ →
      ∫ ω in A, (f (j + 1) ω - f j ω) ∂μ = 0) (hp : p ≠ ∞)
    (hfin : ∀ j ≤ n, (range (f j)).Finite) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hvfin : ∀ j ≤ n, (range (v j)).Finite)
    (hvphase : ∀ j ≤ n, ∀ᵐ ω ∂μ, ‖v j ω‖ = 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  -- Freeze the data at the horizon to construct bundled simple paths at every time.
  let X (j : ℕ) : @SimpleFunc Ω (F j) E :=
    @StronglyMeasurable.toSimpleFunc Ω E (F j) _ _ _
      ((hf (min j n) (min_le_right j n)).mono (F.mono (min_le_left j n)))
      (hfin _ (min_le_right j n))
  have hX (j : ℕ) (hj : j ≤ n) : ⇑(X j) = f j := by
    simp only [X, StronglyMeasurable.coe_toSimpleFunc, min_eq_left hj]
  let a₀ : @SimpleFunc Ω (F 0) 𝕜 :=
    @StronglyMeasurable.toSimpleFunc Ω 𝕜 (F 0) _ _ _ (hv 0 (Nat.zero_le n))
      (hvfin 0 (Nat.zero_le n))
  let a (j : ℕ) : @SimpleFunc Ω (F j) 𝕜 :=
    @StronglyMeasurable.toSimpleFunc Ω 𝕜 (F j) _ _ _
      ((hv (min (j + 1) n) (min_le_right _ _)).mono (F.mono (by omega)))
      (hvfin _ (min_le_right _ _))
  have ha (j : ℕ) (hj : j < n) : ⇑(a j) = v (j + 1) := by
    simp only [a, StronglyMeasurable.coe_toSimpleFunc, min_eq_left (by omega : j + 1 ≤ n)]
  have hbound := hC.eLpNorm_predictableTransform_phase_le (n := n) hp X a₀ a
    (fun j hj A hA hμA ↦ by
      simpa only [hX j (by omega), hX (j + 1) (by omega)] using hcenter j hj A hA hμA)
    (by simpa only [a₀, StronglyMeasurable.coe_toSimpleFunc] using hvphase 0 (Nat.zero_le n))
    (fun j hj ↦ by simpa only [ha j hj] using hvphase (j + 1) (by omega))
  rw [SimpleFunc.coe_predictableTransform,
    scalarTransform_congr_coeff _ (w := v) (by
      intro j hj
      cases j with
      | zero => simp only [Nat.rec_zero, a₀, StronglyMeasurable.coe_toSimpleFunc]
      | succ j => exact ha j (by omega)),
    eLpNorm_congr_ae (scalarTransform_congr_ae v
      (fun j hj ↦ .of_forall fun ω ↦ congrFun (hX j hj) ω)), hX n le_rfl] at hbound
  exact hbound

end TauCeti.UMD
