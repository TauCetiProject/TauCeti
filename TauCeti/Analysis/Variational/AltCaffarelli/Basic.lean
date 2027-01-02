/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Variational.InnerVariation.Stationary
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Alt–Caffarelli energy and its first inner variation

The *Alt–Caffarelli energy* of a real function `u` on a set `D`, with parameter `Q`, is

`∫_D (|∇u|² + Q² 1_{u > 0}) ∈ [0, ∞]`

(`TauCeti.altCaffarelliEnergy`), written with the pointwise gradient, as is meaningful for
functions differentiable almost everywhere such as locally Lipschitz ones. It is the energy of the
one-phase Bernoulli free boundary problem, which asks that `u` be harmonic where it is positive and
that `|∇u| = Q` on the free boundary `∂{u > 0}`. Stationarity under inner variations is the integral
identity below; it is not claimed here to imply either of these two conditions.

The indicator function of `{u > 0}` is discontinuous, so the volume term of the energy need not be
differentiable along outer variations `u + tφ`. Inner variations `u ∘ Ψ_t`, `Ψ_t x = x + t ξ(x)`,
transport this indicator function, and for a measurable `u` of finite energy on a set `D` the first
inner variation along a compactly supported `C¹` field `ξ` with support in `D` exists and is

`∫_D (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ)`

(`TauCeti.hasFirstInnerVariation_altCaffarelliEnergy`). Hence a measurable `u` of locally
finite energy is stationary on an open set exactly when the integral over that set vanishes for
every smooth field `ξ` with compact support there
(`TauCeti.isInnerVariationStationaryOn_altCaffarelliEnergy_iff`). Locally Lipschitz functions have
locally finite energy (`TauCeti.altCaffarelliEnergy_ne_top_of_locallyLipschitzOn`).

## References

* H. W. Alt, L. A. Caffarelli, *Existence and regularity for a minimum problem with free boundary*,
  J. Reine Angew. Math. 325 (1981), 105–144.
* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace TauCeti

/-! ### The energy -/

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] {Q : ℝ}
  {u : E → ℝ} {D : Set E}

/-- The Alt–Caffarelli energy `∫_D (|∇v|² + Q² 1_{v > 0}) ∈ [0, ∞]` of a real function `v` on a
set `D`, with the pointwise derivative of `v`. -/
noncomputable def altCaffarelliEnergy (Q : ℝ) (v : E → ℝ) (D : Set E) : ℝ≥0∞ :=
  ∫⁻ x in D, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < v y} 1 x)

/-- The defining formula of `TauCeti.altCaffarelliEnergy`. -/
theorem altCaffarelliEnergy_def (Q : ℝ) (v : E → ℝ) (D : Set E) :
    altCaffarelliEnergy Q v D =
      ∫⁻ x in D, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < v y} 1 x) :=
  (rfl)

/-- The Alt–Caffarelli energy is monotone in the domain. -/
theorem altCaffarelliEnergy_mono_set {D' : Set E} (h : D ⊆ D') :
    altCaffarelliEnergy Q u D ≤ altCaffarelliEnergy Q u D' :=
  lintegral_mono_set h

/-- The zero function has zero Alt–Caffarelli energy. -/
@[simp]
theorem altCaffarelliEnergy_zero (Q : ℝ) (D : Set E) :
    altCaffarelliEnergy Q (0 : E → ℝ) D = 0 := by
  simp [altCaffarelliEnergy_def]

private theorem volumeTerm_nonneg {X : Type*} (Q : ℝ) (v : X → ℝ) (x : X) :
    0 ≤ Q ^ 2 * indicator {y | 0 < v y} (1 : X → ℝ) x :=
  mul_nonneg (sq_nonneg _) (indicator_nonneg (by simp) _)

/-- The Alt–Caffarelli energy is the sum of the Dirichlet energy and the volume term. -/
theorem altCaffarelliEnergy_eq_lintegral_add [OpensMeasurableSpace E] (Q : ℝ) (v : E → ℝ)
    (D : Set E) :
    altCaffarelliEnergy Q v D = (∫⁻ x in D, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2)) +
      ∫⁻ x in D, ENNReal.ofReal (Q ^ 2 * indicator {y | 0 < v y} 1 x) := by
  rw [← lintegral_add_left ((measurable_fderiv ℝ v).norm.pow_const 2).ennreal_ofReal]
  simp only [altCaffarelliEnergy_def, ENNReal.ofReal_add (sq_nonneg _) (volumeTerm_nonneg Q v _)]

/-- The Alt–Caffarelli energy is finite exactly when its two terms, the Dirichlet energy density and
the volume term, are both integrable. -/
theorem altCaffarelliEnergy_ne_top_iff [OpensMeasurableSpace E]
    (hu : AEMeasurable u (volume.restrict D)) :
    altCaffarelliEnergy Q u D ≠ ⊤ ↔ IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) D ∧
      IntegrableOn (fun x ↦ Q ^ 2 * indicator {y | 0 < u y} 1 x) D := by
  have h₁ : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (volume.restrict D) :=
    ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun x ↦ Q ^ 2 * indicator {y | 0 < u y} (1 : E → ℝ) x)
      (volume.restrict D) :=
    (aestronglyMeasurable_const.indicator₀
      (nullMeasurableSet_lt aemeasurable_const hu)).const_mul _
  rw [altCaffarelliEnergy_eq_lintegral_add, ENNReal.add_ne_top,
    lintegral_ofReal_ne_top_iff_integrable h₁ (Eventually.of_forall fun x ↦ sq_nonneg _),
    lintegral_ofReal_ne_top_iff_integrable h₂ (Eventually.of_forall (volumeTerm_nonneg Q u)),
    IntegrableOn, IntegrableOn]

/-- A function locally Lipschitz on an open set has finite Alt–Caffarelli energy on its compact
subsets. -/
theorem altCaffarelliEnergy_ne_top_of_locallyLipschitzOn [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Set E} (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    altCaffarelliEnergy Q u S ≠ ⊤ := by
  obtain ⟨K, hK⟩ := hu.exists_forall_norm_fderiv_le_of_isCompact (𝕜 := ℝ) hΩ hS hSΩ
  have h : altCaffarelliEnergy Q u S ≤ ∫⁻ _ in S, ENNReal.ofReal (K ^ 2 + Q ^ 2) := by
    refine setLIntegral_mono' hS.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    gcongr
    · exact hK x hx
    · exact mul_le_of_le_one_right (sq_nonneg _) (indicator_le_self' (by simp) x)
  refine ne_top_of_le_ne_top ?_ h
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.measure_lt_top.ne

end Energy

/-! ### The first inner variation -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : ℝ} {u : E → ℝ} {ξ : E → E} {D Ω : Set E}

/-- **The first inner variation of the Alt–Caffarelli energy.** For a measurable `u` of finite
energy on a set `D` and a compactly supported `C¹` vector field `ξ` with support in `D`, the
Alt–Caffarelli energy has first inner variation
`∫_D (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ)` along `ξ`. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy (hu : AEMeasurable u (volume.restrict D))
    (hfin : altCaffarelliEnergy Q u D ≠ ⊤) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : support ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) u ξ D
      (∫ x in D, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap)) := by
  obtain ⟨hi₁, hi₂⟩ := (altCaffarelliEnergy_ne_top_iff hu).1 hfin
  have hind (v : E → ℝ) (x : E) :
      indicator {y | 0 < v y} (1 : E → ℝ) x = indicator (Ioi 0) (1 : ℝ → ℝ) (v x) := by
    simp [indicator_apply]
  have hW (y : ℝ) : 0 ≤ Q ^ 2 * indicator (Ioi 0) (1 : ℝ → ℝ) y :=
    mul_nonneg (sq_nonneg _) (indicator_nonneg (by simp) _)
  -- The energy is the sum of the Dirichlet energy and of `∫ W(u)` with `W = Q ^ 2 * 1_{(0, ∞)}`.
  have hE : altCaffarelliEnergy (E := E) Q = fun v A ↦
      (∫⁻ x in A, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2)) +
        ∫⁻ x in A, ENNReal.ofReal (Q ^ 2 * indicator (Ioi 0) (1 : ℝ → ℝ) (v x)) := by
    ext v A
    simp only [altCaffarelliEnergy_eq_lintegral_add, hind]
  simp only [hind] at hi₂ ⊢
  rw [hE]
  convert (hasFirstInnerVariation_lintegral_norm_fderiv_sq hi₁ hξ hξc hξD).add
    (hasFirstInnerVariation_lintegral_comp hW hi₂ hξ hξc hξD) using 1
  have hDξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  obtain ⟨S, hS⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous hDξ
  have hdiv {f : E → ℝ} (hf : IntegrableOn f D) :
      IntegrableOn (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) D := by
    simpa only [IntegrableOn, comp_apply, traceCLM_apply] using
      hf.mul_bdd ((traceCLM ℝ E).continuous.comp hDξ).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (traceCLM ℝ E).le_opNorm_of_le (hS x))
  simp only [← norm_gradient_eq_norm_fderiv] at hi₁
  have hi₃ : IntegrableOn (fun x ↦ ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫) D := by
    refine (hi₁.const_mul S).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have h : Continuous fun p : E × (E →L[ℝ] E) ↦ ⟪p.1, p.2 p.1⟫ := by fun_prop
      exact h.comp_aestronglyMeasurable
        ((measurable_gradient u).aestronglyMeasurable.prodMk hDξ.aestronglyMeasurable)
    · calc ‖⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫‖ ≤ ‖∇ u x‖ * (S * ‖∇ u x‖) :=
            (norm_inner_le_norm _ _).trans (by
              gcongr; exact (fderiv ℝ ξ x).le_of_opNorm_le (hS x) _)
        _ = S * ‖∇ u x‖ ^ 2 := by ring
  rw [← integral_neg, ← integral_add]
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  · exact (hi₃.const_mul 2).sub (hdiv hi₁)
  · exact (hdiv hi₂).neg

/-- The integrand of the first inner variation vanishes off the support of `ξ`. -/
private theorem setIntegral_firstInnerVariation_eq_integral (hξD : tsupport ξ ⊆ D) :
    ∫ x in D, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) =
      ∫ x, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hξD h)]

/-- The first inner variation of the Alt–Caffarelli energy on `D`, as an integral over the whole
space: it does not depend on the set `D` containing the topological support of `ξ`, as long as the
energy of `u` on `D` is finite. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy_integral
    (hu : AEMeasurable u (volume.restrict D)) (hfin : altCaffarelliEnergy Q u D ≠ ⊤)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) u ξ D
      (∫ x, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap)) := by
  rw [← setIntegral_firstInnerVariation_eq_integral hξD]
  exact hasFirstInnerVariation_altCaffarelliEnergy hu hfin hξ hξc ((subset_tsupport ξ).trans hξD)

/-- **Stationary points of the Alt–Caffarelli energy.** Let `u` be a measurable function on an open
set `Ω` with finite Alt–Caffarelli energy on every open set with compact closure in `Ω`. Then `u` is
stationary for the Alt–Caffarelli energy under inner variations exactly when
`∫_Ω (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ) = 0` for every smooth vector field `ξ` with
compact support in `Ω`. Stationary points have finite energy on these sets by
`TauCeti.IsInnerVariationStationaryOn.ne_top`. -/
theorem isInnerVariationStationaryOn_altCaffarelliEnergy_iff (hΩ : IsOpen Ω)
    (hu : AEMeasurable u (volume.restrict Ω))
    (hfin : ∀ D, IsOpen D → IsCompact (closure D) → closure D ⊆ Ω → altCaffarelliEnergy Q u D ≠ ⊤) :
    IsInnerVariationStationaryOn (altCaffarelliEnergy Q) u Ω ↔
      ∀ ξ : E → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
        ∫ x in Ω, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
          (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
            LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) = 0 := by
  rw [isInnerVariationStationaryOn_iff]
  refine ⟨fun h ξ hξ hξc hξΩ ↦ ?_, fun h ξ hξ hξc D hD hDc hDΩ hξD ↦ ?_⟩
  · obtain ⟨D, hD, hξD, hDΩ, hDc⟩ :=
      exists_open_between_and_isCompact_closure hξc.isCompact hΩ hξΩ
    rw [setIntegral_firstInnerVariation_eq_integral hξΩ]
    exact (hasFirstInnerVariation_altCaffarelliEnergy_integral
      (hu.mono_set (subset_closure.trans hDΩ)) (hfin D hD hDc hDΩ) (hξ.of_le (mod_cast le_top))
      hξc hξD).unique (h ξ hξ hξc D hD hDc hDΩ hξD)
  · have hDΩ' : D ⊆ Ω := subset_closure.trans hDΩ
    rw [← h ξ hξ hξc (hξD.trans hDΩ'),
      setIntegral_firstInnerVariation_eq_integral (hξD.trans hDΩ')]
    exact hasFirstInnerVariation_altCaffarelliEnergy_integral (hu.mono_set hDΩ')
      (hfin D hD hDc hDΩ) (hξ.of_le (mod_cast le_top)) hξc hξD

end TauCeti
