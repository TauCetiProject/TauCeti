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
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct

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
transport this indicator function, and for a locally Lipschitz `u` of finite energy on an open set
`D` the first inner variation along a `C¹` field `ξ` with compact support in `D` exists and is

`∫_D (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ)`

(`TauCeti.hasFirstInnerVariation_altCaffarelliEnergy`). Hence a locally Lipschitz `u` is stationary
on an open set exactly when the integral over that set vanishes for every smooth field `ξ` with
compact support there
(`TauCeti.isInnerVariationStationaryOn_altCaffarelliEnergy_iff`).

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
  rw [altCaffarelliEnergy_def]
  exact (lintegral_ofReal_ne_top_iff_integrable (h₁.add h₂) (Eventually.of_forall fun x ↦
    add_nonneg (sq_nonneg _) (volumeTerm_nonneg Q u x))).trans
      (integrable_add_iff_of_nonneg h₁ (Eventually.of_forall fun x ↦ sq_nonneg _)
        (Eventually.of_forall (volumeTerm_nonneg Q u)))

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

/-- **The first inner variation of the Alt–Caffarelli energy.** For a locally Lipschitz `u` of
finite energy on an open set `D` and a `C¹` vector field `ξ` with compact support in `D`, the
Alt–Caffarelli energy has first inner variation
`∫_D (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ)` along `ξ`. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy (hD : IsOpen D) (hu : LocallyLipschitzOn D u)
    (hfin : altCaffarelliEnergy Q u D ≠ ⊤) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) u ξ D
      (∫ x in D, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap)) := by
  obtain ⟨hi₁, hi₂⟩ := (altCaffarelliEnergy_ne_top_iff
    (hu.continuousOn.aemeasurable hD.measurableSet)).1 hfin
  -- The energy is `∫ (F(Du) + W(u))` with `F(l) = ‖l‖ ^ 2` and `W = Q ^ 2 * 1_{(0, ∞)}`.
  have hW (v : E → ℝ) (x : E) :
      indicator {y | 0 < v y} (1 : E → ℝ) x = indicator (Ioi 0) (1 : ℝ → ℝ) (v x) := by
    simp [indicator_apply]
  have hE : altCaffarelliEnergy (E := E) Q = fun v A ↦ ∫⁻ x in A, ENNReal.ofReal
      (‖fderiv ℝ v x‖ ^ 2 + Q ^ 2 * indicator (Ioi 0) (1 : ℝ → ℝ) (v x)) := by
    ext v A
    simp only [altCaffarelliEnergy_def, hW]
  -- The derivative of `F` at `Du x` in the direction `Du x ∘ A` is `2 ⟪∇u x, A (∇u x)⟫`.
  have hF (x : E) (A : E →L[ℝ] E) :
      fderiv ℝ (fun l : StrongDual ℝ E ↦ ‖l‖ ^ 2) (fderiv ℝ u x) ((fderiv ℝ u x).comp A) =
        2 * ⟪∇ u x, A (∇ u x)⟫ := by
    rw [fderiv_norm_sq_apply, two_smul, add_apply, ← two_mul,
      innerSL_apply_apply, StrongDual.inner_eq_inner_toDual_symm, toDual_symm_apply, ← gradient,
      ContinuousLinearMap.comp_apply, inner_gradient_left]
  simp only [hW] at hi₂ ⊢
  simpa only [hE, hF, norm_gradient_eq_norm_fderiv] using
    hasFirstInnerVariation_lintegral_fderiv_add (F := fun l : StrongDual ℝ E ↦ ‖l‖ ^ 2)
      (W := fun y ↦ Q ^ 2 * indicator (Ioi 0) 1 y) hD (contDiff_norm_sq ℝ)
      (fun _ _ ↦ add_nonneg (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (indicator_nonneg (by simp) _))) hu hi₁ hi₂ hξ hξc hξD

/-- The first inner variation of the Alt–Caffarelli energy of a locally Lipschitz `u` on an open set
`Ω`, along a `C¹` vector field `ξ`, as an integral over `Ω`: it is the same on every open set `D`
containing the support of `ξ` and with compact closure in `Ω`. The energy of `u` on `D` is then
finite. -/
theorem hasFirstInnerVariation_altCaffarelliEnergy_of_isCompact_closure (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (hDΩ : closure D ⊆ Ω) (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξD : tsupport ξ ⊆ D) :
    HasFirstInnerVariation (altCaffarelliEnergy Q) u ξ D
      (∫ x in Ω, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
        (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
          LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap)) := by
  have hDΩ' : D ⊆ Ω := subset_closure.trans hDΩ
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hDΩ' fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx.2 (hξD h)]]
  exact hasFirstInnerVariation_altCaffarelliEnergy hD (hu.mono hDΩ')
    (ne_top_of_le_ne_top (altCaffarelliEnergy_ne_top_of_locallyLipschitzOn hΩ hu hDc hDΩ)
      (altCaffarelliEnergy_mono_set subset_closure)) hξ hξc hξD

/-- **Stationary points of the Alt–Caffarelli energy.** A locally Lipschitz `u` on an open set `Ω`
is stationary for the Alt–Caffarelli energy under inner variations exactly when
`∫_Ω (2 ⟪∇u, Dξ ∇u⟫ - (|∇u|² + Q² 1_{u > 0}) div ξ) = 0` for every smooth vector field `ξ` with
compact support in `Ω`. -/
theorem isInnerVariationStationaryOn_altCaffarelliEnergy_iff (hΩ : IsOpen Ω)
    (hu : LocallyLipschitzOn Ω u) :
    IsInnerVariationStationaryOn (altCaffarelliEnergy Q) u Ω ↔
      ∀ ξ : E → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
        ∫ x in Ω, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
          (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
            LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) = 0 := by
  rw [isInnerVariationStationaryOn_iff]
  refine ⟨fun h ξ hξ hξc hξΩ ↦ ?_, fun h ξ hξ hξc D hD hDc hDΩ hξD ↦ ?_⟩
  · obtain ⟨D, hD, hξD, hDΩ, hDc⟩ :=
      exists_open_between_and_isCompact_closure hξc.isCompact hΩ hξΩ
    exact (hasFirstInnerVariation_altCaffarelliEnergy_of_isCompact_closure hΩ hu hD hDc hDΩ
      (hξ.of_le (mod_cast le_top)) hξc hξD).unique (h ξ hξ hξc D hD hDc hDΩ hξD)
  · rw [← h ξ hξ hξc (hξD.trans (subset_closure.trans hDΩ))]
    exact hasFirstInnerVariation_altCaffarelliEnergy_of_isCompact_closure hΩ hu hD hDc hDΩ
      (hξ.of_le (mod_cast le_top)) hξc hξD

end TauCeti
