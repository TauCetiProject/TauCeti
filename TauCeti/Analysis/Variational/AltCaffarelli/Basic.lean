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

omit [MeasureSpace E] in
private theorem density_nonneg (Q : ℝ) (v : E → ℝ) (x : E) :
    0 ≤ ‖fderiv ℝ v x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < v y} 1 x :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (indicator_nonneg (by simp) _))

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

/-- The two terms of the Alt–Caffarelli density are integrable where the energy is finite. -/
private theorem integrableOn_of_altCaffarelliEnergy_ne_top (hD : MeasurableSet D)
    (hu : ContinuousOn u D) (hfin : altCaffarelliEnergy Q u D ≠ ⊤) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) D ∧
      IntegrableOn (fun x ↦ Q ^ 2 * indicator {y | 0 < u y} 1 x) D := by
  have h₁ : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (volume.restrict D) :=
    ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable (fun x ↦ Q ^ 2 * indicator {y | 0 < u y} (1 : E → ℝ) x)
      (volume.restrict D) :=
    (aestronglyMeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const
      (hu.aemeasurable hD))).const_mul _
  have hsum : IntegrableOn
      (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) D :=
    (lintegral_ofReal_ne_top_iff_integrable (h₁.add h₂)
      (Eventually.of_forall (density_nonneg Q u))).1 hfin
  have h₀ (x : E) : 0 ≤ Q ^ 2 * indicator {y | 0 < u y} (1 : E → ℝ) x :=
    mul_nonneg (sq_nonneg _) (indicator_nonneg (by simp) _)
  refine ⟨hsum.mono' h₁ (Eventually.of_forall fun x ↦ ?_),
    hsum.mono' h₂ (Eventually.of_forall fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (h₀ x)
  · rw [Real.norm_of_nonneg (h₀ x)]
    exact le_add_of_nonneg_left (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_norm_sq_dual : ContDiff ℝ 1 fun l : E →L[ℝ] ℝ ↦ ‖l‖ ^ 2 := by
  simpa only [LinearIsometryEquiv.norm_map] using ((toDual ℝ E).symm.contDiff (n := 1)).norm_sq ℝ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `l ↦ ‖l‖ ^ 2` at `Du x` in the direction `Du x ∘ A` is
`2 ⟪∇u x, A (∇u x)⟫`. -/
private theorem fderiv_norm_sq_dual_apply_comp (u : E → ℝ) (x : E) (A : E →L[ℝ] E) :
    fderiv ℝ (fun l : E →L[ℝ] ℝ ↦ ‖l‖ ^ 2) (fderiv ℝ u x) ((fderiv ℝ u x).comp A) =
      2 * ⟪∇ u x, A (∇ u x)⟫ := by
  have h := ((toDual ℝ E).symm.hasFDerivAt (x := fderiv ℝ u x)).norm_sq
  simp only [LinearIsometryEquiv.norm_map] at h
  have key : ⟪(toDual ℝ E).symm (fderiv ℝ u x), (toDual ℝ E).symm ((fderiv ℝ u x).comp A)⟫ =
      ⟪∇ u x, A (∇ u x)⟫ := by
    rw [real_inner_comm, toDual_symm_apply, gradient, toDual_symm_apply,
      ContinuousLinearMap.comp_apply]
  rw [h.fderiv, ← key]
  simp [-toDual_symm_apply]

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
  obtain ⟨hi₁, hi₂⟩ :=
    integrableOn_of_altCaffarelliEnergy_ne_top hD.measurableSet hu.continuousOn hfin
  have hξD' : support ξ ⊆ D := (subset_tsupport ξ).trans hξD
  have hF := contDiff_norm_sq_dual (E := E)
  -- The gradient term is an energy `∫ F(Du)`; the volume term is transported by `Ψ_t`.
  have e₁ := eventually_integrableOn_comp_innerVariation hD hF hu hi₁ hξ hξc hξD
  have e₂ := eventually_integrableOn_comp_add_smul hi₂ hξ hξc hξD'
  have d₁ := hasDerivAt_integral_comp_innerVariation_of_integrableOn hD hF hu hi₁ hξ hξc hξD
  have d₂ := hasDerivAt_setIntegral_comp_add_smul hi₂ hξ hξc hξD'
  refine .of_integral (μ := volume) (f := fun t x ↦ ‖fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x‖ ^ 2 +
      Q ^ 2 * indicator {y | 0 < u y} 1 (x + t • ξ x))
    (Eventually.of_forall fun t ↦ rfl) (Eventually.of_forall fun t ↦
      Eventually.of_forall (density_nonneg Q (u ∘ fun y ↦ y + t • ξ y)))
    (by filter_upwards [e₁, e₂] with t h₁ h₂ using h₁.add h₂) ?_
  refine ((d₁.add d₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hDξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
    have hdiv : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap :=
      continuous_trace.comp hDξ
    obtain ⟨S, hS⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous hDξ
    obtain ⟨S', hS'⟩ := ((hξc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E ↦
      LinearMap.trace ℝ E A.toLinearMap) (by simp)).exists_bound_of_continuous hdiv
    simp only [fderiv_norm_sq_dual_apply_comp, ← norm_gradient_eq_norm_fderiv] at hi₁ ⊢
    have hi₃ : IntegrableOn (fun x ↦ 2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫) D := by
      refine ((hi₁.const_mul S).mono' ?_ (Eventually.of_forall fun x ↦ ?_)).const_mul 2
      · have h : Continuous fun p : E × (E →L[ℝ] E) ↦ ⟪p.1, p.2 p.1⟫ := by fun_prop
        exact h.comp_aestronglyMeasurable
          ((measurable_gradient u).aestronglyMeasurable.prodMk hDξ.aestronglyMeasurable)
      · calc ‖⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫‖ ≤ ‖∇ u x‖ * (S * ‖∇ u x‖) :=
              (norm_inner_le_norm _ _).trans (by
                gcongr; exact (fderiv ℝ ξ x).le_of_opNorm_le (hS x) _)
          _ = S * ‖∇ u x‖ ^ 2 := by ring
    rw [← integral_neg, ← integral_add]
    · exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    · exact hi₃.sub (hi₁.mul_bdd (c := S') hdiv.aestronglyMeasurable (Eventually.of_forall hS'))
    · exact (hi₂.mul_bdd (c := S') hdiv.aestronglyMeasurable (Eventually.of_forall hS')).neg
  · filter_upwards [e₁, e₂] with t h₁ h₂ using integral_add h₁ h₂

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
  have key {ξ : E → E} (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ) {D : Set E}
      (hD : IsOpen D) (hDc : IsCompact (closure D)) (hDΩ : closure D ⊆ Ω) (hξD : tsupport ξ ⊆ D) :
      HasFirstInnerVariation (altCaffarelliEnergy Q) u ξ D
        (∫ x in Ω, (2 * ⟪∇ u x, fderiv ℝ ξ x (∇ u x)⟫ -
          (‖∇ u x‖ ^ 2 + Q ^ 2 * indicator {y | 0 < u y} 1 x) *
            LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap)) := by
    have hDΩ' : D ⊆ Ω := subset_closure.trans hDΩ
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hDΩ']
    · exact hasFirstInnerVariation_altCaffarelliEnergy hD (hu.mono hDΩ')
        (ne_top_of_le_ne_top (altCaffarelliEnergy_ne_top_of_locallyLipschitzOn hΩ hu hDc hDΩ)
          (altCaffarelliEnergy_mono_set subset_closure))
        (hξ.of_le (mod_cast le_top)) hξc hξD
    · intro x hx
      simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx.2 (hξD h)]
  rw [isInnerVariationStationaryOn_iff]
  refine ⟨fun h ξ hξ hξc hξΩ ↦ ?_, fun h ξ hξ hξc D hD hDc hDΩ hξD ↦ ?_⟩
  · obtain ⟨D, hD, hξD, hDΩ, hDc⟩ :=
      exists_open_between_and_isCompact_closure hξc.isCompact hΩ hξΩ
    exact (key hξ hξc hD hDc hDΩ hξD).unique (h ξ hξ hξc D hD hDc hDΩ hξD)
  · rw [← h ξ hξ hξc (hξD.trans (subset_closure.trans hDΩ))]
    exact key hξ hξc hD hDc hDΩ hξD

end TauCeti
