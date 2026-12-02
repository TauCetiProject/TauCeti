/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute

/-!
# The Leray projection on `H¹`

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`. The Leray
projection `ℙ` of `L²(μ; E)` commutes with translations, hence with weak derivatives
(`TauCeti.HasWeakFDerivOn.exists_lerayProjection`): if `u ∈ L²` has a weak derivative `∇u ∈ L²`,
then `ℙu` has the weak derivative `w ↦ ℙ (∇u w)`. Since `ℙu` is solenoidal, `ℙ` maps
`H¹(E; E)` into `H¹_σ(E)`. This file packages it as a bounded operator
`TauCeti.SolenoidalW1p.lerayProjectionL : H¹(E; E) →L[ℝ] H¹_σ(E)`, and shows that it is onto,
because it restricts to the identity on `H¹_σ(E)`.

Boundedness follows from the closed graph theorem: if `uₙ → u` in `H¹` and `ℙuₙ → v` in `H¹_σ`,
then the fields converge in `L²`, so `v = ℙu` by the continuity of `ℙ` on `L²`. The gradient energy
does not increase,
`∫ ‖∇ℙu‖_HS² ≤ ∫ ‖∇u‖_HS²`
(`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDerivL_lerayProjectionL_le`).

## Main declarations

* `TauCeti.SolenoidalW1p.lerayProjectionL`: the Leray projection `H¹(E; E) →L[ℝ] H¹_σ(E)`.
* `TauCeti.SolenoidalW1p.topBaseL_subtypeₗᵢ_lerayProjectionL`: its field is the Leray projection
  of the field, and `TauCeti.SolenoidalW1p.apply_compLpL_weakFDerivL_lerayProjectionL`: its weak
  derivative in each direction is the Leray projection of that of the field, which follows from
  `TauCeti.SolenoidalW1p.hasWeakFDerivOn_lerayProjectionL`.
* `TauCeti.SolenoidalW1p.lerayProjectionL_subtypeₗᵢ`: it is the identity on `H¹_σ(E)`, so
  `TauCeti.SolenoidalW1p.surjective_lerayProjectionL`: `ℙ` maps `H¹(E; E)` onto `H¹_σ(E)`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter I, §1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

/-- The Leray projection of the field of an element of `H¹(E; E)`, with a weak derivative, as an
element of `H¹(E; E)`. -/
private def lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) :=
  WeakDerivStep.mk _
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm
      (lerayProjection μ (WeakDerivStep.topBaseL _ u)))
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm
      (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose) <| by
    have h := (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose_spec.1
    have hf : ⇑(ContinuousLinearMap.id ℝ _ (castLpₗᵢ (𝕜 := ℝ)
        (Measure.restrict_coe_opens_top μ).symm (lerayProjection μ (WeakDerivStep.topBaseL _ u)))) =
          ⇑(lerayProjection μ (WeakDerivStep.topBaseL _ u)) :=
      funext (coeFn_castLpₗᵢ _ _)
    rw [hf, funext (coeFn_castLpₗᵢ (𝕜 := ℝ) _ _)]
    exact h

private theorem topBaseL_lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (lerayProjectionAux u) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) := by
  rw [WeakDerivStep.topBaseL_apply, lerayProjectionAux, WeakDerivStep.prev_mk,
    ContinuousLinearMap.id_apply, ← castLpₗᵢ_symm (Measure.restrict_coe_opens_top μ),
    LinearIsometryEquiv.apply_symm_apply]

/-- The Leray projection `H¹(E; E) → H¹_σ(E)` as a linear map. -/
private def lerayProjectionₗ :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) →ₗ[ℝ]
      SolenoidalW1p E 2 μ where
  toFun u := mk (lerayProjectionAux u) <| by
    rw [mem_solenoidalW1pSubmodule_iff, topBaseL_lerayProjectionAux]
    exact lerayProjection_apply_mem _
  map_add' u v := ext <| WeakDerivStep.topBaseL_injective Function.injective_id <| by
    simp only [subtypeₗᵢ_mk, map_add, topBaseL_lerayProjectionAux]
  map_smul' c u := ext <| WeakDerivStep.topBaseL_injective Function.injective_id <| by
    simp only [subtypeₗᵢ_mk, map_smul, topBaseL_lerayProjectionAux, RingHom.id_apply]

private theorem coe_toLpL_lerayProjectionₗ
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    (toLpL E 2 μ (lerayProjectionₗ u) : Lp E 2 μ) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) := by
  simp only [coe_toLpL_apply, lerayProjectionₗ, LinearMap.coe_mk, AddHom.coe_mk, subtypeₗᵢ_mk,
    topBaseL_lerayProjectionAux]

/-- The Leray projection `H¹(E; E) → H¹_σ(E)` is continuous, by the closed graph theorem. -/
private theorem continuous_lerayProjectionₗ :
    Continuous (lerayProjectionₗ (E := E) (μ := μ)) := by
  -- The fields converge in `L²` on both sides, so the limits agree in `L²_σ`.
  have key : ∀ (u : ℕ → WeakDerivStep μ ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) x
      (y : SolenoidalW1p E 2 μ), Tendsto u atTop (nhds x) →
        Tendsto (lerayProjectionₗ ∘ u) atTop (nhds y) → y = lerayProjectionₗ x := by
    intro u x y hu hy
    have h₁ : Tendsto (fun n ↦ (toLpL E 2 μ (lerayProjectionₗ (u n)) : Lp E 2 μ)) atTop
        (nhds (toLpL E 2 μ y : Lp E 2 μ)) :=
      (continuous_subtypeVal.comp (toLpL E 2 μ).continuous).continuousAt.tendsto.comp hy
    have h₂ : Tendsto (fun n ↦ (toLpL E 2 μ (lerayProjectionₗ (u n)) : Lp E 2 μ)) atTop
        (nhds (lerayProjection μ (WeakDerivStep.topBaseL _ x))) := by
      simp only [coe_toLpL_lerayProjectionₗ]
      exact ((lerayProjection μ).continuous.comp
        (WeakDerivStep.topBaseL _).continuous).continuousAt.tendsto.comp hu
    refine toLpL_injective (Subtype.ext ?_)
    rw [tendsto_nhds_unique h₁ h₂, coe_toLpL_lerayProjectionₗ]
  -- The spaces are named explicitly: inferring them from `lerayProjectionₗ` times out.
  exact LinearMap.continuous_of_seq_closed_graph (𝕜 := ℝ) (E := WeakDerivStep μ ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) (F := SolenoidalW1p E 2 μ)
    lerayProjectionₗ key

variable (μ) in
/-- **The Leray projection on `H¹`.** For a field `u ∈ H¹(E; E)`, the Leray projection `ℙu` lies
in `H¹_σ(E)` (`TauCeti.SolenoidalW1p.topBaseL_subtypeₗᵢ_lerayProjectionL`), and `u ↦ ℙu` is
bounded from `H¹(E; E)` to `H¹_σ(E)`. -/
def lerayProjectionL :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      SolenoidalW1p E 2 μ where
  toLinearMap := lerayProjectionₗ
  cont := continuous_lerayProjectionₗ

/-- **The field of `ℙu` is the Leray projection of the field of `u`.** -/
theorem topBaseL_subtypeₗᵢ_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (subtypeₗᵢ E 2 μ (lerayProjectionL μ u)) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) := by
  rw [← coe_toLpL_apply]
  exact coe_toLpL_lerayProjectionₗ u

/-- **`ℙu` has the weak derivative of its `H¹_σ` class:** the Leray projection of the field of
`u ∈ H¹(E; E)` has the weak derivative `∇ℙu = weakFDerivL (ℙu)`. -/
theorem hasWeakFDerivOn_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    HasWeakFDerivOn μ ⊤ (lerayProjection μ (WeakDerivStep.topBaseL _ u))
      (weakFDerivL E 2 μ (lerayProjectionL μ u)) := by
  have h := WeakDerivStep.hasWeakFDerivOn_topBaseL _ (subtypeₗᵢ E 2 μ (lerayProjectionL μ u))
  rwa [topBaseL_subtypeₗᵢ_lerayProjectionL, ← weakFDerivL_apply] at h

/-- **The weak derivative of `ℙu` is the Leray projection of the weak derivative of `u`**, in each
direction `w`: `∂_w ℙu = ℙ ∂_w u`. -/
theorem apply_compLpL_weakFDerivL_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))))
    (w : E) :
    (ContinuousLinearMap.apply ℝ E w).compLpL 2 μ (weakFDerivL E 2 μ (lerayProjectionL μ u)) =
      lerayProjection μ ((ContinuousLinearMap.apply ℝ E w).compLpL 2 μ
        (WeakDerivStep.topWeakFDerivL _ u)) := by
  obtain ⟨D, hD, hDw⟩ := (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection
  have hae : ⇑(weakFDerivL E 2 μ (lerayProjectionL μ u)) =ᵐ[μ] D := by
    simpa using (hasWeakFDerivOn_lerayProjectionL u).ae_eq hD
  rw [← hDw, Lp.ext hae]

/-- **The Leray projection does not increase the gradient energy on `H¹`:**
`∫ ‖∇ℙu‖_HS² ≤ ∫ ‖∇u‖_HS²`, with pointwise Hilbert–Schmidt norms. -/
theorem integral_sq_hilbertSchmidtNorm_weakFDerivL_lerayProjectionL_le
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    ∫ x, (weakFDerivL E 2 μ (lerayProjectionL μ u) x).hilbertSchmidtNorm ^ 2 ∂μ ≤
      ∫ x, (WeakDerivStep.topWeakFDerivL _ u x).hilbertSchmidtNorm ^ 2 ∂μ := by
  exact HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u) (hasWeakFDerivOn_lerayProjectionL u)

/-- **The Leray projection is the identity on `H¹_σ`.** -/
theorem lerayProjectionL_subtypeₗᵢ (v : SolenoidalW1p E 2 μ) :
    lerayProjectionL μ (subtypeₗᵢ E 2 μ v) = v := by
  refine ext (WeakDerivStep.topBaseL_injective Function.injective_id ?_)
  rw [topBaseL_subtypeₗᵢ_lerayProjectionL, lerayProjection_eq_self_iff.2
    (mem_solenoidalW1pSubmodule_iff.1 v.subtypeₗᵢ_mem)]

/-- **The Leray projection maps `H¹(E; E)` onto `H¹_σ(E)`.** -/
theorem surjective_lerayProjectionL : Function.Surjective (lerayProjectionL μ) :=
  fun v ↦ ⟨subtypeₗᵢ E 2 μ v, lerayProjectionL_subtypeₗᵢ v⟩

end SolenoidalW1p

end TauCeti
