/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import TauCeti.Analysis.Normed.Operator.Banach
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

Boundedness follows from the closed graph theorem: `ℙu` is determined by its field, which depends
continuously on `u` in `L²`
(`ContinuousLinearMap.exists_comp_eq_of_range_le_range`). The gradient energy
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
  `TauCeti.SolenoidalW1p.lerayProjectionL_surjective`: `ℙ` maps `H¹(E; E)` onto `H¹_σ(E)`.
* `TauCeti.SolenoidalW1p.gelfandDual_prev_subtypeₗᵢ`: for `v ∈ H¹_σ(E)` and `w ∈ H¹(E; E)`,
  `∫ ⟪v, w⟫ = ∫ ⟪v, ℙw⟫`, as functionals on `H¹(E; E)`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter I, §1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

/-- The Leray projection of the field of an element of `H¹(E; E)`, with a weak derivative, as an
element of `H¹(E; E)`. -/
private def lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) :=
  WeakDerivStep.mkTop (lerayProjection μ (WeakDerivStep.topBaseL _ u))
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose_spec.1

private theorem topBaseL_lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (lerayProjectionAux u) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) :=
  WeakDerivStep.topBaseL_mkTop _ _ _

variable (μ) in
/-- The Leray projection of the field of `u ∈ H¹(E; E)` is the field of an element of `H¹_σ(E)`. -/
private theorem range_lerayProjection_comp_topBaseL_le :
    ((lerayProjection μ).comp (WeakDerivStep.topBaseL
        (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))))).range ≤
      ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)).range := by
  rintro _ ⟨u, rfl⟩
  refine ⟨mk (lerayProjectionAux u) ?_, ?_⟩
  · rw [mem_solenoidalW1pSubmodule_iff, topBaseL_lerayProjectionAux]
    exact lerayProjection_apply_mem _
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    rw [coe_toLpL_apply, subtypeₗᵢ_mk, topBaseL_lerayProjectionAux]

variable (μ) in
/-- **The Leray projection on `H¹`.** For a field `u ∈ H¹(E; E)`, the Leray projection `ℙu` lies
in `H¹_σ(E)` (`TauCeti.SolenoidalW1p.topBaseL_subtypeₗᵢ_lerayProjectionL`), and `u ↦ ℙu` is
bounded from `H¹(E; E)` to `H¹_σ(E)` by the closed graph theorem
(`ContinuousLinearMap.exists_comp_eq_of_range_le_range`). -/
def lerayProjectionL :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      SolenoidalW1p E 2 μ :=
  (exists_comp_eq_of_range_le_range _ _ (Subtype.val_injective.comp toLpL_injective)
    (range_lerayProjection_comp_topBaseL_le μ)).choose

/-- **The field of `ℙu` is the Leray projection of the field of `u`.** -/
theorem topBaseL_subtypeₗᵢ_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (subtypeₗᵢ E 2 μ (lerayProjectionL μ u)) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) := by
  rw [← coe_toLpL_apply]
  exact DFunLike.congr_fun (exists_comp_eq_of_range_le_range _ _
    (Subtype.val_injective.comp toLpL_injective)
    (range_lerayProjection_comp_topBaseL_le μ)).choose_spec u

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
theorem lerayProjectionL_surjective : Function.Surjective (lerayProjectionL μ) :=
  fun v ↦ ⟨subtypeₗᵢ E 2 μ v, lerayProjectionL_subtypeₗᵢ v⟩

/-- **The `L²` pairing with a solenoidal field factors through `ℙ`.** For `v ∈ H¹_σ(E)`, the
functional `w ↦ ∫ ⟪v, w⟫` on `H¹(E; E)` is the functional of `v` in the Gelfand triple
`H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`, evaluated at `ℙw`. -/
theorem gelfandDual_prev_subtypeₗᵢ (v : SolenoidalW1p E 2 μ) :
    (WeakDerivStep.prevL (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
        (WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ v)) =
      ((toLpL E 2 μ).gelfandDual (toLpL E 2 μ v)).comp (lerayProjectionL μ) := by
  ext w
  rw [comp_apply, gelfandDual_apply, gelfandDual_apply, Submodule.coe_inner, coe_toLpL_apply,
    coe_toLpL_apply, topBaseL_subtypeₗᵢ_lerayProjectionL, ← inner_lerayProjection_left_eq_right,
    lerayProjection_eq_self_iff.2 (mem_solenoidalW1pSubmodule_iff.1 v.subtypeₗᵢ_mem),
    WeakDerivStep.topBaseL_apply, WeakDerivStep.topBaseL_apply, LinearIsometryEquiv.inner_map_map,
    WeakDerivStep.prevL_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

end SolenoidalW1p

end TauCeti
