/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Complex.Modulus

/-!
# The projection difference of a standard real subspace

For a standard real subspace `K` admitting orthogonal projection, the difference of the projections
onto `K` and `iK` is injective. In a Hilbert space this condition characterizes standardness.
Both the modulus of the difference and the regularizer formed from the average of the
projections have dense range.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Proposition 2.2(1)–(2).
-/

namespace StandardSubspace

open ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (S : StandardSubspace H)

section

variable [S.toClosedSubmodule.toSubmodule.HasOrthogonalProjection]

/-- If a standard subspace admits orthogonal projection, the difference between its projection
and that of its imaginary translate is injective. -/
public theorem injective_starProjection_sub_starProjection_mulI :
    Function.Injective (S.toClosedSubmodule.toSubmodule.starProjection -
      S.toClosedSubmodule.mulI.toSubmodule.starProjection) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
    Submodule.ker_starProjection_sub_starProjection]
  simp only [← toSubmodule_orthogonal_eq, ← toSubmodule_inf, S.IsSeparating,
    ClosedSubmodule.inf_orthogonal, S.IsCyclic, top_orthogonal_eq_bot, toSubmodule_bot, sup_bot_eq]

end

variable [CompleteSpace H]

/-- In a Hilbert space, injectivity of the projection difference characterizes standardness. -/
public theorem _root_.ClosedSubmodule.injective_starProjection_sub_starProjection_mulI_iff
    (K : ClosedSubmodule ℝ H) :
    Function.Injective (K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection) ↔
      K ⊓ K.mulI = ⊥ ∧ K ⊔ K.mulI = ⊤ := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot,
    Submodule.ker_starProjection_sub_starProjection, sup_eq_bot_iff]
  simp only [← toSubmodule_orthogonal_eq, ← toSubmodule_inf, ← toSubmodule_bot,
    toSubmodule_inj, inf_orthogonal]
  rw [← orthogonal_eq_top_iff (K ⊔ K.mulI)ᗮ, orthogonal_orthogonal_eq]

/-- For the projection average `P` of a standard subspace, `P * (1 - P)` has dense range. -/
public theorem denseRange_complexLinearPart_starProjection_mul_one_sub :
    let P := S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
    DenseRange (fun v : H => P (v - P v)) := by
  intro P
  let K := S.toClosedSubmodule
  have hp : IsSelfAdjoint P := K.complexLinearPart_starProjection_nonneg.isSelfAdjoint
  have hd : DenseRange P := by
    rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange, hp.adjoint_eq]
    apply Function.Injective.of_comp (f := fun x : H => (2 : ℝ) • x)
    have hi := K.injective_projectionSum S.IsCyclic
    rw [projectionSum_def] at hi
    exact hi
  have hd' : DenseRange ⇑(1 - P) := by
    have h' : (2 : H →L[ℂ] H) - K.projectionSum = (2 : ℝ) • (1 - P) := by
      rw [smul_sub, two_smul ℝ (1 : H →L[ℂ] H), one_add_one_eq_two, projectionSum_def]
    rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange,
      ((IsSelfAdjoint.one _).sub hp).adjoint_eq]
    apply Function.Injective.of_comp (f := fun x : H => (2 : ℝ) • x)
    have hi := K.injective_two_sub_projectionSum S.IsSeparating
    rw [h'] at hi
    exact hi
  exact hd.comp hd' P.continuous

/-- The complex-linear modulus of a standard subspace is injective. -/
public theorem injective_projectionSubModulus :
    Function.Injective S.toClosedSubmodule.projectionSubModulus := by
  rw [funext S.toClosedSubmodule.projectionSubModulus_apply, ← ContinuousLinearMap.coe_coe,
    ← LinearMap.ker_eq_bot, ContinuousLinearMap.ker_modulus, LinearMap.ker_eq_bot,
    ContinuousLinearMap.coe_coe]
  exact S.injective_starProjection_sub_starProjection_mulI

/-- The complex-linear modulus has dense range. -/
public theorem denseRange_projectionSubModulus :
    DenseRange S.toClosedSubmodule.projectionSubModulus := by
  rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange,
    S.toClosedSubmodule.projectionSubModulus_nonneg.isSelfAdjoint.adjoint_eq]
  exact S.injective_projectionSubModulus

end StandardSubspace
