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
onto `K` and `iK` is injective. In a Hilbert space both the modulus of the difference and the
regularizer formed from the average of the projections have dense range.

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

/-- For the projection average `P` of a standard subspace, `P * (1 - P)` has dense range. -/
public theorem denseRange_complexLinearPart_starProjection_mul_one_sub :
    let P := S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
    DenseRange (fun v : H => P (v - P v)) := by
  intro P
  let K := S.toClosedSubmodule
  have hT := S.denseRange_projectionSubModulus
  apply DenseRange.of_comp (g := fun x : H => (4 : ℝ) • x)
  have hsq : (fun v : H => P (v - P v)) ∘ (fun x => (4 : ℝ) • x) =
      K.projectionSubModulus ∘ K.projectionSubModulus := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← mul_apply_eq_comp, ← pow_two,
      projectionSubModulus_sq, projectionSum_def, mul_apply_eq_comp, sub_apply,
      ContinuousLinearMap.ofNat_apply, smul_apply, smul_apply, show (4 : ℝ) = 2 + 2 by norm_num]
    simp only [P, K, add_smul, two_smul, map_add, add_sub_add_comm]
  rw [hsq]
  exact hT.comp hT K.projectionSubModulus.continuous

end StandardSubspace
