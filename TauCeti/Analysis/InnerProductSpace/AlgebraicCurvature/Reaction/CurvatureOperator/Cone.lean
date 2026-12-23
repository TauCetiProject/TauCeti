/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sharp

/-!
# Reaction invariance of the nonnegative curvature operator cone

Let `V` be a finite-dimensional real inner product space and `Q = reactionTensor` the reaction term
of the curvature evolution `R' = Q(R)` under Ricci flow. On the bivector side `Q(R) = 2 (R² + R#)`
(`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`), and when the
curvature operator `R` is nonnegative so is the sharp square `R#`
(`LinearMap.IsPositive.bivectorSharp_self`). Hence `Q(R) ≥ 2 R² ≥ 0` in the Loewner order on
symmetric endomorphisms of `⋀² V`. This is Hamilton's observation that the reaction preserves
nonnegative curvature operators, in every dimension.

Consequently the cone `nonnegCurvatureOperatorCone V` of algebraic curvature tensors with
nonnegative curvature operator is mapped into itself by `Q`, so by Nagumo's criterion it is
invariant under `R' = Q(R)`. The interior, the tensors with positive definite curvature operator,
is also mapped into itself, since `⟪Q(R) ω, ω⟫ ≥ 2 ‖R ω‖² > 0` for `ω ≠ 0`. The invariance is not
strict on the boundary: for `dim V ≥ 3` and orthonormal `u, v`, the curvature tensor
`r = planeCurvature u v` of `S² × ℝⁿ⁻²` has nonnegative but not positive definite curvature
operator, and `Q(r) = 2 r`
(`TauCeti.FourTensor.reactionTensor_planeCurvature_of_orthonormal`), so the reaction is tangent to
the boundary ray through `r`.

Nonnegativity of the curvature operator is the curvature condition of Hamilton's theorem on
four-manifolds with positive curvature operator. Böhm and Wilking intersect this cone with Ricci
pinching conditions and deform it by `ℓ_(a,b)` to build the later cones of their pinching family.

## Main results

* `TauCeti.FourTensor.IsBivectorSymmetric.two_smul_sq_le_curvatureEndomorphism_reactionTensor`:
  `2 R² ≤ Q(R)` for a nonnegative curvature operator `R`.
* `TauCeti.FourTensor.IsBivectorSymmetric.isPositive_curvatureEndomorphism_reactionTensor`:
  `Q(R) ≥ 0` for `R ≥ 0`.
* `TauCeti.FourTensor.reactionTensor_mem_nonnegCurvatureOperatorCone` and
  `TauCeti.FourTensor.reactionTensor_mem_interior_nonnegCurvatureOperatorCone`: `Q` maps the
  nonnegative curvature operator cone, and its interior, into themselves.
* `TauCeti.FourTensor.isReactionInvariant_nonnegCurvatureOperatorCone`: the nonnegative curvature
  operator cone is invariant under `R' = Q(R)`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 4.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*, Ann. of
  Math. (2) 167 (2008), 1079–1097, Sections 2–3.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : FourTensor V}

/-- **`Q(R) ≥ 2 R²` for `R ≥ 0`.** For a bivector-symmetric four-tensor `r` whose bivector operator
`R` is positive, the bivector operator of the reaction tensor `Q(r) = 2 (R² + R#)` dominates
`2 R²` in the Loewner order, the difference `2 R#` being positive. -/
theorem IsBivectorSymmetric.two_smul_sq_le_curvatureEndomorphism_reactionTensor
    (hr : IsBivectorSymmetric r) (hR : (curvatureEndomorphism r).IsPositive) :
    (2 : ℝ) • (curvatureEndomorphism r * curvatureEndomorphism r) ≤
      curvatureEndomorphism (reactionTensor r) := by
  rw [LinearMap.le_def, hr.curvatureEndomorphism_reactionTensor, smul_add, add_sub_cancel_left]
  exact hR.bivectorSharp_self.smul_of_nonneg zero_le_two

/-- **`Q(R) ≥ 0` for `R ≥ 0`.** For a bivector-symmetric four-tensor `r` whose bivector operator
`R` is positive, the bivector operator `2 (R² + R#)` of the reaction tensor `Q(r)` is positive. -/
theorem IsBivectorSymmetric.isPositive_curvatureEndomorphism_reactionTensor
    (hr : IsBivectorSymmetric r) (hR : (curvatureEndomorphism r).IsPositive) :
    (curvatureEndomorphism (reactionTensor r)).IsPositive := by
  have hsq : (curvatureEndomorphism r * curvatureEndomorphism r).IsPositive := by
    simpa [hR.adjoint_eq, Module.End.mul_eq_comp] using
      LinearMap.isPositive_adjoint_comp_self (curvatureEndomorphism r)
  rw [← LinearMap.nonneg_iff_isPositive] at hsq ⊢
  exact (smul_nonneg zero_le_two hsq).trans
    (hr.two_smul_sq_le_curvatureEndomorphism_reactionTensor hR)

/-- The reaction tensor `Q(r)` of an algebraic curvature tensor `r` with nonnegative curvature
operator has nonnegative curvature operator. -/
theorem reactionTensor_mem_nonnegCurvatureOperatorCone {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ nonnegCurvatureOperatorCone V) :
    (⟨reactionTensor r.val, reactionTensor_mem _ r.property⟩ : algebraicCurvatureSubmodule V) ∈
      nonnegCurvatureOperatorCone V :=
  mem_nonnegCurvatureOperatorCone_iff_isPositive.mpr <|
    (mem_algebraicCurvatureSubmodule.mp r.property).isBivectorSymmetric
      |>.isPositive_curvatureEndomorphism_reactionTensor
        (mem_nonnegCurvatureOperatorCone_iff_isPositive.mp hr)

/-- The reaction tensor `Q(r)` of an algebraic curvature tensor `r` with positive definite curvature
operator has positive definite curvature operator: `⟪Q(R) ω, ω⟫ ≥ 2 ‖R ω‖² > 0` for `ω ≠ 0`. -/
theorem reactionTensor_mem_interior_nonnegCurvatureOperatorCone
    {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ interior (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) :
    (⟨reactionTensor r.val, reactionTensor_mem _ r.property⟩ : algebraicCurvatureSubmodule V) ∈
      interior (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V)) := by
  have hpos := mem_interior_nonnegCurvatureOperatorCone.mp hr
  have hsymm := (mem_algebraicCurvatureSubmodule.mp r.property).isBivectorSymmetric
  set R := curvatureEndomorphism r.val
  have hR : R.IsPositive := mem_nonnegCurvatureOperatorCone_iff_isPositive.mp
    (interior_subset hr)
  refine mem_interior_nonnegCurvatureOperatorCone.mpr fun ω hω ↦ ?_
  -- `R ω ≠ 0` since `⟪R ω, ω⟫ > 0`, and `⟪Q(R) ω, ω⟫ - 2 ⟪R ω, R ω⟫ = 2 ⟪R# ω, ω⟫ ≥ 0`.
  have hRω : R ω ≠ 0 := fun h ↦ by simpa [h] using hpos ω hω
  have hle := (LinearMap.le_def.mp
    (hsymm.two_smul_sq_le_curvatureEndomorphism_reactionTensor hR)).inner_nonneg_left ω
  rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, mul_apply_eq_comp,
    real_inner_smul_left, hR.isSymmetric (R ω) ω, sub_nonneg] at hle
  exact lt_of_lt_of_le (mul_pos two_pos (real_inner_self_pos.mpr hRω)) hle

/-- **Hamilton's invariance of nonnegative curvature operators.** The cone of algebraic curvature
tensors with nonnegative curvature operator is invariant under the reaction ODE `R' = Q(R)`. -/
theorem isReactionInvariant_nonnegCurvatureOperatorCone :
    IsReactionInvariant
      (Subtype.val '' (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) := by
  let C := nonnegCurvatureOperatorCone V
  let S := algebraicCurvatureSubmodule V
  refine isReactionInvariant_of_forall_add_reactionTensor_mem
    (by simpa only [Submodule.coe_subtype] using C.convex.linear_image S.subtype)
    (isClosed_algebraicCurvatureSubmodule.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed)
    ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, C.add_mem hs (reactionTensor_mem_nonnegCurvatureOperatorCone hs), rfl⟩

end TauCeti.FourTensor
