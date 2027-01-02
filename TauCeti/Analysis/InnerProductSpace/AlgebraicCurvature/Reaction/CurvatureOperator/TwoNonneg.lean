/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sharp
import TauCeti.Analysis.InnerProductSpace.Symmetric.SupportingPlane

/-!
# Reaction invariance of the 2-nonnegative curvature operator cone

Let `V` be a finite-dimensional real inner product space and `Q = reactionTensor` the reaction term
of the curvature evolution `R' = Q(R)` under Ricci flow. A curvature operator `R` on `⋀² V` is
2-nonnegative if `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ ≥ 0` for every orthonormal pair of bivectors, that is,
if its two smallest eigenvalues have nonnegative sum. Hamilton showed that this condition is
preserved by the reaction ODE, in every dimension.

For the cone of nonnegative curvature operators one shows that `Q` maps the cone into itself.
Here the proof only shows that the reaction is tangent to the cone: at a boundary point `R` the
inequality `⟪Q(R) ω₁, ω₁⟫ + ⟪Q(R) ω₂, ω₂⟫ ≥ 0` holds for the orthonormal pairs with
`⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0`. Such a pair spans a supporting two-plane of `R`, which is invariant
under `R`, and `R` has an orthonormal eigenbasis two of whose vectors `φᵢ, φⱼ` span this plane,
with `μᵢ + μⱼ = 0` and all other eigenvalues nonnegative
(`LinearMap.IsSymmetric.exists_orthonormalBasis_of_twoNonneg_of_eq_zero`). In this eigenbasis
Hamilton's eigenvalue inequality
(`TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_add_nonneg`)
gives the claim. Since the cone is cut out by the compact family of orthonormal pairs, tangency at
the supporting pairs puts `Q(R)` in the positive tangent cone
(`TauCeti.FourTensor.mem_posTangentConeAt_twoNonnegCurvatureOperatorCone`), and Nagumo's criterion
applies.

## Main results

* `inner_curvatureEndomorphism_reactionTensor_add_nonneg_of_eq_zero`, in
  `TauCeti.FourTensor.IsBivectorSymmetric`: the reaction inequality on a supporting two-plane of a
  2-nonnegative curvature operator.
* `TauCeti.FourTensor.isReactionInvariant_twoNonnegCurvatureOperatorCone`: the 2-nonnegative
  curvature operator cone is invariant under `R' = Q(R)`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*, Ann. of
  Math. (2) 167 (2008), 1079–1097, p. 1084, after Theorem 3.1.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The reaction inequality on a supporting two-plane.** Let the bivector operator `R` of a
bivector-symmetric four-tensor `r` be 2-nonnegative, and let `ω₁, ω₂` be an orthonormal pair of
bivectors with `⟪R ω₁, ω₁⟫ + ⟪R ω₂, ω₂⟫ = 0`. Then the bivector operator of the reaction tensor
`Q(r)` satisfies `⟪Q(R) ω₁, ω₁⟫ + ⟪Q(R) ω₂, ω₂⟫ ≥ 0`. -/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_add_nonneg_of_eq_zero
    {r : FourTensor V} (hr : IsBivectorSymmetric r)
    (h2 : ∀ ω₁ ω₂, Orthonormal ℝ ![ω₁, ω₂] →
      0 ≤ ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫)
    {ω₁ ω₂ : ⋀[ℝ]^2 V} (hω : Orthonormal ℝ ![ω₁, ω₂])
    (h0 : ⟪curvatureEndomorphism r ω₁, ω₁⟫ + ⟪curvatureEndomorphism r ω₂, ω₂⟫ = 0) :
    0 ≤ ⟪curvatureEndomorphism (reactionTensor r) ω₁, ω₁⟫ +
      ⟪curvatureEndomorphism (reactionTensor r) ω₂, ω₂⟫ := by
  obtain ⟨ι, _, φ, μ, i, j, hφ, hsum, hμ, htr⟩ :=
    hr.isSymmetric_curvatureEndomorphism.exists_orthonormalBasis_of_twoNonneg_of_eq_zero h2 hω h0
  rw [← htr]
  exact hr.inner_curvatureEndomorphism_reactionTensor_add_nonneg φ hφ hsum hμ

/-- **Hamilton's invariance of 2-nonnegative curvature operator.** The cone of algebraic curvature
tensors with 2-nonnegative curvature operator is invariant under the reaction ODE `R' = Q(R)`, in
every dimension. -/
theorem isReactionInvariant_twoNonnegCurvatureOperatorCone :
    IsReactionInvariant
      (Subtype.val ''
        (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) :=
  isReactionInvariant_image_val_of_forall_mem_posTangentConeAt _ fun s hs ↦
    mem_posTangentConeAt_twoNonnegCurvatureOperatorCone hs fun _ _ hω h0 ↦
      (mem_algebraicCurvatureSubmodule.mp s.property).isBivectorSymmetric
        |>.inner_curvatureEndomorphism_reactionTensor_add_nonneg_of_eq_zero
          (mem_twoNonnegCurvatureOperatorCone.mp hs) hω h0

end TauCeti.FourTensor
