/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Covector
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.WedgeNorm

/-!
# Pullback of Gram-normed covectors

Under the musical isometries `TauCeti.Covector.toExteriorPower`, pullback is the adjoint
of the exterior power. Thus its operator norm is exactly the volume growth
`ContinuousLinearMap.wedgeNorm`. The bound by the corresponding power of the operator
norm gives pointwise control of pullbacks of differential forms without a dimension factor.
-/

public section

noncomputable section

namespace TauCeti.Covector

variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] (k : ℕ)

/-- Pullback of covectors along a linear map, continuous for the Gram norms. -/
def pullbackL (B : V →L[ℝ] W) : Covector W k →L[ℝ] Covector V k :=
  ((toExteriorPower V k).symm : _ →L[ℝ] _).comp
    ((ContinuousLinearMap.adjoint (exteriorPower.map k B.toLinearMap).toContinuousLinearMap).comp
      ((toExteriorPower W k) : _ →L[ℝ] _))

/-- The musical representative of a pullback is obtained by the adjoint exterior power. -/
theorem toExteriorPower_pullbackL (B : V →L[ℝ] W) (α : Covector W k) :
    toExteriorPower V k (pullbackL k B α) =
      ContinuousLinearMap.adjoint (exteriorPower.map k B.toLinearMap).toContinuousLinearMap
        (toExteriorPower W k α) := by
  simp [pullbackL, -toExteriorPower_apply, -toExteriorPower_symm_apply]

/-- Pullback applies the linear map to each argument of the underlying form. -/
@[simp]
theorem ofCovector_pullbackL (B : V →L[ℝ] W) (α : Covector W k) :
    (pullbackL k B α).ofCovector = α.ofCovector.compContinuousLinearMap B := by
  ext v
  rw [← inner_alternatingFormEquiv_symm_ιMulti, ← toExteriorPower_apply,
    toExteriorPower_pullbackL, ContinuousLinearMap.adjoint_inner_left]
  simp [exteriorPower.map_apply_ιMulti]

@[simp]
theorem pullbackL_id :
    pullbackL k (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ (Covector V k) := by
  ext α v
  simp

/-- Pullback is homogeneous of degree `k` in the linear map. -/
@[simp]
theorem pullbackL_smul (c : ℝ) (B : V →L[ℝ] W) :
    pullbackL k (c • B) = c ^ k • pullbackL k B := by
  ext α v
  simpa [Function.comp_def] using
    α.ofCovector.map_smul_univ (fun _ ↦ c) (B ∘ v)

/-- Pullback is contravariant. -/
@[simp]
theorem pullbackL_comp (B : V →L[ℝ] W) (A : W →L[ℝ] X) :
    pullbackL k (A.comp B) = (pullbackL k B).comp (pullbackL k A) := by
  ext α v
  simp [Function.comp_def]

/-- On linear isometric equivalences this agrees with the isometric pullback. -/
@[simp]
theorem pullbackL_linearIsometryEquiv (e : V ≃ₗᵢ[ℝ] W) :
    pullbackL k (e : V →L[ℝ] W) = (pullback k e : _ →L[ℝ] _) := by
  ext α
  simp

/-- The exact Gram operator norm of pullback is the maximal volume growth in degree `k`. -/
theorem norm_pullbackL (B : V →L[ℝ] W) :
    ‖pullbackL k B‖ = ContinuousLinearMap.wedgeNorm k B := by
  rw [pullbackL, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map,
    ContinuousLinearMap.wedgeNorm_def]

/-- Pullback increases the Gram norm by at most the `k`th power of the operator norm. -/
theorem norm_pullbackL_le (B : V →L[ℝ] W) : ‖pullbackL k B‖ ≤ ‖B‖ ^ k := by
  rw [norm_pullbackL]
  exact ContinuousLinearMap.wedgeNorm_le_norm_pow k B

end TauCeti.Covector
