/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Standard.Compatible

/-!
# The momentum map of an isometric linear action on the phase space `V × V`

Let a Lie group `G` act smoothly, linearly and isometrically on a finite-dimensional real inner
product space `V`, for instance the orthogonal group `O(V)`. It acts on the phase space `V × V` of
positions `q` and momenta `p` by acting on both alike, preserving the standard symplectic form
`ω₀ = Σ dqᵢ ∧ dpᵢ` (`TauCeti.stdSymplecticForm_smul`). The quadratic momentum map of this action
(`TauCeti.SymplecticForm.linearActionMomentMap`) is the **angular momentum**

`⟨μ(q, p), ξ⟩ = ⟪ξ_V q, p⟫`

(`TauCeti.stdSymplecticForm_linearActionMomentMap_apply_of_isIsometricSMul`), and it is
coadjoint-equivariant
(`TauCeti.isEquivariantMomentMap_stdSymplecticForm_linearActionMomentMap`).

For `V = ℝ³` and `G = O(3)`, whose Lie algebra `so(3)` is not abelian, the component of `μ` along
the infinitesimal rotation about the axis `u` is `⟪u, q ⨯₃ p⟫`
(`TauCeti.stdSymplecticForm_linearActionMomentMap_unitary_euclideanSpace_apply`).

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1 (the angular momentum as the momentum
  map of cotangent-lifted rotations).
-/

public section

noncomputable section

open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

section Formula

variable [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

/-- For a group acting linearly on `V`, the quadratic momentum map of the diagonal action on `V × V`
with its standard symplectic form is `⟨μ(q, p), ξ⟩ = (⟪ξ_V q, p⟫ - ⟪ξ_V p, q⟫) / 2`. -/
theorem stdSymplecticForm_linearActionMomentMap_apply (x : V × V) (ξ : GroupLieAlgebra I G) :
    stdSymplecticForm.linearActionMomentMap I G x ξ =
      (⟪fundamentalLinearMap I G V ξ x.1, x.2⟫_ℝ -
        ⟪fundamentalLinearMap I G V ξ x.2, x.1⟫_ℝ) / 2 := by
  have h₁ := (ContinuousLinearMap.fst ℝ V V).map_fundamentalLinearMap (I := I) (G := G)
    Prod.smul_fst ξ x
  have h₂ := (ContinuousLinearMap.snd ℝ V V).map_fundamentalLinearMap (I := I) (G := G)
    Prod.smul_snd ξ x
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h₁ h₂
  rw [SymplecticForm.linearActionMomentMap_apply, stdSymplecticForm_apply, h₁, h₂]

/-- **The momentum map of an isometric action is the angular momentum.** For a group acting linearly
and isometrically on `V`, the quadratic momentum map of the diagonal action on `V × V` with its
standard symplectic form is `⟨μ(q, p), ξ⟩ = ⟪ξ_V q, p⟫`. -/
theorem stdSymplecticForm_linearActionMomentMap_apply_of_isIsometricSMul [IsIsometricSMul G V]
    (x : V × V) (ξ : GroupLieAlgebra I G) :
    stdSymplecticForm.linearActionMomentMap I G x ξ =
      ⟪fundamentalLinearMap I G V ξ x.1, x.2⟫_ℝ := by
  rw [stdSymplecticForm_linearActionMomentMap_apply,
    inner_fundamentalLinearMap_left (𝕜 := ℝ) ξ x.2 x.1, real_inner_comm x.2]
  ring

end Formula

/-- **The angular momentum is an equivariant momentum map.** For a Lie group acting smoothly,
linearly and isometrically on `V`, the quadratic momentum map of the diagonal action on `V × V` is a
coadjoint-equivariant momentum map for the standard symplectic form. -/
theorem isEquivariantMomentMap_stdSymplecticForm_linearActionMomentMap [CompleteSpace E]
    [FiniteDimensional ℝ V] [IsIsometricSMul G V]
    [LieGroup I (minSmoothness ℝ 3) G] [ContMDiffSMul I 𝓘(ℝ, V) ∞ G V] :
    (stdSymplecticForm (V := V)).constSmooth.IsEquivariantMomentMap
      (stdSymplecticForm.linearActionMomentMap I G) :=
  SymplecticForm.isEquivariantMomentMap_linearActionMomentMap _ stdSymplecticForm_smul

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The angular momentum in `ℝ³`.** Let `ξ` be the element of the Lie algebra of `O(3)`
corresponding to the infinitesimal rotation `v ↦ u ⨯₃ v` about the axis `u`. The component along `ξ`
of the momentum map of the diagonal action on `ℝ³ × ℝ³` is `⟪u, q ⨯₃ p⟫`. -/
theorem stdSymplecticForm_linearActionMomentMap_unitary_euclideanSpace_apply (x : ℝ³ × ℝ³)
    (ξ : GroupLieAlgebra (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))) :
    stdSymplecticForm.linearActionMomentMap (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³))
        x ξ =
      ⟪euclideanSoThreeEquiv.symm (orthogonalLieAlgebraEquiv ℝ³ ξ),
        euclideanCrossProduct x.1 x.2⟫_ℝ := by
  refine (stdSymplecticForm_linearActionMomentMap_apply_of_isIsometricSMul x ξ).trans ?_
  obtain ⟨u, hu⟩ := euclideanSoThreeEquiv.surjective (orthogonalLieAlgebraEquiv ℝ³ ξ)
  have hξ : fundamentalLinearMap (Unitary.model (ℝ³ →L[ℝ] ℝ³)) (unitary (ℝ³ →L[ℝ] ℝ³)) ℝ³ ξ x.1 =
      euclideanCrossProduct u x.1 := by
    rw [fundamentalLinearMap_unitary_apply, Unitary.coe_lieAlgebraEquiv_apply,
      ← coe_euclideanSoThreeEquiv, hu, coe_orthogonalLieAlgebraEquiv_apply,
      ContinuousLinearMap.coe_coe]
  rw [hξ, ← hu, LinearEquiv.symm_apply_apply, inner_euclideanCrossProduct_permutation,
    real_inner_comm]

end TauCeti
