/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Basic

/-!
# The trivial complex line bundle and the normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space and
`Γ` a set of covectors of `M`. For a complex bundle `V`, the space `𝓓'_Γ(M; V)` consists of the
distributional sections `u` of `V` whose complex-linear extension `u_ℂ` has wave front set in `Γ`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace`). This file identifies it, for the trivial
complex line bundle, with the space `𝓓'_Γ(M)` of scalar complex distributions with its normal
topology (`TauCeti.BundleDistribution.ScalarWaveFrontSpace`), as complex topological vector spaces.
So the definition through `u_ℂ` extends Hörmander's condition on scalar complex distributions, for
which `Γ` need not be symmetric under `ξ ↦ -ξ`.

To `u` corresponds the contraction `w = ⟨u_ℂ, Re⟩` of its complex-linear extension with the real
part. Since `u_ℂ` is complex-linear and `z = Re z - i Re (i z)`, it is recovered from `w` as
`w - i (i w)`, where `w` is read on the trivial complex line bundle through `ℝ ⊆ ℂ`, the inner `i`
acts on the fibres and the outer one on the values.

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.trivialEquiv`: on the trivial complex line
  bundle, `𝓓'_Γ(M; ℂ) ≃ 𝓓'_Γ(M)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 and §8.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]

/-- A complex-linear functional `u_ℂ` on the trivial complex line bundle is recovered from its
contraction `w` with the real part as `w - i (i w)`. -/
private theorem mapCLM_ofReal_re_add (u : BundleDistribution I M ℂ (Trivial M ℂ)) :
    mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
        (mapCLM (contMDiff_const_trivialHom Complex.reCLM) (extendComplexCLM u)) +
      (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
          (mapCLM (contMDiff_const_trivialHom Complex.reCLM) (extendComplexCLM u))) =
      extendComplexCLM u := by
  ext τ
  -- Write `z = Re z - i Re (i z)`.
  have h : τ = BundleTest.precompCLM (contMDiff_const_trivialHom Complex.reCLM)
        (BundleTest.precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM) τ) -
      BundleTest.precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (BundleTest.precompCLM (contMDiff_const_trivialHom Complex.reCLM)
          (BundleTest.precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
            (BundleTest.precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I) τ))) := by
    refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun z ↦ ?_
    simp only [BundleTest.sub_apply, BundleTest.precompCLM_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, fiberSMulCLM_apply, ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  conv_rhs => rw [h, map_sub, extendComplexCLM_precompCLM_I]
  simp only [_root_.add_apply, _root_.smul_apply, mapCLM_apply, smul_eq_mul, sub_eq_add_neg,
    neg_mul]

/-- Reading a scalar distribution `w` on the trivial complex line bundle as `w - i (i w)` and
contracting with the real part gives back `w`. -/
private theorem mapCLM_re_ofReal_add (w : BundleDistribution I M ℝ (Trivial M ℝ) ℂ) :
    mapCLM (contMDiff_const_trivialHom Complex.reCLM)
      (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w +
        (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
          (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w)) = w := by
  ext τ
  have h₁ : BundleTest.precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
      (BundleTest.precompCLM (contMDiff_const_trivialHom Complex.reCLM) τ) = τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun r ↦ by
      simp only [BundleTest.precompCLM_apply, ContinuousLinearMap.comp_apply]
      exact congrArg (τ x) (Complex.ofReal_re r)
  have h₂ : BundleTest.precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
      (BundleTest.precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (BundleTest.precompCLM (contMDiff_const_trivialHom Complex.reCLM) τ)) = 0 :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun r ↦ by
      simp only [BundleTest.precompCLM_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply]
      exact (congrArg (τ x) (by simp)).trans (map_zero (τ x))
  rw [map_add, mapCLM_smul, _root_.add_apply, _root_.smul_apply, mapCLM_apply, mapCLM_apply,
    mapCLM_apply, mapCLM_apply, mapCLM_apply, h₁, h₂, map_zero, smul_zero, add_zero]

namespace ComplexBundleWaveFrontSpace

variable {Γ : Set (CotangentBundle I M)}

/-- The scalar distribution `w`, read on the trivial complex line bundle as `w - i (i w)`. -/
private def ofScalarCLM :
    ScalarWaveFrontSpace ℂ Γ →L[ℂ] ComplexBundleWaveFrontSpace ℂ (Trivial M ℂ) Γ :=
  (2 : ℂ) • (complexLinearProjection ℂ (Trivial M ℂ) Γ ∘L
    BundleWaveFrontSpace.mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) ∘L
      BundleWaveFrontSpace.trivialEquiv.symm.toContinuousLinearMap)

private theorem extendComplexCLM_ofScalarCLM (w : ScalarWaveFrontSpace ℂ Γ) :
    extendComplexCLM (ofScalarCLM w).toBundleDistribution =
      BundleDistribution.mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w.toFunctional +
        (-Complex.I) • BundleDistribution.mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
          (BundleDistribution.mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
            w.toFunctional) := by
  rw [← toBundleDistribution_toBundleWaveFrontSpace]
  simp only [ofScalarCLM, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, map_add,
    toBundleWaveFrontSpace_complexLinearProjection,
    BundleWaveFrontSpace.toBundleDistribution_mapCLM,
    ContinuousLinearEquiv.coe_coe, BundleWaveFrontSpace.toBundleDistribution_trivialEquiv_symm]
  exact smul_inv_smul₀ two_ne_zero _

/-- **The trivial complex line bundle.** On the trivial complex line bundle, `𝓓'_Γ(M; ℂ)` is the
space `𝓓'_Γ(M)` of scalar complex distributions: to `u` corresponds the contraction of the
complex-linear extension `u_ℂ` with the real part
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toFunctional_trivialEquiv`). -/
def trivialEquiv :
    ComplexBundleWaveFrontSpace ℂ (Trivial M ℂ) Γ ≃L[ℂ] ScalarWaveFrontSpace ℂ Γ :=
  .ofContinuousLinearMap
    (BundleWaveFrontSpace.contractCLM (contMDiff_const_trivialHom Complex.reCLM) ∘L
      toBundleWaveFrontSpace) ofScalarCLM
    (ContinuousLinearMap.ext fun w ↦ BundleTest.ChartWaveFrontSpace.ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        BundleWaveFrontSpace.toFunctional_contractCLM,
        toBundleDistribution_toBundleWaveFrontSpace, extendComplexCLM_ofScalarCLM]
      exact mapCLM_re_ofReal_add _)
    (ContinuousLinearMap.ext fun u ↦ ext <| extendComplexCLM_injective <| by
      rw [ContinuousLinearMap.comp_apply, extendComplexCLM_ofScalarCLM,
        ContinuousLinearMap.comp_apply, BundleWaveFrontSpace.toFunctional_contractCLM,
        toBundleDistribution_toBundleWaveFrontSpace]
      exact mapCLM_ofReal_re_add _)

/-- The scalar distribution of `u` is the contraction of `u_ℂ` with the real part. -/
@[simp]
theorem toFunctional_trivialEquiv (u : ComplexBundleWaveFrontSpace ℂ (Trivial M ℂ) Γ) :
    (trivialEquiv u).toFunctional =
      BundleDistribution.mapCLM (contMDiff_const_trivialHom Complex.reCLM)
        (extendComplexCLM u.toBundleDistribution) := by
  rw [← toBundleDistribution_toBundleWaveFrontSpace]
  exact BundleWaveFrontSpace.toFunctional_contractCLM _ _

/-- The complex-linear extension of the section corresponding to a scalar distribution `w` is
`w - i (i w)`, where `w` is read on the trivial complex line bundle through `ℝ ⊆ ℂ`, the inner `i`
acts on the fibres and the outer one on the values. -/
theorem extendComplexCLM_toBundleDistribution_trivialEquiv_symm (w : ScalarWaveFrontSpace ℂ Γ) :
    extendComplexCLM (trivialEquiv.symm w).toBundleDistribution =
      BundleDistribution.mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w.toFunctional +
        (-Complex.I) • BundleDistribution.mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
          (BundleDistribution.mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
            w.toFunctional) :=
  extendComplexCLM_ofScalarCLM w

end ComplexBundleWaveFrontSpace

end TauCeti.BundleDistribution
