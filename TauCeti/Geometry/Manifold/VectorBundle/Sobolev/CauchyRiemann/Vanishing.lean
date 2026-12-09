/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.ZeroCount
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Cokernel

/-!
# The surjectivity half of the vanishing theorem on a closed surface

Let `L` be a complex line bundle over a compact connected Riemann surface `M`, and `D` a smooth real
Cauchy–Riemann operator on `L`. If `c₁(L)[M] + χ(M) > 0`, then
`D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)` is onto for every `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.`
`sobolevL_surjective_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos`). This is the
surjectivity half of McDuff–Salamon, Theorem C.1.10 (iii), in the closed case, where the Maslov
index is `μ(L) = 2 c₁(L)[M]` and the condition reads `μ(L) + 2 χ(M) > 0`.

The cokernel of `D` is the kernel of its formal adjoint
(`TauCeti.IsRealCauchyRiemannOperator.finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint`),
which the zero count for solutions of the adjoint equation shows to be zero
(`TauCeti.IsRealCauchyRiemannOperator.`
`kerFormalAdjoint_eq_bot_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) and its proof (p. 603).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealCauchyRiemannVanishing : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [RiemannianBundle L] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  (A : FiniteBundleAtlas ℂ M ℂ L) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) ℂ L)
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

include hD hDs in
/-- **The surjectivity half of the vanishing theorem** (McDuff–Salamon, Theorem C.1.10 (iii), on a
closed surface). On a compact connected Riemann surface `M`, let `D` be a smooth real
Cauchy–Riemann operator on a complex line bundle `L`. For metrics for which `i` is orthogonal, the
Riemannian volume and `1 < p < ∞`, if `c₁(L)[M] + χ(M) > 0`, then
`D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)` is onto.

By duality the cokernel of `D` is the space of smooth `(0,1)`-forms `η` with `D* η = 0`, for a
smooth metric connection
(`TauCeti.IsRealCauchyRiemannOperator.finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint`),
and this space is zero
(`TauCeti.IsRealCauchyRiemannOperator.`
`kerFormalAdjoint_eq_bot_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos`).
In terms of the Maslov index `μ(L) = 2 c₁(L)[M]` of a closed surface the condition is
`μ(L) + 2 χ(M) > 0`. -/
theorem sobolevL_surjective_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos
    [CompactSpace M] [ConnectedSpace M] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : L x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hpos : 0 < ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) :
    Function.Surjective (hD.sobolevL A hDs volume p) := by
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  have hker := kerFormalAdjoint_eq_bot_of_evalFundamentalClass_complexEulerClass_add_eulerChar_pos
    hD cov hDs hJ hV hpos
  have h := finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint A hD hDs cov hp hp_top
    hcov hJ hV
  rw [hker, finrank_bot, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at h
  exact LinearMap.range_eq_top.1 h

end IsRealCauchyRiemannOperator

end TauCeti
