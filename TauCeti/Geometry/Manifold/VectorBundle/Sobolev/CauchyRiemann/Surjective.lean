/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.ZeroCount
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Cokernel
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# Surjectivity of a real Cauchy–Riemann operator on a line bundle of large degree

Let `L` be a smooth complex line bundle over a compact connected Riemann surface `M` and `D` a
smooth real Cauchy–Riemann operator on `L`, realized as
`D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)`, `1 < p < ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). If `c₁(L)[M] + χ(M) > 0`, then `D` is onto
(`TauCeti.IsRealCauchyRiemannOperator.`
`sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos`).

This is the surjectivity half of the vanishing theorem for line bundles, McDuff–Salamon,
Theorem C.1.10 (iii), whose injectivity half is
`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg`: in
terms of the Maslov index `μ = 2 c₁(L)[M]`, `D` is onto when `μ + 2χ(M) > 0`. The cokernel of `D`
has the dimension of the kernel of the formal adjoint `D*` on smooth `(0,1)`-forms
(`TauCeti.IsRealCauchyRiemannOperator.finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint`),
and that kernel is zero when `c₁(L)[M] + χ(M) > 0`, by the zero count for its elements
(`TauCeti.IsRealCauchyRiemannOperator.`
`eq_zero_of_evalFundamentalClass_add_eulerChar_pos_of_formalAdjoint_eq_zero`).

The realization involves no metric, so the metrics and the metric connection through which the
formal adjoint computes the cokernel can also be chosen: on a compact connected Riemann surface,
`D` is onto whenever `c₁(L)[M] + χ(M) > 0`, with no metric data
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL_surjective_of_add_eulerChar_pos`).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) and its proof (p. 603).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold RealInnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {L : M → Type} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, AddCommGroup (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, Module ℂ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)] [∀ x, ContinuousSMul ℝ (L x)]
  [∀ x, ContinuousSMul ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealCauchyRiemannSurjective : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ L)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {D : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)

section Metric

variable [RiemannianBundle L] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ L]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) ℂ L)
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

include hD hDs in
/-- **The vanishing theorem for line bundles, surjectivity half** (McDuff–Salamon, Theorem
C.1.10 (iii), on a closed surface). On a compact connected Riemann surface `M`, for compatible
metrics, a smooth metric connection, the Riemannian volume and `1 < p < ∞`, a smooth real
Cauchy–Riemann operator `D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)` on a complex line bundle `L` with
`c₁(L)[M] + χ(M) > 0` is onto. -/
theorem sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos [CompactSpace M]
    [ConnectedSpace M]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : L x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hpos : 0 < ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) :
    Function.Surjective (hD.sobolevL A hDs volume p) := by
  -- The cokernel of `D` has the dimension of the kernel of `D*`, which is zero.
  have hker : hD.kerFormalAdjoint cov = ⊥ := (Submodule.eq_bot_iff _).2 fun η hη ↦ by
    obtain ⟨hηs, hη01, hη0⟩ := (hD.mem_kerFormalAdjoint cov).1 hη
    exact hD.eq_zero_of_evalFundamentalClass_add_eulerChar_pos_of_formalAdjoint_eq_zero cov hJ
      hDs (hηs.of_le (by simp)) hη01 hη0 hpos
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  have h0 := finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint A hD hDs cov hp hp_top
    hcov hJ hV
  rw [hker, finrank_bot] at h0
  exact LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h0))

end Metric

include hD hDs in
/-- **The vanishing theorem for line bundles with no metric data.** On a compact connected Riemann
surface `M`, for `1 < p < ∞`, a smooth real Cauchy–Riemann operator
`D : W^{1,p}(M, L) → Lᵖ(M, Λ^{0,1} ⊗ L)` on a complex line bundle `L` with `c₁(L)[M] + χ(M) > 0`
is onto. The realization involves no metric, so the metrics on `M` and `L` and the metric
connection through which the formal adjoint computes the cokernel can be chosen. -/
theorem sobolevL_surjective_of_add_eulerChar_pos [CompactSpace M] [ConnectedSpace M]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hpos : 0 < ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down + eulerChar M) :
    Function.Surjective (hD.sobolevL A hDs volume p) := by
  obtain ⟨gM, hgM⟩ := (ofComplexManifold ℂ M).exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨gM.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle gM
  obtain ⟨gL, hgL⟩ := exists_contMDiffRiemannianMetric_inner_smul_I (IB := 𝓘(ℝ, ℂ)) (n := ⊤)
    (F := ℂ) (V := L)
  let : RiemannianBundle L := ⟨gL.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle gL
  obtain ⟨cov, hcovs, hcov⟩ :=
    _root_.CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible
      (I := 𝓘(ℝ, ℂ)) (F := ℂ) (V := L) (n := ⊤) (k := ∞) le_rfl
  exact sobolevL_surjective_of_evalFundamentalClass_add_eulerChar_pos A hD hDs cov hp hp_top hcov
    hgM hgL hpos

end IsRealCauchyRiemannOperator

end TauCeti
