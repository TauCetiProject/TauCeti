/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.IdempotentRange
public import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.Geometry.Manifold.MFDeriv.Inner

/-!
# The connection on the range of a family of projections

For a differentiable family of idempotents, the range inherits the connection of the trivial bundle.
The connection is `C^n` for `C^(n+1)` projections; it respects the metric for self-adjoint
projections over a real base. The geometric range maps themselves are in
`TauCeti.Geometry.Manifold.VectorBundle.IdempotentRange`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

section Connection

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] [CompleteSpace F]
  {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F']

/-- The **connection `p ∘ d` on the range bundle** of a differentiable family `p` of
projections. -/
def rangeConnection
    (hp : MDifferentiable I 𝓘(𝕜, F →L[𝕜'] F) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative I F' (fun x ↦ (p x).range) :=
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  (CovariantDerivative.trivial (I := I) (M := B) F).summand
    (rangeInclusion 𝕜 p) (rangeRetraction 𝕜 p)
    (mdifferentiable_rangeInclusion hp hidem hF')
    (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x)))

/-- The connection of the range bundle is the one induced on a direct summand of the trivial
bundle. -/
theorem rangeConnection_eq_summand
    (hp : MDifferentiable I 𝓘(𝕜, F →L[𝕜'] F) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    rangeConnection hp hidem hF' =
      (CovariantDerivative.trivial (I := I) (M := B) F).summand
        (rangeInclusion 𝕜 p) (rangeRetraction 𝕜 p)
        (mdifferentiable_rangeInclusion hp hidem hF')
        (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x))) := (rfl)

/-- The connection of the range bundle differentiates a section as a function to the ambient space
and projects. -/
theorem coe_rangeConnection_apply
    (hp : MDifferentiable I 𝓘(𝕜, F →L[𝕜'] F) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (s : Π x, (p x).range) (x : B)
    (v : TangentSpace I x) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    (rangeConnection hp hidem hF' s x v : F) = p x (mvfderiv I (fun y ↦ (s y : F)) x v) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  refine (congrArg Subtype.val (CovariantDerivative.summand_apply
    (CovariantDerivative.trivial (I := I) (M := B) F)
    (mdifferentiable_rangeInclusion hp hidem hF')
    (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x))) s x v)).trans ?_
  simp only [coe_rangeRetraction_apply, rangeInclusion_apply]
  exact congrArg (fun L : TangentSpace I x →L[𝕜] F ↦ p x (L v))
    (CovariantDerivative.trivial_apply (I := I) F (fun y ↦ (s y : F)) x)

/-- A `C^(n+1)` projection family induces a `C^n` connection. -/
theorem contMDiffCovariantDerivative_rangeConnection [IsManifold I 1 B]
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) (n + 1) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative.ContMDiffCovariantDerivative
      (rangeConnection (hp.mdifferentiable (by simp)) hidem hF') n := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  exact CovariantDerivative.ContMDiffCovariantDerivative.summand _
    (contMDiff_rangeInclusion hp hidem hF')
    ((contMDiff_rangeRetraction hp hidem hF').of_le le_self_add)
    (fun x ↦ LinearMap.IsIdempotentElem.rangeRestrict_coe
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap (hidem x)))

end Connection

section Metric

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I 1 B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F'] [FiniteDimensional ℝ F']

/-- **The connection of the range bundle is metric** when the projections are self-adjoint. -/
theorem isMetricCompatible_rangeConnection
    {n : ℕ∞ω} (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) n p)
    (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (hn : n ≠ 0)
    (hsymm : ∀ x v w, ⟪p x v, w⟫_ℝ = ⟪v, p x w⟫_ℝ) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeInnerProductSpace p
    let hp1 := hp.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
    let _ := rangeContMDiffVectorBundle hp1 hidem hF'
    let _ := isContMDiffRiemannianBundle_range hp1 hidem hF'
    CovariantDerivative.IsMetricCompatible
      (rangeConnection (hp.mdifferentiable hn) hidem hF') := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let hp1 := hp.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  let _ := rangeContMDiffVectorBundle hp1 hidem hF'
  let _ := rangeInnerProductSpace p
  let _ := isContMDiffRiemannianBundle_range hp1 hidem hF'
  dsimp only
  rw [CovariantDerivative.isMetricCompatible_iff]
  rintro x X σ τ - hσ hτ
  have hσ' := (mdifferentiableAt_range_section_iff hp hidem hF' hn).1 hσ
  have hτ' := (mdifferentiableAt_range_section_iff hp hidem hF' hn).1 hτ
  have h (a : (p x).range) : p x (a : F) = a :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hidem x) a
  -- The product rule in the ambient space; `p x` is self-adjoint and fixes the range.
  simp only [rangeInnerProductSpace_inner p, coe_rangeConnection_apply]
  rw [mvfderiv_inner_apply hσ' hτ', hsymm, h, ← hsymm, h]

end Metric

end TauCeti
