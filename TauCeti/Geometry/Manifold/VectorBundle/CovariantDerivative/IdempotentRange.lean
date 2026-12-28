/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.IdempotentRange

/-!
# The connection on the range of a family of projections

For a `C^1` family of idempotents, the range inherits the connection of the trivial bundle.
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
  [IsScalarTower 𝕜 𝕜' F] [CompleteSpace F] [CompleteSpace 𝕜]
  {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F'] [FiniteDimensional 𝕜 F']

/-- The **connection `p ∘ d` on the range bundle** of a smooth family `p` of projections. -/
def rangeConnection
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (hn : n ≠ 0) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative I F' (fun x ↦ (p x).range) :=
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  (CovariantDerivative.trivial (I := I) (M := B) F).summand
    (rangeInclusion 𝕜 p) (rangeRetraction 𝕜 p)
    ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable hn)
    (fun x a ↦ rangeRetraction_rangeInclusion 𝕜 (hidem x) a)

/-- The connection of the range bundle is the one induced on a direct summand of the trivial
bundle. -/
theorem rangeConnection_eq_summand
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (hn : n ≠ 0) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    rangeConnection hp hidem hF' hn =
      (CovariantDerivative.trivial (I := I) (M := B) F).summand
        (rangeInclusion 𝕜 p) (rangeRetraction 𝕜 p)
        ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable hn)
        (fun x a ↦ rangeRetraction_rangeInclusion 𝕜 (hidem x) a) := (rfl)

/-- The connection of the range bundle differentiates a section as a function to the ambient space
and projects. -/
theorem coe_rangeConnection_apply
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (hn : n ≠ 0) (s : Π x, (p x).range) (x : B)
    (v : TangentSpace I x) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    (rangeConnection hp hidem hF' hn s x v : F) = p x (mvfderiv I (fun y ↦ (s y : F)) x v) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  refine (congrArg Subtype.val (CovariantDerivative.summand_apply
    (CovariantDerivative.trivial (I := I) (M := B) F)
    ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable hn)
    (fun x a ↦ rangeRetraction_rangeInclusion 𝕜 (hidem x) a) s x v)).trans ?_
  simp only [coe_rangeRetraction_apply, rangeInclusion_apply]
  exact congrArg (fun L : TangentSpace I x →L[𝕜] F ↦ p x (L v))
    (CovariantDerivative.trivial_apply (I := I) F (fun y ↦ (s y : F)) x)

/-- A `C^(n+1)` projection family induces a `C^n` connection. -/
theorem contMDiffCovariantDerivative_rangeConnection [IsManifold I 1 B] [FiniteDimensional 𝕜 F]
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) (n + 1) p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative.ContMDiffCovariantDerivative
      (rangeConnection hp hidem hF' (by simp)) n := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  exact CovariantDerivative.ContMDiffCovariantDerivative.summand _
    (contMDiff_rangeInclusion hp hidem hF')
    ((contMDiff_rangeRetraction hp hidem hF').of_le le_self_add)
    (fun x a ↦ rangeRetraction_rangeInclusion 𝕜 (hidem x) a)

end Connection

section Metric

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I 1 B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] [FiniteDimensional ℝ F] {p : B → F →L[𝕜'] F}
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
    CovariantDerivative.IsMetricCompatible (rangeConnection hp hidem hF' hn) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let hp1 := hp.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  let _ := rangeContMDiffVectorBundle hp1 hidem hF'
  let _ := rangeInnerProductSpace p
  let _ := isContMDiffRiemannianBundle_range hp1 hidem hF'
  dsimp only
  rw [rangeConnection_eq_summand]
  refine CovariantDerivative.isMetricCompatible_trivial.summand _ _ fun x a b ↦ ?_
  have h : p x (a : F) = a := ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hidem x) a
  -- The chosen range metric keeps the ambient norm, even across the module boundary.
  have hinner (c : (p x).range) : ⟪a, c⟫_ℝ = ⟪(a : F), (c : F)⟫_ℝ := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two a c,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two (a : F) (c : F)]
    simp only [← Submodule.norm_coe a, ← Submodule.norm_coe c, ← Submodule.norm_coe (a - c),
      Submodule.coe_sub]
  rw [rangeInclusion_apply, hinner, coe_rangeRetraction_apply]
  exact (congrArg (fun w : F ↦ ⟪w, b⟫_ℝ) h).symm.trans (hsymm x a b)

end Metric

end TauCeti
