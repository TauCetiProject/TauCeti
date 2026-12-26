/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Related
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse
public import TauCeti.Topology.SeparatedMap
import TauCeti.Topology.Covering.Convex

/-!
# Integral curves and maximal flows on differentiable coverings

A covering map whose differential has a continuous linear left inverse at each point lifts
integral curves of related vector fields through any prescribed point above their initial point.
Their maximal existence intervals agree, so completeness lifts as well.

The curve is first lifted continuously (`IsCoveringMap.exists_continuousOn_lift_of_convex`), as
for geodesics in `TauCeti.Geometry.Manifold.Riemannian.Covering.Complete`. Then
`IsMIntegralCurveOn.of_comp` recovers its velocity from the velocity downstairs. For a prescribed
curve we need the immersion and field hypotheses only above its image.
Neither uniqueness of the vector fields' integral curves nor completeness of their model spaces
is needed for the interval equality. On a Hausdorff `C¹` base, if the base field is `C¹` at the
points of the image, the covering intertwines the maximal flows at every time
(`IsCoveringMap.apply_flowOf`), even outside their domains. For complete `C¹` fields the
covering also intertwines the global flows (`IsCoveringMap.apply_globalFlow`).
-/

public section

open Function Set TauCeti
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {p : M → N} {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}

namespace IsCoveringMap

/-- An integral curve on an interval lifts through an immersive covering with prescribed initial
point. Immersion and relatedness are required only above the image of the curve. -/
theorem exists_isMIntegralCurveOn_lift (hcov : IsCoveringMap p)
    {γ : ℝ → N} {s : Set ℝ} (hp : ∀ z, p z ∈ γ '' s → IsDiffImmersionAt I J p z)
    (hXY : ∀ z, p z ∈ γ '' s → mfderiv I J p z (X z) = Y (p z))
    (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hγ : IsMIntegralCurveOn γ Y s)
    (x : M) (hx : γ t₀ = p x) :
    ∃ Γ : ℝ → M, Γ t₀ = x ∧ IsMIntegralCurveOn Γ X s ∧ EqOn (p ∘ Γ) γ s := by
  obtain ⟨Γ, hΓc, hΓ₀, hΓγ⟩ := hcov.exists_continuousOn_lift_of_convex hs.convex
    hγ.continuousOn ht₀ hx.symm
  have hmem (t : ℝ) (ht : t ∈ s) : p (Γ t) ∈ γ '' s := ⟨t, ht, (hΓγ ht).symm⟩
  exact ⟨Γ, hΓ₀, (hγ.congr hΓγ).of_comp (fun t ht ↦ hp _ (hmem t ht))
    (fun t ht ↦ hXY _ (hmem t ht)) hΓc, hΓγ⟩

/-- A global integral curve lifts uniquely through an immersive covering once its initial point is
specified. Uniqueness here is uniqueness of lifts of the specified curve, requiring no regularity
of either vector field. -/
theorem existsUnique_isMIntegralCurve_lift (hcov : IsCoveringMap p)
    {γ : ℝ → N} (hp : ∀ z, p z ∈ range γ → IsDiffImmersionAt I J p z)
    (hXY : ∀ z, p z ∈ range γ → mfderiv I J p z (X z) = Y (p z))
    (hγ : IsMIntegralCurve γ Y) {t₀ : ℝ} (x : M) (hx : γ t₀ = p x) :
    ∃! Γ : ℝ → M, Γ t₀ = x ∧ IsMIntegralCurve Γ X ∧ p ∘ Γ = γ := by
  obtain ⟨Γ, hΓ0, hΓ, hΓγ⟩ := hcov.exists_isMIntegralCurveOn_lift
    (fun z hz ↦ hp z (image_subset_range _ _ hz))
    (fun z hz ↦ hXY z (image_subset_range _ _ hz)) ordConnected_univ
    (mem_univ t₀) (hγ.isMIntegralCurveOn univ) x hx
  have hΓγ' : p ∘ Γ = γ := funext fun t ↦ hΓγ (mem_univ t)
  have hΓ' : IsMIntegralCurve Γ X := isMIntegralCurve_iff_isMIntegralCurveOn.2 hΓ
  refine ⟨Γ, ⟨hΓ0, hΓ', hΓγ'⟩, ?_⟩
  intro Γ' ⟨hΓ'0, hΓ'int, hΓ'γ⟩
  exact hcov.eq_of_comp_eq hΓ'int.continuous hΓ'.continuous
    (hΓ'γ.trans hΓγ'.symm) t₀ (hΓ'0.trans hΓ0.symm)

/-- An immersive covering preserves the maximal interval of related integral curves through
corresponding points. No uniqueness or field regularity assumptions are needed. -/
theorem maximalIntegralCurveInterval_eq (hcov : IsCoveringMap p)
    (hp : ∀ x, IsDiffImmersionAt I J p x)
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x)) (x : M) :
    maximalIntegralCurveInterval X x = maximalIntegralCurveInterval Y (p x) := by
  have hdp : MDifferentiable I J p := fun y ↦ (hp y).mdifferentiableAt
  refine Subset.antisymm (hdp.maximalIntegralCurveInterval_subset hXY x) ?_
  intro t ht
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  obtain ⟨Γ, hΓ0, hΓ, -⟩ := hcov.exists_isMIntegralCurveOn_lift
    (fun z _ ↦ hp z) (fun z _ ↦ hXY z) ordConnected_Ioo h0 hγ x hγ0
  exact hΓ.subset_maximalIntegralCurveInterval h0 hΓ0 ht

/-- Completeness ascends along an immersive covering relating the fields. The base field need
only be complete at the points of the image, since a covering need not be surjective. -/
theorem isCompleteVectorField (hcov : IsCoveringMap p)
    (hp : ∀ x, IsDiffImmersionAt I J p x)
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hY : ∀ x, maximalIntegralCurveInterval Y (p x) = univ) :
    IsCompleteVectorField X := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  exact (hcov.maximalIntegralCurveInterval_eq hp hXY x).trans (hY x)

/-- An immersive covering relating two fields intertwines their maximal flows at every time,
including outside the common interval. Only the base field needs to be `C¹` on the image. -/
theorem apply_flowOf [T2Space N] [IsManifold J 1 N] (hcov : IsCoveringMap p)
    (hp : ∀ x, IsDiffImmersionAt I J p x)
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hY : ∀ z, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)) (p z))
    (t : ℝ) (x : M) :
    p (flowOf X t x) = flowOf Y t (p x) := by
  have hdp : MDifferentiable I J p := fun y ↦ (hp y).mdifferentiableAt
  exact hdp.apply_flowOf_of_mem_imp hY hXY fun ht ↦ by
    rwa [mem_flowDomain, hcov.maximalIntegralCurveInterval_eq hp hXY, ← mem_flowDomain]

section GlobalFlow

variable [IsManifold I 1 M] [BoundarylessManifold I M]
  [CompleteSpace E'] [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N]

/-- **Immersive coverings intertwine global flows.** An immersive covering relating a `C¹` field
`X` to a complete `C¹` vector field `Y` carries the global flow of `X`, complete by
`IsCoveringMap.isCompleteVectorField`, to the global flow of `Y`. The covering separates points
upstairs and the split differential makes the source model a retract of the Banach base model. -/
theorem apply_globalFlow (hcov : IsCoveringMap p) (hp : ∀ x, IsDiffImmersionAt I J p x)
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)))
    (hYc : IsCompleteVectorField Y) (t : ℝ) (x : M) :
    haveI : T2Space M := hcov.t2Space
    haveI : CompleteSpace E := ContinuousLinearMap.HasLeftInverse.completeSpace
      (E := E) (F := E') (isDiffImmersionAt_iff.mp (hp x))
    p (globalFlow X hX (hcov.isCompleteVectorField hp hXY
      (fun _ ↦ hYc.maximalIntegralCurveInterval_eq_univ _)) t x) =
      globalFlow Y hY hYc t (p x) := by
  simp only [← flowOf_eq_globalFlow]
  exact hcov.apply_flowOf hp hXY (fun _ ↦ hY.contMDiffAt) t x

end GlobalFlow

end IsCoveringMap
