/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Related
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft
public import TauCeti.Topology.SeparatedMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Integral curves and maximal flows on differentiable coverings

A covering map whose differential is a topological embedding at each point lifts integral
curves of related vector fields through any prescribed point above their initial point.
Their maximal existence intervals agree, so completeness lifts as well. The lifting and
maximal-interval arguments follow the geodesic treatment in
`TauCeti.Geometry.Manifold.Riemannian.Covering.Complete`.

The curve is first lifted continuously (`IsCoveringMapOn.existsUnique_continuousMap_lifts`).
Then `IsMIntegralCurveOn.of_comp` recovers its velocity from the velocity downstairs. For a
prescribed curve we need the covering, embedding and field hypotheses only over its image.
Neither uniqueness of the vector fields' integral curves nor completeness of their model spaces
is needed for the interval equality. On a Hausdorff `C¹` base, if the base field is `C¹` at the
points of the image, the covering intertwines the maximal flows at every time
(`IsCoveringMap.apply_flowOf`), even outside their domains. For a split differential and
complete `C¹` fields it also intertwines the global flows (`IsCoveringMap.apply_globalFlow`).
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

namespace IsCoveringMapOn

/-- An integral curve on an interval lifts through a prescribed initial point if the projection
is a covering with embedded differential and relates the fields over the image of the curve.
The lift is unique on the interval among continuous lifts with that initial value. -/
theorem exists_isMIntegralCurveOn_lift {γ : ℝ → N} {s : Set ℝ}
    (hcov : IsCoveringMapOn p (γ '' s))
    (hp : ∀ z, p z ∈ γ '' s → Topology.IsEmbedding (mfderiv I J p z))
    (hXY : ∀ z, p z ∈ γ '' s → mfderiv I J p z (X z) = Y (p z))
    (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hγ : IsMIntegralCurveOn γ Y s)
    (x : M) (hx : γ t₀ = p x) :
    ∃ Γ : ℝ → M, Γ t₀ = x ∧ IsMIntegralCurveOn Γ X s ∧ EqOn (p ∘ Γ) γ s ∧
      ∀ Γ' : ℝ → M, Γ' t₀ = x → ContinuousOn Γ' s → EqOn (p ∘ Γ') γ s → EqOn Γ' Γ s := by
  have := hs.convex.contractibleSpace ⟨t₀, ht₀⟩
  have := hs.convex.locallyPathConnectedSpace'
  obtain ⟨G, ⟨hG₀, hGγ⟩, hu⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨s.domRestrict γ, hγ.continuousOn.domRestrict⟩ (a₀ := ⟨t₀, ht₀⟩) hx.symm
    (fun t ↦ mem_image_of_mem γ t.property)
  -- Extend the lift from the subtype. Values outside the interval do not enter the equation.
  have : Nonempty M := ⟨x⟩
  obtain ⟨Γ, hΓc, hΓ⟩ := G.continuous.exists_continuousOn_eq
  have hΓγ : EqOn (p ∘ Γ) γ s := fun t ht ↦
    (congrArg p (hΓ ⟨t, ht⟩)).trans (congrFun hGγ ⟨t, ht⟩)
  have hmem (t : ℝ) (ht : t ∈ s) : p (Γ t) ∈ γ '' s := ⟨t, ht, (hΓγ ht).symm⟩
  refine ⟨Γ, (hΓ ⟨t₀, ht₀⟩).trans hG₀, (hγ.congr hΓγ).of_comp (fun t ht ↦ hp _ (hmem t ht))
    (fun t ht ↦ hXY _ (hmem t ht)) hΓc, hΓγ, ?_⟩
  intro Γ' hΓ'₀ hΓ'c hΓ'γ t ht
  have he := hu ⟨s.domRestrict Γ', hΓ'c.domRestrict⟩
    ⟨hΓ'₀, funext fun u ↦ hΓ'γ u.property⟩
  exact (DFunLike.congr_fun he ⟨t, ht⟩).trans (hΓ ⟨t, ht⟩).symm

/-- A global integral curve lifts uniquely through a covering with embedded differential once
the initial point is specified. This is uniqueness of lifts of a fixed curve, requiring no
regularity of either vector field. -/
theorem existsUnique_isMIntegralCurve_lift {γ : ℝ → N} (hcov : IsCoveringMapOn p (range γ))
    (hp : ∀ z, p z ∈ range γ → Topology.IsEmbedding (mfderiv I J p z))
    (hXY : ∀ z, p z ∈ range γ → mfderiv I J p z (X z) = Y (p z))
    (hγ : IsMIntegralCurve γ Y) {t₀ : ℝ} (x : M) (hx : γ t₀ = p x) :
    ∃! Γ : ℝ → M, Γ t₀ = x ∧ IsMIntegralCurve Γ X ∧ p ∘ Γ = γ := by
  have hcov' : IsCoveringMapOn p (γ '' univ) := by rwa [image_univ]
  obtain ⟨Γ, hΓ₀, hΓ, hΓγ, hu⟩ := hcov'.exists_isMIntegralCurveOn_lift
    (fun z hz ↦ hp z (image_subset_range _ _ hz))
    (fun z hz ↦ hXY z (image_subset_range _ _ hz)) ordConnected_univ (mem_univ t₀)
    (hγ.isMIntegralCurveOn univ) x hx
  simp only [eqOn_univ, continuousOn_univ] at hΓγ hu
  refine ⟨Γ, ⟨hΓ₀, isMIntegralCurve_iff_isMIntegralCurveOn.mpr hΓ, hΓγ⟩, ?_⟩
  rintro Γ' ⟨hΓ'₀, hΓ', hΓ'γ⟩
  exact hu Γ' hΓ'₀ hΓ'.continuous hΓ'γ

end IsCoveringMapOn

namespace IsCoveringMap

/-- A covering with embedded differential preserves the maximal interval of related integral
curves through corresponding points. No uniqueness or field regularity assumptions are needed. -/
theorem maximalIntegralCurveInterval_eq (hcov : IsCoveringMap p)
    (hp : ∀ x, Topology.IsEmbedding (mfderiv I J p x))
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x)) (x : M) :
    maximalIntegralCurveInterval X x = maximalIntegralCurveInterval Y (p x) := by
  have hdp : MDifferentiable I J p :=
    fun y ↦ mdifferentiableAt_of_mfderiv_injective (hp y).injective
  refine Subset.antisymm (hdp.maximalIntegralCurveInterval_subset hXY x) ?_
  intro t ht
  obtain ⟨γ, a, b, hγ, hγ0, h0, ht, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hcovγ : IsCoveringMapOn p (γ '' Ioo a b) := hcov.isCoveringMapOn.mono (subset_univ _)
  obtain ⟨Γ, hΓ0, hΓ, -⟩ := hcovγ.exists_isMIntegralCurveOn_lift
    (fun z _ ↦ hp z) (fun z _ ↦ hXY z) ordConnected_Ioo h0 hγ x hγ0
  exact hΓ.subset_maximalIntegralCurveInterval h0 hΓ0 ht

/-- Completeness ascends along a covering with embedded differential relating the fields.
The base field need only be complete on the image, since a covering need not be surjective. -/
theorem isCompleteVectorField (hcov : IsCoveringMap p)
    (hp : ∀ x, Topology.IsEmbedding (mfderiv I J p x))
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hY : ∀ x, maximalIntegralCurveInterval Y (p x) = univ) :
    IsCompleteVectorField X := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  exact (hcov.maximalIntegralCurveInterval_eq hp hXY x).trans (hY x)

/-- A covering with embedded differential relating two fields intertwines their maximal flows
at every time, including outside the common interval. Only the base field needs to be `C¹` on
the image. -/
theorem apply_flowOf [T2Space N] [IsManifold J 1 N] (hcov : IsCoveringMap p)
    (hp : ∀ x, Topology.IsEmbedding (mfderiv I J p x))
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hY : ∀ z, CMDiffAt 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)) (p z))
    (t : ℝ) (x : M) :
    p (flowOf X t x) = flowOf Y t (p x) := by
  have hdp : MDifferentiable I J p :=
    fun y ↦ mdifferentiableAt_of_mfderiv_injective (hp y).injective
  exact hdp.apply_flowOf_of_mem_imp hY hXY fun ht ↦ by
    rwa [mem_flowDomain, hcov.maximalIntegralCurveInterval_eq hp hXY, ← mem_flowDomain]

section GlobalFlow

variable [IsManifold I 1 M]
  [CompleteSpace E'] [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N]

/-- **Immersive coverings intertwine global flows.** An immersive covering relating a `C¹` field
`X` to a complete `C¹` vector field `Y` carries the global flow of `X`, complete by
`IsCoveringMap.isCompleteVectorField`, to the global flow of `Y`. The covering separates points
upstairs, its local sections preserve interior points, and the split differential makes the
source model a retract of the Banach base model. -/
theorem apply_globalFlow (hcov : IsCoveringMap p) (hp : ∀ x, IsDiffImmersionAt I J p x)
    (hXY : ∀ x, mfderiv I J p x (X x) = Y (p x))
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)))
    (hYc : IsCompleteVectorField Y) (t : ℝ) (x : M) :
    haveI : BoundarylessManifold I M :=
      hcov.isLocalHomeomorph.boundarylessManifold_of_isDiffImmersionAt hp
        (fun _ ↦ BoundarylessManifold.isInteriorPoint)
    haveI : T2Space M := hcov.t2Space
    haveI : CompleteSpace E := (hp x).completeSpace
    p (globalFlow X hX (hcov.isCompleteVectorField (fun z ↦ (hp z).isEmbedding_mfderiv) hXY
      (fun _ ↦ hYc.maximalIntegralCurveInterval_eq_univ _)) t x) =
      globalFlow Y hY hYc t (p x) := by
  simp only [← flowOf_eq_globalFlow]
  exact hcov.apply_flowOf (fun z ↦ (hp z).isEmbedding_mfderiv) hXY (fun _ ↦ hY.contMDiffAt) t x

end GlobalFlow

end IsCoveringMap
