/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Signature of a nondegenerate metric

The positive and negative inertia indices of a continuous family of symmetric nondegenerate
tangent bilinear forms are locally constant.  The family is any continuous map into the total
space of the tangent bilinear-form bundle, so this covers a nondegenerate metric of any class
`C^k`, continuous metrics included, as well as a family of metrics depending on a parameter.  The
proof reads the forms in a tangent-bundle trivialization and applies stability of the signature
for continuous families of forms on the fixed model space.  The coordinate form is isometric to
the original form, so its inertia indices are intrinsic.

Thus a nondegenerate metric has one fixed signature on each connected component.  This is the
topological input for treating a nondegenerate metric of fixed signature as a
pseudo-Riemannian metric.

## Main results

* `TauCeti.Manifold.isLocallyConstant_sigPos_sigNeg_of_continuous` proves that the inertia
  indices of a continuous family of symmetric nondegenerate tangent bilinear forms are locally
  constant.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature` is the pair consisting of the positive
  and negative inertia indices; `signature_ofLE` says it does not depend on the regularity class
  the metric is read in.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_eq_of_linearEquiv`: two metrics whose
  quadratic forms at two points correspond under a linear equivalence of the tangent spaces have the
  same signature there.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLocallyConstant_signature` proves that this pair
  is locally constant.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_eq_of_mem_connectedComponent` and
  `signature_eq` give the connected-component and preconnected-space consequences.
* `Bundle.ContMDiffRiemannianMetric.signature_toNondegenerateMetric`: a Riemannian metric has
  signature `(dim M, 0)`.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Chapter 2.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

/-- The signature of a nondegenerate metric at a point, with the positive inertia index
first and the negative inertia index second. -/
def signature (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) : ℕ × ℕ :=
  (sigPos (g x).toBilinForm.toQuadraticMap, sigNeg (g x).toBilinForm.toQuadraticMap)

/-- The first component of the metric signature is its positive inertia index. -/
@[simp]
theorem signature_fst (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    (g.signature x).1 = sigPos (g x).toBilinForm.toQuadraticMap :=
  (rfl)

/-- The second component of the metric signature is its negative inertia index. -/
@[simp]
theorem signature_snd (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x : M) :
    (g.signature x).2 = sigNeg (g x).toBilinForm.toQuadraticMap :=
  (rfl)

/-- Lowering the regularity of a metric does not change its signature. -/
@[simp]
theorem signature_ofLE (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {l : ℕ∞ω}
    (hlk : l ≤ k) : (g.ofLE hlk).signature = g.signature :=
  funext fun x ↦ by simp [signature]

/-- Nondegenerate metrics `g` on `M` and `g'` on `N` have the same signature at `x` and at `y` if a
linear equivalence of the tangent spaces there carries the quadratic form of `g` to that of
`g'`. -/
theorem signature_eq_of_linearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {l : ℕ∞ω}
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (g' : ContMDiffNondegenerateMetric (I := J) (M := N) l) {x : M} {y : N}
    (e : TangentSpace I x ≃ₗ[ℝ] TangentSpace J y) (he : ∀ v, g' y (e v) (e v) = g x v v) :
    g.signature x = g'.signature y := by
  have hequiv : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (g' y).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := e
       map_app' := fun v ↦ by
        simpa only [LinearEquiv.toFun_eq_coe, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply] using he v }⟩
  exact Prod.ext (by rw [signature_fst, signature_fst, hequiv.sigPos_eq])
    (by rw [signature_snd, signature_snd, hequiv.sigNeg_eq])

end ContMDiffNondegenerateMetric

/-- A tangent bilinear form read in a trivialization has the same positive and negative inertia
indices as the form itself, on the base set of that trivialization. -/
theorem sigPos_sigNeg_tangentBilinFormInCoordinates (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (sigPos (tangentBilinFormInCoordinates a x ϕ).toBilinForm.toQuadraticMap,
      sigNeg (tangentBilinFormInCoordinates a x ϕ).toBilinForm.toQuadraticMap) =
      (sigPos ϕ.toBilinForm.toQuadraticMap, sigNeg ϕ.toBilinForm.toQuadraticMap) := by
  let e := (trivializationAt E (fun y : M ↦ TangentSpace I y) a)
    |>.continuousLinearEquivAt ℝ x hx
  have hequiv : QuadraticMap.Equivalent ϕ.toBilinForm.toQuadraticMap
      (tangentBilinFormInCoordinates a x ϕ).toBilinForm.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := e.toLinearEquiv, map_app' := fun v ↦ ?_ }⟩
    rw [tangentBilinFormInCoordinates_toBilinForm a hx]
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.congr_apply]
    exact congrArg (fun w ↦ ϕ w w) (e.symm_apply_apply v)
  exact Prod.ext hequiv.sigPos_eq.symm hequiv.sigNeg_eq.symm

/-- The positive and negative inertia indices of a continuous family of symmetric nondegenerate
tangent bilinear forms are locally constant. The family is a continuous map from an arbitrary
topological space to the total space of the tangent bilinear-form bundle, so its base point may
vary as well as the form. -/
theorem isLocallyConstant_sigPos_sigNeg_of_continuous {X : Type*} [TopologicalSpace X]
    {q : X → TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hq : Continuous q) (hsymm : ∀ y, (q y).snd.toBilinForm.IsSymm)
    (hnd : ∀ y, (q y).snd.toBilinForm.Nondegenerate) :
    IsLocallyConstant fun y ↦
      (sigPos (q y).snd.toBilinForm.toQuadraticMap,
        sigNeg (q y).snd.toBilinForm.toQuadraticMap) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y₀
  let a := (q y₀).proj
  let e := trivializationAt E (fun y : M ↦ TangentSpace I y) a
  let V : X → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ tangentBilinFormInCoordinates a (q y).proj (q y).snd
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt E _ a
  have he : ∀ᶠ y in nhds y₀, (q y).proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj _ _ |>.comp hq).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ha)
  have hV : ContinuousAt V y₀ := continuousAt_tangentBilinFormInCoordinates hq.continuousAt
  have hsymmV : (V y₀).toBilinForm.IsSymm := isSymm_tangentBilinFormInCoordinates a ha (hsymm y₀)
  have hndV : (V y₀).toBilinForm.Nondegenerate :=
    nondegenerate_tangentBilinFormInCoordinates a ha (hnd y₀)
  filter_upwards [he,
    ContinuousLinearMap.eventually_sigPos_toBilinForm_eq_of_continuousAt hsymmV hV hndV,
    ContinuousLinearMap.eventually_sigNeg_toBilinForm_eq_of_continuousAt hsymmV hV hndV]
    with y hy hpy hny
  rw [← sigPos_sigNeg_tangentBilinFormInCoordinates a hy,
    ← sigPos_sigNeg_tangentBilinFormInCoordinates a ha]
  exact Prod.ext hpy hny

namespace ContMDiffNondegenerateMetric

/-- The signature of a nondegenerate metric of any class `C^k` is locally constant. -/
theorem isLocallyConstant_signature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) :
    IsLocallyConstant g.signature :=
  isLocallyConstant_sigPos_sigNeg_of_continuous
    (q := fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) g.contMDiff.continuous
    (fun x ↦ g.symm x) (fun x ↦ g.nondegenerate x)

/-- The metric signature is constant on each connected component. -/
theorem signature_eq_of_mem_connectedComponent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) {x y : M}
    (hy : y ∈ connectedComponent x) : g.signature y = g.signature x :=
  g.isLocallyConstant_signature.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
    mem_connectedComponent

/-- On a preconnected manifold, a nondegenerate metric has one fixed signature. -/
theorem signature_eq [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (x y : M) :
    g.signature x = g.signature y :=
  g.isLocallyConstant_signature.apply_eq_of_preconnectedSpace x y

end ContMDiffNondegenerateMetric

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞ω}

/-- A Riemannian metric, viewed as a nondegenerate metric, has signature `(dim M, 0)` at every
point. -/
@[simp]
theorem signature_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M) :
    g.toNondegenerateMetric.signature x = (Module.finrank ℝ E, 0) := by
  by_cases hE : Module.Finite ℝ E
  swap
  -- In infinite dimensions both inertia indices and the dimension are `0` by convention.
  · exact Prod.ext ((QuadraticForm.sigPos_eq_zero_of_not_finite _ hE).trans
      (Module.finrank_of_not_finite hE).symm) (QuadraticForm.sigNeg_eq_zero_of_not_finite _ hE)
  have hpos : (g.toNondegenerateMetric x).toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ by
    simpa using g.pos x v hv
  exact Prod.ext (QuadraticForm.sigPos_eq_finrank_of_posDef hpos)
    (QuadraticForm.sigNeg_eq_zero_of_posDef hpos)

end Bundle.ContMDiffRiemannianMetric

end
