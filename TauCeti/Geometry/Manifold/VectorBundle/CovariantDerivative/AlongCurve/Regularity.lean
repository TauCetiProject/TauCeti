/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of covariant differentiation along curves

A `C^(n + 1)` tangent field along a `C^(n + 1)` curve has a `C^n` covariant derivative.
The field is an arbitrary section along the curve, with its original tangent-space carriers;
it need not extend to a vector field on the manifold. The within-set version applies to
parameter sets with unique derivatives, including nondegenerate closed intervals.

In a fixed chart, the coordinates of the covariant derivative are the derivative of the section
coordinates plus the Christoffel contraction of the section coordinates and the curve velocity.
The connection is required to be `C^n` locally on the trivialization base sets, as in
`ContMDiffCovariantDerivativeOn E n`.

Repeated differentiation supplies regularity for second covariant derivatives: for a locally
`C¹` connection and the stated manifold and tangent-bundle hypotheses, a `C²` section lift has
a `C¹` first covariant derivative and hence a continuous second covariant derivative. This
ensures continuity of the second covariant derivative occurring in the Jacobi equation. We also
record subset restriction of `alongCurveWithin` for `C¹` tangent-bundle sections.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2018, Ch. 4 and 10.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

section Regularity

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (γ : 𝕜 → M) (V : ∀ t, TangentSpace I (γ t))

/-- Near a parameter where the curve and section lift are `C¹`, the reading of the native
covariant derivative in any fixed chart is its defining fixed-chart coordinate formula. -/
theorem eventuallyEq_sectionCoord_alongCurveWithin {s : Set 𝕜} {t : 𝕜} {x : M}
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hV : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t) :
    sectionCoord 𝕜 (F := E) γ (alongCurveWithin cov γ V s) x =ᶠ[𝓝[s] t]
      alongCurveInChartWithin cov γ V s x := by
  let e := trivializationAt E (TangentSpace I) x
  have hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 1 γ s t :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)
      (n := 1)).contMDiffAt.comp_contMDiffWithinAt t hV
  have hbase := hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  have hγ' : ∀ᶠ r in 𝓝[s] t, ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 1 γ s r := by
    exact ((contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin (by norm_num)).1 hγ).filter_mono
      (nhdsWithin_mono t (subset_insert t s))
  have hV' : ∀ᶠ r in 𝓝[s] t, ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s r := by
    exact ((contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin (by norm_num)).1 hV).filter_mono
      (nhdsWithin_mono t (subset_insert t s))
  filter_upwards [hbase, hγ', hV'] with r hxr hγr hVr
  have hread := symmL_alongCurveInChartWithin cov γ V hxr
    (hγr.mdifferentiableWithinAt (by norm_num))
    (differentiableWithinAt_sectionCoord γ V
      (hVr.mdifferentiableWithinAt (by norm_num))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
  rw [sectionCoord_apply, ← hread]
  exact e.continuousLinearMapAt_symmL hxr _

variable {n : ℕ∞ω}
  [IsManifold I (n + 1) M]
  [ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I]

/-- Covariant differentiation loses one derivative for an arbitrary section lift along a curve.
Only local `C^n` regularity of the connection in one chart containing `γ t` is needed. -/
theorem contMDiffWithinAt_alongCurveWithin {s : Set 𝕜} {t : 𝕜} {x : M}
    [ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet]
    (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hV : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent (n + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin cov γ V s r)) s t := by
  let e := trivializationAt E (TangentSpace I) x
  have hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I (n + 1) γ s t :=
    (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x) (IB := I)
      (n := n + 1)).contMDiffAt.comp_contMDiffWithinAt t hV
  have hn : n ≤ n + 1 := le_self_add
  have h1 : (1 : ℕ∞ω) ≤ n + 1 := le_add_of_nonneg_left (zero_le : 0 ≤ n)
  have hv : ContDiffWithinAt 𝕜 (n + 1) (sectionCoord 𝕜 (F := E) γ V x) s t :=
    (contDiffWithinAt_sectionCoord_iff γ V hγ hx).2 hV
  have hu : ContDiffWithinAt 𝕜 (n + 1) (extChartAt I x ∘ γ) s t :=
    ((contMDiffAt_extChartAt' (by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx)).comp_contMDiffWithinAt
        t hγ).contDiffWithinAt
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le hn
  have hΓ : ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E →L[𝕜] E) n
      (christoffelMap (Module.finBasis 𝕜 E)
        (cov.isCovariantDerivativeOn (s := e.baseSet))) (γ t) :=
    (contMDiffOn_christoffelMap (Module.finBasis 𝕜 E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt (e.open_baseSet.mem_nhds hx)
  have hcoord : ContDiffWithinAt 𝕜 n (alongCurveInChartWithin cov γ V s x) s t := by
    rw [funext (alongCurveInChartWithin_apply cov γ V s x)]
    exact (hv.derivWithin hs le_rfl ht).add
      (((hΓ.comp_contMDiffWithinAt t (hγ.of_le hn)).contDiffWithinAt.clm_apply
        (hv.of_le hn)).clm_apply (hu.derivWithin hs le_rfl ht))
  apply (contDiffWithinAt_sectionCoord_iff γ (alongCurveWithin cov γ V s)
    (hγ.of_le hn) hx).1
  exact hcoord.congr_of_eventuallyEq_of_mem
    (eventuallyEq_sectionCoord_alongCurveWithin cov γ V hx
      (hV.of_le h1)) ht

/-- On a parameter set with unique derivatives, differentiating a `C^(n + 1)` section lift
along a `C^(n + 1)` curve produces a `C^n` section lift. The connection is `C^n` on each
canonical trivialization base set. -/
theorem contMDiffOn_alongCurveWithin {s : Set 𝕜}
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hs : UniqueDiffOn 𝕜 s)
    (hV : ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent (n + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin cov γ V s r)) s := by
  intro t ht
  let := hcov (γ t)
  exact contMDiffWithinAt_alongCurveWithin cov γ V hs ht
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) (hV t ht)

/-- The unrestricted covariant derivative of a `C^(n + 1)` section along a `C^(n + 1)` curve
is `C^n`, for a connection `C^n` on the canonical trivialization base sets. -/
theorem contMDiff_alongCurve
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    (hV : ContMDiff 𝓘(𝕜, 𝕜) I.tangent (n + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r))) :
    ContMDiff 𝓘(𝕜, 𝕜) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve cov γ V r)) := by
  rw [← contMDiffOn_univ]
  simpa only [alongCurveWithin_univ] using
    contMDiffOn_alongCurveWithin cov γ V hcov uniqueDiffOn_univ hV.contMDiffOn

/-- The covariant acceleration within a set with unique derivatives has a `C^n`
tangent-bundle lift when the curve is `C^(n+2)` there and the connection is `C^n` locally. -/
theorem contMDiffWithinAt_accelerationWithin {s : Set 𝕜} {t : 𝕜} {x : M}
    [ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet]
    (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s)
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I (n + 2) γ s t) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (accelerationWithin cov γ s r)) s t := by
  simp only [accelerationWithin_def]
  apply contMDiffWithinAt_alongCurveWithin cov γ _ hs ht hx
  rw [← funext (curveVelocityLiftWithin_apply (I := I) γ s)]
  exact hγ.contMDiffWithinAt_curveVelocityLiftWithin ht
    (by simp only [add_assoc, one_add_one_eq_two, le_refl]) hs.uniqueMDiffOn

/-- The covariant acceleration of a curve that is `C^(n+2)` at a parameter has a `C^n`
tangent-bundle lift there, for a connection that is `C^n` near the image parameter. -/
theorem contMDiffAt_acceleration {t : 𝕜} {x : M}
    [ContMDiffCovariantDerivativeOn E n cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet]
    (hx : γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) I (n + 2) γ t) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (acceleration cov γ r)) t := by
  simpa only [contMDiffWithinAt_univ, accelerationWithin_univ] using
    contMDiffWithinAt_accelerationWithin cov γ uniqueDiffOn_univ (mem_univ t) hx
      hγ.contMDiffWithinAt

end Regularity

/-- Restricting `alongCurveWithin` from `u` to a subset `s ⊆ u` at a point of unique
differentiability for a `C¹` tangent-bundle section along `γ`. -/
theorem alongCurveWithin_subset_of_contMDiffOn_one
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ : 𝕜 → M} {W : ∀ t, TangentSpace I (γ t)} {s u : Set 𝕜} {r : 𝕜}
    (hsub : s ⊆ u) (hs : UniqueDiffWithinAt 𝕜 s r)
    (hW : ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) u)
    (hr : r ∈ s) :
    alongCurveWithin cov γ W s r = alongCurveWithin cov γ W u r := by
  let _ : IsManifold I (1 + 1) M := ‹IsManifold I 2 M›
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hγr : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 1 γ u r :=
    (Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp_contMDiffWithinAt r (hW r (hsub hr))
  exact alongCurveWithin_subset cov γ W hsub hs
    (differentiableWithinAt_sectionCoord γ W ((hW r (hsub hr)).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
    (by
      simpa [writtenInExtChartAt] using
        (hγr.mdifferentiableWithinAt one_ne_zero).differentiableWithinAt_writtenInExtChartAt)

end CovariantDerivative
