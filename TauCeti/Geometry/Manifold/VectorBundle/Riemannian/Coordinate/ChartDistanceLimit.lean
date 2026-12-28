/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.ChartDistance
public import TauCeti.Geometry.Manifold.Gluing.RiemannianMetric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Coordinate.Metric
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Bilinear

/-!
# Riemannian metrics on realized chart-distance limits

Smooth limit coefficients glue to a single Riemannian metric. Compatibility holds because the
source coefficients agree under the source changes of coordinates, whose first derivatives
converge to the first derivatives of the limit transitions.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Bundle.ContMDiffRiemannianMetric Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- Locally uniform limits of source metric coefficients with smooth positive-definite limits
give a unique smooth Riemannian metric on a realized chart-distance limit under the atlas hypotheses
of `isManifold_of_tendstoLocallyUniformly_chartDistances`. It recovers the limit coefficients
along each chart. Compatibility of the coefficients is only required eventually at each point
of an overlap of the limit charts. -/
theorem existsUnique_contMDiffRiemannianMetric_of_chartDistances {ι E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace Z]
    {U : ι → Opens E} {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]
    {c : ∀ i, U i → Z} {e : ∀ n i, U i → Y n} {a : ι → ℝ}
    (hc : ∀ i, Topology.IsOpenEmbedding (c i)) (hcover : ∀ z, ∃ i x, c i x = z)
    (he : ∀ i, ∀ᶠ n in atTop, Topology.IsOpenEmbedding (e n i)) (ha : ∀ i, 0 < a i)
    (hconn : ∀ i (y : U i) r, ∀ᶠ n in atTop, IsPreconnected (Metric.ball (e n i y) r))
    (hlow : ∀ i, ∀ᶠ n in atTop, ∀ x y, a i * dist x y ≤ dist (e n i x) (e n i y))
    (hdist : ∀ i j, TendstoLocallyUniformly
      (fun n (p : U i × U j) ↦ dist (e n i p.1) (e n j p.2))
      (fun p ↦ dist (c i p.1) (c j p.2)) atTop)
    (f : ι → ι → ℕ → E → E)
    (hrep : ∀ i j, ∀ᶠ n in atTop, ∀ (x : U i) (y : U j),
      e n i x = e n j y → f i j n x = (y : E))
    (hsmooth : ∀ i j (x : U i), c i x ∈ range (c j) →
      ∃ V : Set E, IsOpen V ∧ (x : E) ∈ V ∧ ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f i j k) V)
    (hbound : ∀ i j (K : Set E), IsCompact K →
      K ⊆ (Subtype.val : U i → E) '' (c i ⁻¹' range (c j)) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i j k) x‖ ≤ B)
    {A : ι → ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {B : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ i, TendstoLocallyUniformlyOn (A i) (B i) atTop (U i))
    (hBdiff : ∀ i, ContDiffOn ℝ ∞ (B i) (U i))
    (hBsymm : ∀ i x, x ∈ U i → ∀ v w, B i x v w = B i x w v)
    (hBpos : ∀ i x, x ∈ U i → ∀ v, v ≠ 0 → 0 < B i x v v)
    (hsource : ∀ i j (x : U i), c i x ∈ range (c j) → ∀ᶠ k in atTop, ∀ v w,
      A j k (f i j k x) (fderiv ℝ (f i j k) x v) (fderiv ℝ (f i j k) x w) = A i k x v w) :
    letI := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
    ∃ hM : IsManifold 𝓘(ℝ, E) ∞ Z,
      letI := hM
      ∃! G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : Z → Type _),
        ∀ i (x : U i) (v w : E), G.inner (c i x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x w) = B i x v w := by
  let := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
  let htrans (i j) := exists_contMDiffAt_transition_and_tendsto_fderiv_of_chartDistances
    (hc i).continuous (hc j) (he j) (ha j) (hconn j) (hlow j) (hdist i j) (f i j) (hrep i j)
      (hsmooth i j) (hbound i j)
  have htransition (i j) (x : U i) (y : U j) (hxy : c i x = c j y) :
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i := by
    obtain ⟨_, T, hT, heq, _⟩ := htrans i j x y hxy
    exact ⟨T, hT, heq⟩
  let hM := isManifold_chartedSpaceOfIsOpenEmbedding hc hcover htransition
  let g (i : ι) := ofContDiffOnBilin (U := U i) (hBdiff i) (hBsymm i) (hBpos i)
  have hinner (i) (x : U i) (v w : E) : (g i).inner x v w = B i x v w :=
    ofContDiffOnBilin_inner (hBdiff i) (hBsymm i) (hBpos i) x v w
  have hlocal : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (∞ + 1) (c i) := by
    simpa using isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hc hcover htransition
  have hcompat (i j) (x : U i) (y : U j) (hxy : c i x = c j y) (v w v' w' : E)
      (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) y v')
      (hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) y w') :
      (g i).inner x v w = (g j).inner y v' w' := by
    have hx : c i x ∈ range (c j) := ⟨y, hxy.symm⟩
    obtain ⟨hval, T, hT, heq, hD⟩ := htrans i j x y hxy
    have hTy : T x = y := (hc j).injective (heq.eq_of_nhds.trans hxy)
    have hdg := (hlocal j (T x)).mdifferentiableAt (by simp)
    have hvec (u u' : E) (h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c i) x u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) y u') : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x u = u' := by
      have hd := mfderiv_apply_mfderiv_of_eventuallyEq_comp heq hdg
        (hT.mdifferentiableAt (by simp)) u
      rw [hTy] at hd
      exact ((hlocal j).isInvertible_mfderiv (by simp) y).injective (hd.trans h)
    have h := pullback_bilin_mfderiv_eq_of_tendsto (x := x) (f₀ := T) (f := f i j)
      (fun v w ↦ ((hB i).tendsto_at x.property).eval_const v |>.eval_const w) (hB j)
      (hBdiff j).continuousOn (by simpa only [hTy] using hval) hD
      (hsource i j x hx) v w
    rw [hvec v v' hv, hvec w w' hw, hTy] at h
    exact (hinner i x v w).trans (h.symm.trans (hinner j y v' w').symm)
  obtain ⟨G, hG, huniq⟩ :=
    existsUnique_contMDiffRiemannianMetric_of_isLocalDiffeomorph hlocal hcover g hcompat
  exact ⟨hM, G, fun i x v w ↦ (hG i x v w).trans (hinner i x v w),
    fun K hK ↦ huniq K (fun i x v w ↦ (hK i x v w).trans (hinner i x v w).symm)⟩

end TauCeti
