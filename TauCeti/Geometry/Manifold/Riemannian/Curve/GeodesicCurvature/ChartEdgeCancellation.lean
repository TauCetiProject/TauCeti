/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.IntegralReparametrization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cancellation of signed geodesic curvature on a shared chart edge

If the second chart edge lies in the image of the first and traverses the
endpoints in reverse order, their signed geodesic-curvature integrals cancel.
A smooth left inverse of the first coordinate path supplies their parameter
change through the chart transition.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffAt_chart_path (e : OpenPartialHomeomorph M F)
    (he : ContMDiffOn 𝓘(ℝ, F) I 2 e.symm e.target)
    {p : ℝ → F} {t : ℝ} (hp : ContDiffAt ℝ 2 p t) (ht : p t ∈ e.target) :
    ContMDiffAt 𝓘(ℝ) I 2 (e.symm ∘ p) t :=
  (he.contMDiffAt (e.open_target.mem_nhds ht)).comp t hp.contMDiffAt

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Signed curvature integrals cancel when the second chart path lies in the image of
the first and reverses its endpoints. A smooth left inverse of the first coordinate path
gives the parameter change. Injectivity of the second path makes this change strictly
decreasing. -/
theorem integral_geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_chart_add_eq_zero
    (o : Orientation I M (Fin 2)) (e f : OpenPartialHomeomorph M F)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {p q : ℝ → F} {r : F → ℝ}
    (he : ContMDiffOn I 𝓘(ℝ, F) 2 e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, F) I 2 e.symm e.target)
    (hfi : ContMDiffOn 𝓘(ℝ, F) I 2 f.symm f.target)
    (hp : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 p t)
    (hq : ∀ t ∈ Icc c d, ContDiffAt ℝ 2 q t)
    (hr : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 r (p t))
    (hleft : LeftInvOn r p (Icc a b)) (hqinj : InjOn q (Icc c d))
    (het : MapsTo p (Icc a b) e.target) (hft : MapsTo q (Icc c d) f.target)
    (himage : MapsTo (f.symm ∘ q) (Icc c d) ((e.symm ∘ p) '' Icc a b))
    (hstart : f.symm (q c) = e.symm (p b))
    (hend : f.symm (q d) = e.symm (p a)) :
    let γ := e.symm ∘ p
    let η := f.symm ∘ q
    (∫ t in c..d, geodesicCurvature η (orientedUnitNormal o η) t * ‖curveVelocity I η t‖) +
      (∫ t in a..b, geodesicCurvature γ (orientedUnitNormal o γ) t * ‖curveVelocity I γ t‖) =
      0 := by
  let γ := e.symm ∘ p
  let η := f.symm ∘ q
  let φ := r ∘ e ∘ η
  have hread (s : ℝ) (hs : s ∈ Icc a b) : r (e (γ s)) = s :=
    (congrArg r (e.right_inv (het hs))).trans (hleft hs)
  have hside (t : ℝ) (ht : t ∈ Icc c d) : φ t ∈ Icc a b ∧ η t = γ (φ t) := by
    obtain ⟨s, hs, hts⟩ := himage ht
    have hφt : φ t = s := (congrArg (r ∘ e) hts.symm).trans (hread s hs)
    exact ⟨hφt.symm ▸ hs, hφt.symm ▸ hts.symm⟩
  have hφ (t : ℝ) (ht : t ∈ Icc c d) : ContDiffAt ℝ 2 φ t := by
    have ht' := (hside t ht).1
    have heηeq : e (η t) = p (φ t) :=
      (congrArg e (hside t ht).2).trans (e.right_inv (het ht'))
    have hsource : η t ∈ e.source := (hside t ht).2.symm ▸ e.map_target (het ht')
    have heη := (he.contMDiffAt (e.open_source.mem_nhds hsource)).comp t
      (contMDiffAt_chart_path f hfi (hq t ht) (hft ht))
    have hrη : ContDiffAt ℝ 2 r (e (η t)) := heηeq.symm ▸ hr (φ t) ht'
    exact contMDiffAt_iff_contDiffAt.mp (hrη.contMDiffAt.comp t heη)
  have hcont : ContinuousOn φ (Icc c d) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hinj : InjOn φ (Icc c d) := by
    intro t ht s hs heq
    have hη : η t = η s := by rw [(hside t ht).2, (hside s hs).2, heq]
    exact hqinj ht hs (f.symm.injOn (hft ht) (hft hs) hη)
  have ha : φ c = b := (congrArg (r ∘ e) hstart).trans (hread b (right_mem_Icc.mpr hab))
  have hb : φ d = a := (congrArg (r ∘ e) hend).trans (hread a (left_mem_Icc.mpr hab))
  have hanti := hcont.strictAntiOn_of_injOn_Icc hcd (by rw [ha, hb]; exact hab) hinj
  have hsub : Ioo (min c d) (max c d) ⊆ Icc c d := by
    rw [min_eq_left hcd, max_eq_right hcd]
    exact Ioo_subset_Icc_self
  apply integral_geodesicCurvature_orientedUnitNormal_mul_norm_curveVelocity_add_eq_zero_of_comp
    o (fun t ht ↦ (hside t (hsub ht)).2) (by simpa only [uIcc_of_le hcd] using hcont)
    (fun t ht ↦ hφ t (hsub ht))
    (fun t ht ↦ contMDiffAt_chart_path e hei (hp _ (hside t (hsub ht)).1)
      (het (hside t (hsub ht)).1))
    ?_ ha hb
  intro t ht
  rw [min_eq_left hcd, max_eq_right hcd] at ht
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact hanti.antitoneOn.derivWithin_nonpos

end TauCeti.Manifold
