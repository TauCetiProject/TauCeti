/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.Basic
public import TauCeti.Topology.IsLocalHomeomorph.CompactLifting
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.IsLocalHomeomorph.Basic
import Mathlib.Topology.SeparatedMap

/-!
# Lifting short curves through nonsingular exponential balls

A `C¹` curve of length at most `r` lifts through a nonsingular exponential map
on the tangent ball of radius `R` from any starting vector `u` with
`‖u‖ + r < R`. The lift stays in the closed ball of radius `‖u‖ + r`.
Lifts from distinct initial vectors remain distinct, preserving fiber multiplicity
along the curve.

The polar length inequality derives this compact confinement for every partial lift. The
exponential map need not be injective on the ball, and completeness is not assumed.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- A continuous lift through a nonsingular exponential ball is `C¹` when its projection is. -/
private theorem contDiffOn_lift_riemannianExp {p : M} {R : ℝ}
    (hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I 1
      (riemannianExp I M p) (Metric.ball 0 R))
    {c : ℝ → M} {a b : ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc a b))
    {l : ℝ → TangentSpace I p} (hl : ContinuousOn l (Icc a b))
    (hp : EqOn (riemannianExp I M p ∘ l) c (Icc a b))
    (hm : MapsTo l (Icc a b) (Metric.ball 0 R)) : ContDiffOn ℝ 1 l (Icc a b) := by
  exact contMDiffOn_iff_contDiffOn.mp ((hlocal.comp_contMDiffOn_iff hm hl).1 (hc.congr hp))

/-- A nonsingular exponential ball carries its canonical local diffeomorphism structure. -/
private theorem isLocalDiffeomorphOn_riemannianExp_ball {p : M} {R : ℝ}
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v)) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I 1 (riemannianExp I M p)
      (Metric.ball 0 R) := by
  have hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p :=
    fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)
  intro v
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (((contMDiffOn_riemannianExp (I := I) p).of_le (by simp)).mono hdom)
    Metric.isOpen_ball v.property BoundarylessManifold.isInteriorPoint le_rfl
    (hinj v v.property) (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq

/-- A `C¹` curve of length at most `r` lifts from a vector `u` in its initial fiber
if the exponential differential is injective on the ball of radius `R > ‖u‖ + r`.
The lift stays in the closed ball of radius `‖u‖ + r`. -/
theorem exists_lift_riemannianExp_Icc_from {p : M} {u : TangentSpace I p}
    {r R : ℝ} (hr : 0 ≤ r) (huR : ‖u‖ + r < R)
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {c : ℝ → M} {a b : ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc a b))
    (hu : riemannianExp I M p u = c a)
    (hlen : Manifold.pathELength I c a b ≤ ENNReal.ofReal r) :
    ∃ l : ℝ → TangentSpace I p, ContDiffOn ℝ 1 l (Icc a b) ∧ l a = u ∧
      EqOn (riemannianExp I M p ∘ l) c (Icc a b) ∧
      MapsTo l (Icc a b) (Metric.closedBall 0 (‖u‖ + r)) := by
  have hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p :=
    fun v hv ↦ mem_expDomain_of_injective_mfderiv_riemannianExp (hinj v hv)
  have hlocal := isLocalDiffeomorphOn_riemannianExp_ball hinj
  have hKU : Metric.closedBall (0 : TangentSpace I p) (‖u‖ + r) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball huR
  have htrap : ∀ t ∈ Icc a b, ∀ l : ℝ → TangentSpace I p,
      ContinuousOn l (Icc a t) → l a = u →
      EqOn (riemannianExp I M p ∘ l) c (Icc a t) →
      MapsTo l (Icc a t) (Metric.ball 0 R) → l t ∈ Metric.closedBall 0 (‖u‖ + r) := by
    intro t ht l hl h0 hp hm
    have hc' := hc.mono (Icc_subset_Icc le_rfl ht.2)
    have hl' := contDiffOn_lift_riemannianExp hlocal hc' hl hp hm
    have hpolar := ofReal_abs_norm_sub_norm_le_pathELength_riemannianExp ht.1 hl'
      (hm.mono_right hdom)
    rw [h0, Manifold.pathELength_congr hp] at hpolar
    have hbound := (ENNReal.ofReal_le_ofReal_iff hr).mp
      (hpolar.trans ((Manifold.pathELength_mono le_rfl ht.2).trans hlen))
    exact mem_closedBall_zero_iff.mpr (add_comm r ‖u‖ ▸
      sub_le_iff_le_add.mp ((le_abs_self _).trans hbound))
  obtain ⟨l, hl, h0, hp, hm⟩ :=
    (hlocal.isLocalHomeomorphOn.mono hKU).exists_lift_Icc_of_isCompact
      Metric.isOpen_ball hc.continuousOn (mem_ball_zero_iff.mpr
        ((le_add_of_nonneg_right hr).trans_lt huR)) hu
      (isCompact_closedBall (0 : TangentSpace I p) (‖u‖ + r)) hKU htrap
  exact ⟨l, contDiffOn_lift_riemannianExp hlocal hc hl hp (hm.mono_right hKU), h0, hp, hm⟩

/-- A `C¹` curve of length at most `r < R` starting at `p` has a `C¹` lift from zero through
the exponential map if its differential is injective on the tangent ball of radius `R`.
The lift stays in the closed ball of radius `r`; injectivity of the exponential map itself
is not required. -/
theorem exists_lift_riemannianExp_Icc {p : M} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {c : ℝ → M} {a b : ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc a b)) (hc0 : c a = p)
    (hlen : Manifold.pathELength I c a b ≤ ENNReal.ofReal r) :
    ∃ l : ℝ → TangentSpace I p, ContDiffOn ℝ 1 l (Icc a b) ∧ l a = 0 ∧
      EqOn (riemannianExp I M p ∘ l) c (Icc a b) ∧
      MapsTo l (Icc a b) (Metric.closedBall 0 r) := by
  simpa only [norm_zero, zero_add] using exists_lift_riemannianExp_Icc_from hr
    (by simpa only [norm_zero, zero_add] using hrR) hinj hc
    ((riemannianExp_zero p).trans hc0.symm) hlen

/-- Distinct points of the initial fiber of a short curve lift to distinct points of
its terminal fiber, provided the radial margin holds at each starting point. -/
theorem exists_injective_riemannianExp_fiber_at_curve_endpoint {p : M} {ι : Type*}
    {r R : ℝ} (hr : 0 ≤ r)
    (hinj : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc a b))
    (hlen : Manifold.pathELength I c a b ≤ ENNReal.ofReal r)
    {y : ι → TangentSpace I p} (hy : Injective y)
    (hproj : ∀ i, riemannianExp I M p (y i) = c a) (hmargin : ∀ i, ‖y i‖ + r < R) :
    ∃ z : ι → TangentSpace I p, Injective z ∧
      ∀ i, ‖z i‖ ≤ ‖y i‖ + r ∧ riemannianExp I M p (z i) = c b := by
  choose l hl hstart hproj' hmaps using fun i ↦
    exists_lift_riemannianExp_Icc_from hr (hmargin i) hinj hc (hproj i) hlen
  let B := Metric.ball (0 : TangentSpace I p) R
  let f := B.domRestrict (riemannianExp I M p)
  have hf : IsLocalHomeomorph f :=
    (isLocalDiffeomorphOn_riemannianExp_ball hinj).isLocalHomeomorphOn
      |>.isLocalHomeomorph_domRestrict Metric.isOpen_ball
  let L (i : ι) (t : Icc a b) : B :=
    ⟨l i t, Metric.closedBall_subset_ball (hmargin i) (hmaps i t.property)⟩
  have hL (i : ι) : Continuous (L i) :=
    (continuousOn_iff_continuous_domRestrict.mp (hl i).continuousOn).subtype_mk _
  have a_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have b_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨fun i ↦ l i b, ?_, fun i ↦ ⟨mem_closedBall_zero_iff.mp (hmaps i b_mem), hproj' i b_mem⟩⟩
  intro i j hij
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : L i = L j := (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective
    (hL i) (hL j) (funext fun t ↦ (hproj' i t.property).trans (hproj' j t.property).symm)
    ⟨b, b_mem⟩ (Subtype.ext hij)
  have hleft := congrArg (fun m : Icc a b → B ↦ (m ⟨a, a_mem⟩).val) heq
  exact hy ((hstart i).symm.trans (hleft.trans (hstart j)))

end TauCeti.Manifold
