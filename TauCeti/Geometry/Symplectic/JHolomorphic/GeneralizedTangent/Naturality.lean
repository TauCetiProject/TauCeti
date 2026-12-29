/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Ramification
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# The generalized tangent bundle and critical points of composites

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve on a connected Riemann surface and
`g : N → N'` a smooth map whose derivative at `u x` is injective. Then `dg` carries the generalized
tangent space of `u` at `x` onto that of `g ∘ u`,

`T_(g ∘ u)(x) = dg (T_u(x))`

(`ContMDiff.generalizedTangentSpace_comp_left`), critical points of `u` included. In the charts at
`x`, `u x` and `g (u x)`, if `du_z = F z ∘ (z - a) ^ k` with `F` continuous and `F a` injective,
then `d(g ∘ u)_z = (dg_(u z) ∘ F z) ∘ (z - a) ^ k`, and the leading value `dg_(u x) ∘ F a` has range
`dg (range (F a))`. In particular the two curves have critical points of the same order
(`ContMDiff.criticalPointOrder_comp_left`).

For a finite holomorphic map `φ : T → S` of compact Riemann surfaces, the total critical order of
the multiple cover `u ∘ φ` is `Z(d(u ∘ φ)) = R(φ) + deg φ · Z(du)`, with `R(φ)` the ramification
degree of `φ` (`ContMDiff.totalCriticalPointOrder_comp_finiteHolomorphicMap`). So `u ∘ φ` is an
immersion exactly when `u` is one and `φ` is unramified
(`ContMDiff.forall_injective_mfderiv_comp_finiteHolomorphicMap_iff`).
-/

public section

open ContinuousLinearMap Filter Function Metric Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N']
  {J : SmoothAlmostComplexStructure I N} {u : S → N} {g : N → N'} {x : S}

/-- A leading factorization of the derivative of `u` in charts, composed with the derivative of
the coordinate expression of `g`, is a leading factorization of the derivative of `g ∘ u`. -/
private theorem exists_leadingFactor_comp_left (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hg : ContMDiffAt I I' 1 g (u x)) (hinj : Injective (mfderiv I I' g (u x))) :
    ∃ k : ℕ, ∃ F : ℂ →L[ℝ] E, ∃ G : ℂ → ℂ →L[ℝ] E',
      generalizedTangentSpace I u x = F.range ∧ criticalPointOrder I u x = k ∧
      ContinuousAt G (extChartAt 𝓘(ℝ, ℂ) x x) ∧ G (extChartAt 𝓘(ℝ, ℂ) x x) ≠ 0 ∧
      (∀ c, G (extChartAt 𝓘(ℝ, ℂ) x x) c = mfderiv I I' g (u x) (F c)) ∧
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x (g ∘ u)) =ᶠ[𝓝[≠] extChartAt 𝓘(ℝ, ℂ) x x]
        fun z ↦ G z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x x) ^ k) := by
  obtain ⟨k, r, hr, -, F, hF, hFinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow hu hJu hne x
  set a := extChartAt 𝓘(ℝ, ℂ) x x
  set w := writtenInExtChartAt 𝓘(ℝ, ℂ) I x u
  set Φ := writtenInExtChartAt I I' (u x) g
  have ha := mem_ball_self (x := a) hr
  have hwa : w a = extChartAt I (u x) (u x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hw : ContDiffAt ℝ ∞ w a := hu.contMDiffAt.contDiffAt_writtenInExtChartAt
  have hΦ : ContDiffAt ℝ 1 Φ (w a) := hwa ▸ hg.contDiffAt_writtenInExtChartAt
  have hdg (e : E) : fderiv ℝ Φ (w a) e = mfderiv I I' g (u x) e := by
    rw [hwa]
    exact DFunLike.congr_fun (hg.mdifferentiableAt one_ne_zero).fderiv_writtenInExtChartAt e
  have hGinj : Injective (fderiv ℝ Φ (w a) ∘L F a) := fun c d h ↦ hFinj a ha <| hinj <|
    (hdg _).symm.trans (h.trans (hdg _))
  refine ⟨k, F a, fun z ↦ fderiv ℝ Φ (w z) ∘L F z, ?_,
    criticalPointOrder_eq_of_fderiv_eq_of_ball hr hF.continuousOn hFinj hfac, ?_,
    ne_zero_of_injective hGinj, fun c ↦ hdg (F a c), ?_⟩
  · exact (generalizedTangentSpace_def I u x).trans
      (leadingRange_eq_range_of_fderiv_eq hr hF.continuousOn hFinj hfac)
  · exact ((hΦ.continuousAt_fderiv one_ne_zero).comp hw.continuousAt).clm_comp
      (hF.continuousOn.continuousAt (ball_mem_nhds _ hr))
  · refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
    refine (hu.continuous.continuousAt.writtenInExtChartAt_comp (I' := I)).fderiv.trans ?_
    filter_upwards [ball_mem_nhds a hr, (hw.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      hw.continuousAt.eventually (hΦ.eventually (by simp))] with z hz hwz hΦz
    rw [fderiv_comp z (hΦz.differentiableAt one_ne_zero) (hwz.differentiableAt one_ne_zero),
      hfac z hz, ContinuousLinearMap.comp_assoc]

/-- **The generalized tangent bundle is natural in the target.** For a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface and a map `g`, `C¹` at `u x` with
injective derivative there, the generalized tangent space of `g ∘ u` at `x` is the image under
`dg` of that of `u`. -/
theorem _root_.ContMDiff.generalizedTangentSpace_comp_left (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hg : ContMDiffAt I I' 1 g (u x)) (hinj : Injective (mfderiv I I' g (u x))) :
    generalizedTangentSpace I' (g ∘ u) x =
      (generalizedTangentSpace I u x).map (mfderiv I I' g (u x)).toLinearMap := by
  obtain ⟨k, F, G, hT, -, hG, hG₀, hGF, hfac⟩ :=
    exists_leadingFactor_comp_left hu hJu hne hg hinj
  have h := leadingRange_eq hG hG₀ hfac
  rw [hT]
  refine (generalizedTangentSpace_def I' (g ∘ u) x).trans (h.trans ?_)
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨F c, ⟨c, rfl⟩, (hGF c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, hGF c⟩

/-- **The order of a critical point is natural in the target.** Composing a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface with a map which is `C¹` at `u x` with
injective derivative there does not change the order of `x` as a critical point. -/
theorem _root_.ContMDiff.criticalPointOrder_comp_left (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hg : ContMDiffAt I I' 1 g (u x)) (hinj : Injective (mfderiv I I' g (u x))) :
    criticalPointOrder I' (g ∘ u) x = criticalPointOrder I u x := by
  obtain ⟨k, F, G, -, hk, hG, hG₀, -, hfac⟩ :=
    exists_leadingFactor_comp_left hu hJu hne hg hinj
  rw [hk]
  exact criticalPointOrder_eq_of_fderiv_eq hG hG₀ hfac

open RiemannSurface in
/-- **The total critical order of a multiple cover.** For a nonconstant smooth pseudoholomorphic
curve `u` on a compact connected Riemann surface and a finite holomorphic map `φ` onto its domain,
`Z(d(u ∘ φ)) = R(φ) + deg φ · Z(du)`: the total order of the critical points of `u ∘ φ` is the
ramification degree of `φ` plus `deg φ` times that of `u`. -/
theorem _root_.ContMDiff.totalCriticalPointOrder_comp_finiteHolomorphicMap
    [T2Space S] [CompactSpace S]
    {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T] [T2Space T]
    [CompactSpace T] (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (φ : FiniteHolomorphicMap T S) :
    totalCriticalPointOrder I (u ∘ φ) =
      ramificationDegree φ + degree φ * totalCriticalPointOrder I u := by
  have hZ := finite_support_criticalPointOrder hu hJu hne
  have hsupp : (support fun x ↦ localMultiplicity φ x * criticalPointOrder I u (φ x)).Finite :=
    (hZ.preimage' fun y _ ↦ φ.finite_fiber y).subset fun _ hx ↦ right_ne_zero_of_mul hx
  have hsum := finsum_localMultiplicity_mul_comp (R := ℕ) φ φ.finite_fiber
    (fiberMultiplicitySum_eq_degree φ.holomorphic φ.not_eventuallyConst) hZ
  simp only [Nat.cast_id] at hsum
  rw [totalCriticalPointOrder_def, totalCriticalPointOrder_def, ramificationDegree_def, ← hsum,
    ← finsum_add_distrib φ.finite_support_localMultiplicity_sub_one hsupp]
  exact finsum_congr fun x ↦ criticalPointOrder_comp hu hJu hne (.of_forall fun y ↦ φ.holomorphic y)

open RiemannSurface in
/-- **Immersed multiple covers.** For a nonconstant smooth pseudoholomorphic curve `u` on a compact
connected Riemann surface and a finite holomorphic map `φ` onto its domain, from a connected
surface, the multiple cover `u ∘ φ` is an immersion exactly when `u` is an immersion and `φ` is
unramified: both terms of `Z(d(u ∘ φ)) = R(φ) + deg φ · Z(du)` vanish. -/
theorem _root_.ContMDiff.forall_injective_mfderiv_comp_finiteHolomorphicMap_iff
    [T2Space S] [CompactSpace S]
    {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T] [T2Space T]
    [CompactSpace T] [PreconnectedSpace T] (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (φ : FiniteHolomorphicMap T S) :
    (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) I (u ∘ φ) z)) ↔
      (∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) ∧ ramificationDegree φ = 0 := by
  have hne' : ∃ z₁ z₂, (u ∘ φ) z₁ ≠ (u ∘ φ) z₂ := by
    obtain ⟨x₁, x₂, h⟩ := hne
    obtain ⟨z₁, rfl⟩ := φ.surjective x₁
    obtain ⟨z₂, rfl⟩ := φ.surjective x₂
    exact ⟨z₁, z₂, h⟩
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ := φ.holomorphic.contMDiff_real
  rw [← totalCriticalPointOrder_eq_zero_iff (hu.comp hφ)
      (hJu.comp (isPseudoholomorphic_ofComplexManifold_iff.2 φ.holomorphic)) hne',
    ← totalCriticalPointOrder_eq_zero_iff hu hJu hne,
    hu.totalCriticalPointOrder_comp_finiteHolomorphicMap hJu hne φ, Nat.add_eq_zero_iff,
    mul_eq_zero, or_iff_right (degree_pos φ).ne', and_comm]

end TauCeti
