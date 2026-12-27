/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.CanonicalVariation

/-!
# Shrinking totally geodesic fibres of positive scalar curvature

A Riemannian submersion with compact total space and totally geodesic fibres of positive
scalar curvature acquires positive scalar curvature by shrinking the fibres. The base
curvature can have either sign. Local isometric parametrizations suffice, so that even
the metric modelling a fibre may vary from point to point.

The key is that `c Scal(g_c)` extends continuously to `c = 0`, with value the scalar curvature
of the fibre. The metric itself degenerates in the vertical directions at that scale.
The extension is obtained by eliminating the fibre term between the scalar-curvature
identities at scales `1` and `c`.
-/

public section

open Bundle ContMDiffRiemannianMetric Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)
  [T2Space M] [T2Space N] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P] [T2Space P]

/-- **Shrinking totally geodesic fibres gives positive scalar curvature.** Suppose that
through each point there is a local isometric parametrization `j` of the fibre by a metric
of positive scalar curvature at the parametrizing point, with differential spanning the
vertical space there. On a compact total space, every sufficiently small positive vertical
metric factor gives positive scalar curvature everywhere. -/
theorem exists_pos_hasPositiveScalarCurvature_canonicalVariation
    (hT : ∀ x, h.oneillT x = 0)
    (hP : ∀ x : M, ∃ (z : P) (j : P → M) (U : Set P)
      (gP : ContMDiffRiemannianMetric I' ∞ E' (fun y : P ↦ TangentSpace I' y)),
      j z = x ∧ IsOpen U ∧ z ∈ U ∧ ContMDiffOn I' I 3 j U ∧
      (∀ y ∈ U, ∀ v w : TangentSpace I' y,
        gP.inner y v w = ⟪mfderiv I' I j y v, mfderiv I' I j y w⟫_ℝ) ∧
      (∀ᶠ w in 𝓝 z, f (j w) = f (j z)) ∧
      (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range ∧ 0 < gP.scalarCurvature z) :
    ∃ ε > 0, ∀ (c : ℝ) (hc : 0 < c), c < ε →
      (h.canonicalVariation hc).HasPositiveScalarCurvature := by
  let B := (CovariantDerivative.leviCivitaConnection J N).scalarCurvature ∘ f
  let S := (h.canonicalVariation one_pos).scalarCurvature
  let R (c : ℝ) (x : M) := S x + (c - 1) * B x + (1 - c ^ 2) * h.oneillANormSq x
  have hB : Continuous B :=
    ((CovariantDerivative.leviCivitaConnection J N).contMDiff_scalarCurvature
      (n := ⊤)).continuous.comp h.isSubmersion.contMDiff.continuous
  have hS : Continuous S := continuous_scalarCurvature _
  have hR : Continuous (fun p : ℝ × M ↦ R p.1 p.2) := by
    have hA := h.continuous_oneillANormSq
    unfold R
    fun_prop
  have hlim (x : M) : 0 < R 0 x ∧ ∀ (c : ℝ) (hc : 0 < c),
      R c x = c * (h.canonicalVariation hc).scalarCurvature x := by
    obtain ⟨z, j, U, gP, rfl, hU, hz, hj, hg, hfj, hk, hpos⟩ := hP x
    have he (c : ℝ) (hc : 0 < c) :=
      h.scalarCurvature_canonicalVariation hc hU hz hj hg hfj hk (.of_forall hT)
    dsimp only [R, S, B, Function.comp_apply]
    rw [he 1 one_pos]
    constructor
    · simp only [inv_one, zero_pow (by decide : 2 ≠ 0)]
      linarith
    · intro c hc
      rw [he c hc]
      field_simp
      ring
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M), 0 < R c x :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      (hR.continuousAt (x := (0, x))).eventually (lt_mem_nhds (hlim x).1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨ε, hε, fun c hc hce ↦ (hasPositiveScalarCurvature_iff _).2 fun x ↦ ?_⟩
  have hmem : c ∈ Metric.ball (0 : ℝ) ε := by simpa [Real.dist_eq, abs_of_pos hc] using hce
  have hpos : 0 < R c x := hball hmem x (mem_univ _)
  rw [(hlim x).2 c hc] at hpos
  exact pos_of_mul_pos_right hpos hc.le

end TauCeti.IsRiemannianSubmersion
