/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Distance
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Compact exhaustion of a finite-ended asymptotically Euclidean manifold

Let `φ` be an asymptotically Euclidean end of a Riemannian manifold `M`, parametrized by the
exterior `{x : R < ‖x‖}` of a ball in `ℝⁿ`. Its **end radius** is `‖x‖` at the point `φ x`. This
file shows that the end radius is a proper function on the image of the end, and that on a
finite-ended asymptotically Euclidean manifold whose closed bounded sets are compact (for
instance a complete Riemannian manifold, by `TauCeti.Manifold.properSpace_of_completeSpace`) the
end radii glue to a smooth proper function `ρ ≥ 1` on all of `M`, equal to `‖x‖` at `φ x` far out
on every end. Its sublevel sets `{ρ ≤ s}` form a compact exhaustion of `M`. Such a radius function
is the weight of the weighted Lebesgue and Sobolev spaces on asymptotically Euclidean manifolds,
whose norms are defined by integrals of `|v|ᵖ ρ^(-δ p - n)`.

The facts about a single end are these.

* Compact sets of radii larger than `R` correspond to compact subsets of the end
  (`TauCeti.IsAsymptoticallyEuclideanEnd.isCompact_image_preimage_norm`).
* The part `{R < ‖x‖ ≤ b}` of the end near its inner sphere has bounded image
  (`TauCeti.IsAsymptoticallyEuclideanEnd.isBounded_image_inter_closedBall`). The metric
  coefficients of an end are bounded on that set, so the differential of `φ` stretches vectors by
  a bounded factor there, and the radial segment from `x` to the sphere of radius `b` has bounded
  Riemannian length.
* For an end of positive order and `R < a`, the image of `{a ≤ ‖x‖}` is closed in `M`
  (`TauCeti.IsAsymptoticallyEuclideanEnd.isClosed_image_setOf_le_norm`): near any point of `M`
  only a bounded part of the end appears, since the end goes off to infinity in `M`
  (`TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_cobounded`).

Compactness of closed bounded sets cannot be dropped from the finite-ended statements: the exterior
`{x ∈ ℝⁿ : 1 < ‖x‖}` with the Euclidean metric is finite-ended, with the identity as its only end
and empty remainder, but its subsets `{1 < ‖x‖ ≤ s}` are not compact.

## Main results

* `TauCeti.IsAsymptoticallyEuclideanEnd.isCompact_image_preimage_norm`: the end radius is proper
  on the image of the end.
* `TauCeti.IsAsymptoticallyEuclideanEnd.exists_norm_mfderiv_le`: the differential of an end is
  bounded on `{R < ‖x‖ ≤ b}`.
* `TauCeti.IsAsymptoticallyEuclideanEnd.isBounded_image_inter_closedBall`: the image of
  `{R < ‖x‖ ≤ b}` is bounded.
* `TauCeti.IsAsymptoticallyEuclideanEnd.isClosed_image_setOf_le_norm`: for positive order and
  `R < a`, the image of `{a ≤ ‖x‖}` is closed.
* `TauCeti.IsAsymptoticallyEuclideanEnd.contMDiff_indicator_comp_symm`: a smooth function on the
  exterior that vanishes near the inner sphere, read on the end and extended by zero, is smooth on
  `M`.
* `TauCeti.IsFiniteEndedAsymptoticallyEuclidean.isCompact_compl_iUnion_image_of_le`: removing
  the images of the exteriors of larger balls from the ends leaves a compact set.
* `TauCeti.IsFiniteEndedAsymptoticallyEuclidean.exists_contMDiff_isProperMap_radius`: a smooth
  proper function `ρ ≥ 1` on `M` with `ρ (φ e x) = ‖x‖` for all large `‖x‖` and every end `e`.

## References

* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9 (the
  weighted spaces on an asymptotically flat manifold, defined through such a radius function).
* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §1.
-/

public section

open Bornology Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

/-- A smooth function on a real inner product space that vanishes on the ball of radius `b ≥ 1`,
is nonnegative, and equals `‖x‖ - 1` outside the ball of radius `b + 1`: take
`smoothTransition (‖x‖ - b) (‖x‖ - 1)`, which vanishes on the ball of radius `b`, away from
which the norm is smooth. -/
private theorem exists_contDiff_eq_norm_sub_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {b : ℝ} (hb : 1 ≤ b) :
    ∃ G : F → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 ≤ G x) ∧ (∀ x, ‖x‖ ≤ b → G x = 0) ∧
      ∀ x, b + 1 ≤ ‖x‖ → G x = ‖x‖ - 1 := by
  have hG0 (x : F) (hx : ‖x‖ ≤ b) : Real.smoothTransition (‖x‖ - b) * (‖x‖ - 1) = 0 := by
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), zero_mul]
  refine ⟨fun x ↦ Real.smoothTransition (‖x‖ - b) * (‖x‖ - 1), ?_, fun x ↦ ?_, hG0,
    fun x hx ↦ by
      beta_reduce
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]⟩
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    rcases lt_or_ge ‖x‖ b with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_of_mem
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))
          fun y hy ↦ hG0 y (mem_ball_zero_iff.1 hy).le)
    · have hx0 : x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (hb.trans hx))
      exact (Real.smoothTransition.contDiffAt.comp x
        ((contDiffAt_norm ℝ hx0).sub contDiffAt_const)).mul
          ((contDiffAt_norm ℝ hx0).sub contDiffAt_const)
  · rcases le_total ‖x‖ b with hx | hx
    · exact (hG0 x hx).ge
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)

namespace IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {t R : ℝ}

/-! ### A single end -/

section Topological

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **The end radius is proper.** For a compact set `C` of radii larger than `R`, the points `φ x`
of an end with `‖x‖ ∈ C` form a compact subset of `M`. -/
theorem isCompact_image_preimage_norm (h : IsAsymptoticallyEuclideanEnd I t R φ) {C : Set ℝ}
    (hC : IsCompact C) (hCR : C ⊆ Ioi R) : IsCompact (φ '' (norm ⁻¹' C)) := by
  obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall 0
  have hK : IsCompact (norm ⁻¹' C : Set (EuclideanSpace ℝ (Fin n))) :=
    isCompact_of_isClosed_isBounded (hC.isClosed.preimage continuous_norm)
      ((isBounded_closedBall (x := 0) (r := B)).subset fun x hx ↦ by
        simpa using (Real.le_norm_self _).trans (mem_closedBall_zero_iff.1 (hB hx)))
  exact hK.image_of_continuousOn (h.contMDiffOn.continuousOn.mono fun x hx ↦ by
    simpa using hCR hx)

/-- **The differential of an end is bounded near its inner sphere.** On the bounded part
`{z : R < ‖z‖ ≤ b}` of the exterior, the differential of an end stretches vectors by at most a
constant factor: the metric coefficients differ from `δ_ij` by `O(‖z‖ ^ (-t))`, which is bounded
there whatever the sign of `t`. -/
theorem exists_norm_mfderiv_le (h : IsAsymptoticallyEuclideanEnd I t R φ) (b : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ∩ closedBall 0 b,
      ∀ v : EuclideanSpace ℝ (Fin n),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z v‖ ≤ L * ‖v‖ := by
  obtain ⟨C, hC⟩ := h.exists_abs_norm_mfderiv_sub_norm_le
  refine ⟨1 + |C| * (R ^ (-t) + |b| ^ (-t)), add_nonneg zero_le_one (mul_nonneg (abs_nonneg C)
    (add_nonneg (Real.rpow_nonneg h.radius_pos.le _) (Real.rpow_nonneg (abs_nonneg b) _))),
    fun z ⟨hzR, hzb⟩ v ↦ ?_⟩
  have hzR' : R < ‖z‖ := by simpa using hzR
  have hzb' : ‖z‖ ≤ |b| := (mem_closedBall_zero_iff.1 hzb).trans (le_abs_self b)
  -- On `R < ‖z‖ ≤ |b|` the decay factor `‖z‖ ^ (-t)` is at most `R ^ (-t) + |b| ^ (-t)`.
  have hpow : ‖z‖ ^ (-t) ≤ R ^ (-t) + |b| ^ (-t) := by
    rcases le_total (-t) 0 with ht | ht
    · linarith [Real.rpow_le_rpow_of_nonpos h.radius_pos hzR'.le ht,
        Real.rpow_nonneg (abs_nonneg b) (-t)]
    · linarith [Real.rpow_le_rpow (norm_nonneg z) hzb' ht, Real.rpow_nonneg h.radius_pos.le (-t)]
  have hCz : C * ‖z‖ ^ (-t) ≤ |C| * (R ^ (-t) + |b| ^ (-t)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (norm_nonneg z) _)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
  have hv := (le_abs_self _).trans (hC z hzR v)
  have hv' := mul_le_mul_of_nonneg_right hCz (norm_nonneg v)
  linarith

end Topological

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {φ : EuclideanSpace ℝ (Fin n) → M}

/-- The radial segment from a point `x` of an end with `R < ‖x‖ ≤ b` to the sphere of radius `b`
has length at most `L b`, where `L` bounds the differential of the end on `{R < ‖z‖ ≤ b}`. -/
private theorem dist_smul_le (h : IsAsymptoticallyEuclideanEnd I t R φ) {b L : ℝ} (hL : 0 ≤ L)
    (hdφ : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ∩ closedBall 0 b,
      ∀ v : EuclideanSpace ℝ (Fin n), ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ z v‖ ≤ L * ‖v‖)
    {x : EuclideanSpace ℝ (Fin n)} (hxR : R < ‖x‖) (hxb : ‖x‖ ≤ b) :
    ‖(b / ‖x‖) • x‖ = b ∧ dist (φ x) (φ ((b / ‖x‖) • x)) ≤ L * b := by
  have hx0 : 0 < ‖x‖ := h.radius_pos.trans hxR
  have hb0 : 0 < b := hx0.trans_le hxb
  set c := b / ‖x‖
  have hc : 1 ≤ c := (one_le_div hx0).2 hxb
  have hcx : c * ‖x‖ = b := div_mul_cancel₀ b hx0.ne'
  have hnorm : ‖c • x - x‖ ≤ b := by
    rw [show c • x - x = (c - 1) • x by module, norm_smul, Real.norm_of_nonneg (by linarith),
      sub_mul, hcx]
    linarith
  refine ⟨by rw [norm_smul, Real.norm_of_nonneg (by linarith), hcx], ?_⟩
  -- The segment from `x` to `c • x` consists of the points `(1 + θ (c - 1)) • x`, `θ ∈ [0, 1]`.
  have hseg {z} (hz : z ∈ segment ℝ x (c • x)) :
      z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ∩ closedBall 0 b := by
    rw [segment_eq_image'] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    have h0 : 0 ≤ θ * (c - 1) := mul_nonneg hθ0 (by linarith)
    have h1 : θ * (c - 1) ≤ c - 1 := mul_le_of_le_one_left (by linarith) hθ1
    have hz : ‖x + θ • (c • x - x)‖ = (1 + θ * (c - 1)) * ‖x‖ := by
      rw [show x + θ • (c • x - x) = (1 + θ * (c - 1)) • x by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    simp only [mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff, not_le, hz]
    constructor <;> nlinarith
  rw [dist_edist, ← ENNReal.toReal_ofReal (mul_nonneg hL hb0.le)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I) (fun z hz ↦ ?_)
      fun z hz ↦ (hdφ z (hseg hz) _).trans (mul_le_mul_of_nonneg_left hnorm hL))
  exact (h.contMDiffOn.contMDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds
    (hseg hz).1)).of_le (by simp)

/-- **The part of an end near its inner sphere is bounded.** For every `b`, the image of
`{x : R < ‖x‖ ≤ b}` under an end is a bounded subset of `M`: each of its points is joined to the
image of the sphere of radius `b` by the image of a radial segment of bounded length. -/
theorem isBounded_image_inter_closedBall (h : IsAsymptoticallyEuclideanEnd I t R φ) (b : ℝ) :
    IsBounded (φ '' ((closedBall 0 R)ᶜ ∩ closedBall 0 b)) := by
  rcases le_or_gt b R with hbR | hRb
  · convert isBounded_empty
    refine image_eq_empty.2 (eq_empty_of_forall_notMem fun x ⟨hxR, hxb⟩ ↦ ?_)
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hxR hxb
    linarith
  obtain ⟨L, hL, hdφ⟩ := h.exists_norm_mfderiv_le b
  -- The image of the sphere of radius `b` is compact, hence of bounded diameter `D`.
  obtain ⟨D, hD⟩ := isBounded_iff.1 ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) b
    ).image_of_continuousOn (h.contMDiffOn.continuousOn.mono fun y hy ↦ by
      simpa [mem_sphere_zero_iff_norm.1 hy] using hRb)).isBounded
  have key (x) (hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ∩ closedBall 0 b) :
      ∃ x' ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) b, dist (φ x) (φ x') ≤ L * b := by
    obtain ⟨hn, hd⟩ := h.dist_smul_le hL hdφ (by simpa using hx.1) (by simpa using hx.2)
    exact ⟨_, mem_sphere_zero_iff_norm.2 hn, hd⟩
  refine isBounded_iff.2 ⟨L * b + D + L * b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨x', hx', hxx'⟩ := key x hx
  obtain ⟨y', hy', hyy'⟩ := key y hy
  have := hD (mem_image_of_mem φ hx') (mem_image_of_mem φ hy')
  linarith [dist_triangle4 (φ x) (φ x') (φ y') (φ y), dist_comm (φ y') (φ y)]

/-- **Closedness of the outer parts of an end.** For an end of positive order and `R < a`, the
image of `{x : a ≤ ‖x‖}` is closed in `M`. Near a point `p` of `M` only the image of a bounded part
of the end appears, since the end goes off to infinity in `M`, and the image of a compact annulus
is compact. -/
theorem isClosed_image_setOf_le_norm [IsManifold I ∞ M] (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) {a : ℝ} (ha : R < a) : IsClosed (φ '' {x | a ≤ ‖x‖}) := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨r, -, hr⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1
      ((h.tendsto_cobounded ht).eventually (isBounded_def.1 (isBounded_ball (x := p) (r := 1))))
  have hT : IsCompact (φ '' (closedBall 0 r ∩ {x | a ≤ ‖x‖})) :=
    ((isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const continuous_norm)
      ).image_of_continuousOn (h.contMDiffOn.continuousOn.mono fun x hx ↦ by
        simpa using ha.trans_le hx.2)
  have hsub : ball p 1 ∩ φ '' {x | a ≤ ‖x‖} ⊆ φ '' (closedBall 0 r ∩ {x | a ≤ ‖x‖}) := by
    rintro _ ⟨hq, x, hx, rfl⟩
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    by_contra hxr
    exact (by simpa using hr hxr : φ x ∉ ball p 1) hq
  exact image_mono inter_subset_right
    (closure_minimal hsub hT.isClosed (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hp⟩))

/-- **Extension by zero from far out on an end.** Let `G` be smooth on the exterior of the ball of
an end of positive order and vanish on the annulus `R < ‖x‖ < b`. Then the function on `M` equal to
`G x` at `φ x` on the image of the end, and to `0` off it, is smooth. Its support lies in the image
of `{b ≤ ‖x‖}`, which is closed in `M`. -/
theorem contMDiff_indicator_comp_symm [IsManifold I ∞ M]
    (h : IsAsymptoticallyEuclideanEnd I t R φ) (ht : 0 < t) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : EuclideanSpace ℝ (Fin n) → F} (hG : ContDiffOn ℝ ∞ G (closedBall 0 R)ᶜ)
    {b : ℝ} (hb : R < b) (hG0 : EqOn G 0 (ball 0 b \ closedBall 0 R)) :
    ContMDiff I 𝓘(ℝ, F) ∞
      ((φ '' (closedBall 0 R)ᶜ).indicator (G ∘ h.toPartialDiffeomorph.symm)) := by
  set U := φ '' (closedBall 0 R)ᶜ
  set S := φ '' {x | b ≤ ‖x‖}
  intro p
  by_cases hp : p ∈ S
  · -- Near a point of `S` the function is `G ∘ φ⁻¹`, since `S` lies in the open image of the end.
    obtain ⟨x, hx, rfl⟩ := hp
    have hxR : x ∈ (closedBall 0 R)ᶜ := by simpa using hb.trans_le hx
    have hUp : U ∈ 𝓝 (φ x) := h.isOpen_image.mem_nhds (mem_image_of_mem φ hxR)
    have hψ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ h.toPartialDiffeomorph.symm (φ x) :=
      h.toPartialDiffeomorph.symm.contMDiffOn.contMDiffAt (by
        rwa [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source,
          toPartialDiffeomorph_target])
    have hGx : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F) ∞ G
        (h.toPartialDiffeomorph.symm (φ x)) := by
      rw [h.toPartialDiffeomorph_symm_apply_apply hxR]
      exact (hG.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hxR)).contMDiffAt
    exact (hGx.comp (φ x) hψ).congr_of_eventuallyEq
      (eventuallyEq_of_mem hUp fun q hq ↦ indicator_of_mem hq _)
  · -- Off the closed set `S` the function vanishes.
    refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (eventuallyEq_of_mem
      ((h.isClosed_image_setOf_le_norm ht hb).isOpen_compl.mem_nhds hp) fun q hq ↦ ?_)
    by_cases hqU : q ∈ U
    · obtain ⟨x, hx, rfl⟩ := hqU
      rw [indicator_of_mem (mem_image_of_mem φ hx), Function.comp_apply,
        h.toPartialDiffeomorph_symm_apply_apply hx]
      exact hG0 ⟨mem_ball_zero_iff.2 (lt_of_not_ge fun hbx ↦ hq ⟨x, hbx, rfl⟩), hx⟩
    · exact indicator_of_notMem hqU _

end Metric

end IsAsymptoticallyEuclideanEnd

/-! ### Finite-ended manifolds -/

namespace IsFiniteEndedAsymptoticallyEuclidean

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] [ProperSpace M]
  {ι : Type*} {t : ℝ} {R : ι → ℝ} {φ : ι → EuclideanSpace ℝ (Fin n) → M}

/-- **Compact remainders.** On a finite-ended asymptotically Euclidean manifold whose closed bounded
sets are compact, removing from each end `e` the image of the exterior of a ball of radius
`a e ≥ R e` leaves a compact set. For `a = R` this is the compactness of the remainder in the
definition; in general the remainder grows by the images of the bounded sets
`{R e < ‖x‖ ≤ a e}`. -/
theorem isCompact_compl_iUnion_image_of_le (h : IsFiniteEndedAsymptoticallyEuclidean I t R φ)
    {a : ι → ℝ} (ha : ∀ e, R e ≤ a e) : IsCompact (⋃ e, φ e '' (closedBall 0 (a e))ᶜ)ᶜ := by
  have := h.finite
  refine isCompact_of_isClosed_isBounded (isOpen_iUnion fun e ↦
    (h.isAsymptoticallyEuclideanEnd e).isOpen_image_of_subset isClosed_closedBall.isOpen_compl
      (compl_subset_compl.2 (closedBall_subset_closedBall (ha e)))).isClosed_compl ?_
  refine (h.isCompact_compl_iUnion.isBounded.union (isBounded_iUnion.2 fun e ↦
    (h.isAsymptoticallyEuclideanEnd e).isBounded_image_inter_closedBall (a e))).subset ?_
  intro p hp
  by_cases hK : p ∈ (⋃ e, φ e '' (closedBall 0 (R e))ᶜ)ᶜ
  · exact Or.inl hK
  obtain ⟨e, x, hx, rfl⟩ := mem_iUnion.1 (not_not.1 hK)
  refine Or.inr (mem_iUnion.2 ⟨e, x, ⟨hx, ?_⟩, rfl⟩)
  by_contra hxa
  exact hp (mem_iUnion.2 ⟨e, x, hxa, rfl⟩)

/-- **A smooth proper radius function.** A finite-ended asymptotically Euclidean manifold of
positive order whose closed bounded sets are compact carries a smooth proper function `ρ ≥ 1`
which, beyond some radius `a`, is the end radius on every end: `ρ (φ e x) = ‖x‖` whenever
`a < ‖x‖`. Its sublevel sets `{ρ ≤ s}` are compact and exhaust `M`.

Away from the ends `ρ = 1`, and on the end `e` it is `1 + χ(‖x‖) (‖x‖ - 1)` at `φ e x` for a
smooth cutoff `χ` vanishing near the inner sphere of every end and equal to `1` far out. -/
theorem exists_contMDiff_isProperMap_radius (h : IsFiniteEndedAsymptoticallyEuclidean I t R φ)
    (ht : 0 < t) :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ ∧ IsProperMap ρ ∧ (∀ p, 1 ≤ ρ p) ∧
      ∃ a, ∀ e x, a < ‖x‖ → ρ (φ e x) = ‖x‖ := by
  classical
  have := h.finite
  have := Fintype.ofFinite ι
  have hend := h.isAsymptoticallyEuclideanEnd
  obtain ⟨A, hA⟩ := Finite.exists_le R
  -- The cutoff starts at radius `b`, beyond the inner sphere of every end.
  set b := max A 1 + 1
  have hRb (e : ι) : R e < b := by linarith [hA e, le_max_left A 1]
  obtain ⟨G, hG, hGnn, hG0, hG1⟩ :=
    exists_contDiff_eq_norm_sub_one (F := EuclideanSpace ℝ (Fin n)) (b := b)
      (by linarith [le_max_right A 1])
  -- On each end, `f e` is `G` read through the inverse of the end, and `0` off the end.
  set f : ι → M → ℝ := fun e ↦
    (φ e '' (closedBall 0 (R e))ᶜ).indicator (G ∘ (hend e).toPartialDiffeomorph.symm)
  have hf (e : ι) : ContMDiff I 𝓘(ℝ) ∞ (f e) :=
    (hend e).contMDiff_indicator_comp_symm ht hG.contDiffOn (hRb e)
      fun x hx ↦ hG0 x (mem_ball_zero_iff.1 hx.1).le
  have hf_apply (e e' : ι) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall 0 (R e))ᶜ) :
      f e' (φ e x) = if e' = e then G x else 0 := by
    split_ifs with hee'
    · subst hee'
      simp only [f]
      rw [indicator_of_mem (mem_image_of_mem _ hx), Function.comp_apply,
        (hend e').toPartialDiffeomorph_symm_apply_apply hx]
    · exact indicator_of_notMem (fun hmem ↦ (h.pairwise_disjoint hee').ne_of_mem hmem
        (mem_image_of_mem _ hx) rfl) _
  set ρ : M → ℝ := fun p ↦ 1 + ∑ e, f e p
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := contMDiff_const.add (contMDiff_finsetSum fun e _ ↦ hf e)
  have hρφ (e : ι) {x : EuclideanSpace ℝ (Fin n)} (hx : b + 1 < ‖x‖) : ρ (φ e x) = ‖x‖ := by
    simp only [ρ, hf_apply e _ (by simpa using (hRb e).trans (by linarith : b < ‖x‖) :
      x ∈ (closedBall 0 (R e))ᶜ), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hG1 x hx.le]
    ring
  refine ⟨ρ, hρ, isProperMap_iff_isCompact_preimage.2 ⟨hρ.continuous, fun K hK ↦ ?_⟩,
    fun p ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦
      indicator_nonneg (fun q _ ↦ hGnn _) p), b + 1, fun e x hx ↦ hρφ e hx⟩
  -- A compact set of values lies below some `s`, and `ρ > s` far out on every end.
  obtain ⟨s, hs⟩ := hK.bddAbove
  refine (h.isCompact_compl_iUnion_image_of_le (a := fun _ ↦ max s (b + 1))
    fun e ↦ (hRb e).le.trans (by linarith [le_max_right s (b + 1)])).of_isClosed_subset
      (hK.isClosed.preimage hρ.continuous) fun p hp hpe ↦ ?_
  obtain ⟨e, x, hx, rfl⟩ := mem_iUnion.1 hpe
  have hx' : max s (b + 1) < ‖x‖ := by simpa using hx
  have := hs hp
  rw [hρφ e ((le_max_right s _).trans_lt hx')] at this
  linarith [le_max_left s (b + 1)]

end IsFiniteEndedAsymptoticallyEuclidean

end TauCeti
