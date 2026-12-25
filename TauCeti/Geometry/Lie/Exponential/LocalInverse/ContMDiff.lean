/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# Smoothness of the local logarithm and the local group law near the identity

The local logarithm `mulInvariantLog` of a finite-dimensional real Lie group is smooth at the
identity (`contMDiffAt_mulInvariantLog_one`). This file upgrades that to smoothness at every point
of a neighbourhood of the identity, and applies it to the local group law
`x ∗ y = log (exp x * exp y)` in exponential coordinates on the model space
(`TauCeti.mulInvariantLocalMul`): on an open neighbourhood of the origin of `E × E` it is smooth,
has surjective derivative, and exponentiates to the product of the exponentials.

The exponential is a smooth local diffeomorphism at zero
(`isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero`); its local inverse is smooth on an open
neighbourhood of the identity, and it agrees with the logarithm near the identity because the
logarithm inverts the exponential near zero. The derivative of the local group law is surjective
near the origin because `0 ∗ y = y` for `y` near `0`, so its partial derivative in the second
variable is the identity at the origin.

## Main definitions

* `TauCeti.mulInvariantLocalMul I G`: the local group law `(x, y) ↦ log (exp x * exp y)` in
  exponential coordinates on the model space.

## Main results

* `eventually_contMDiffAt_mulInvariantLog`: the local logarithm is smooth at every point of a
  neighbourhood of the identity.
* `TauCeti.exists_isOpen_mulInvariantLocalMul`: on an open neighbourhood of the origin the local
  group law is smooth, has surjective derivative, and exponentiates to the product of the
  exponentials.
-/

public section

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The tangent-valued local logarithm is smooth at every point of a neighbourhood of the
identity. -/
theorem eventually_contMDiffAt_mulInvariantLog :
    ∀ᶠ g in 𝓝 (1 : G), ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) g := by
  set hd := isLocalDiffeomorphAt_mulInvariantExp_modelSpace_zero (I := I) (G := G)
  have h1 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  have hsrc : hd.localInverse.source ∈ 𝓝 (1 : G) :=
    h1 ▸ hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source
  have ht : Tendsto hd.localInverse (𝓝 1) (𝓝 0) := by
    have h := hd.continuousAt_localInverse.tendsto
    rwa [hd.localInverse_left_inv hd.localInverse_mem_target, h1] at h
  -- Near the identity the logarithm agrees with the smooth local inverse of the exponential.
  have hloc : (fun g : G ↦ (show E from mulInvariantLog (I := I) (G := G) g)) =ᶠ[𝓝 1]
      hd.localInverse := by
    filter_upwards [ht.eventually (eventually_mulInvariantLog_exp (I := I) (G := G)), hsrc]
      with g hg hgs
    rwa [show mulInvariantExp (I := I) (G := G) (hd.localInverse g) = g from
      hd.localInverse_right_inv hgs] at hg
  filter_upwards [hloc.eventuallyEq_nhds, hsrc] with g hg hgs
  exact (hd.contMDiffOn_localInverse.contMDiffAt
    (hd.localInverse_open_source.mem_nhds hgs)).congr_of_eventuallyEq hg

namespace TauCeti

variable (I G) in
/-- The **local group law** `x ∗ y = log (exp x * exp y)` of `G` in exponential coordinates on the
model space `E`, with `log` the local logarithm `mulInvariantLog`. Its values carry meaning only
near the origin, where the logarithm inverts the exponential
(`TauCeti.exists_isOpen_mulInvariantLocalMul`). -/
def mulInvariantLocalMul (p : E × E) : E :=
  mulInvariantLog (I := I) (G := G)
    (mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2)

/-- Unfolding the local group law. -/
theorem mulInvariantLocalMul_def (p : E × E) :
    mulInvariantLocalMul I G p =
      mulInvariantLog (I := I) (G := G)
        (mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2) :=
  (rfl)

/-- Near the origin the local group law is smooth, has surjective derivative, and exponentiates to
the product of the exponentials. -/
theorem exists_isOpen_mulInvariantLocalMul :
    ∃ Ω : Set (E × E), IsOpen Ω ∧ ((0 : E), (0 : E)) ∈ Ω ∧
      ContDiffOn ℝ ∞ (mulInvariantLocalMul I G) Ω ∧
      (∀ p ∈ Ω, Function.Surjective (fderiv ℝ (mulInvariantLocalMul I G) p)) ∧
      ∀ p ∈ Ω, mulInvariantExp (I := I) (G := G) (mulInvariantLocalMul I G p : E) =
        mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2 := by
  set m : E × E → G := fun p ↦ mulInvariantExp (I := I) (G := G) p.1 *
    mulInvariantExp (I := I) (G := G) p.2
  have hexp := contMDiff_mulInvariantExp (I := I) (G := G)
  have hexp0 : mulInvariantExp (I := I) (G := G) (0 : E) = 1 := mulInvariantExp_zero
  have hm : ContMDiff 𝓘(ℝ, E × E) I ∞ m :=
    (hexp.comp contDiff_fst.contMDiff).mul (hexp.comp contDiff_snd.contMDiff)
  obtain ⟨N, hN, hNopen, h1N⟩ := eventually_nhds_iff.1
    ((eventually_contMDiffAt_mulInvariantLog (I := I) (G := G)).and
      (eventually_mulInvariantExp_log (I := I) (G := G)))
  set S := m ⁻¹' N
  have hSopen : IsOpen S := hNopen.preimage hm.continuous
  have h0S : ((0 : E), (0 : E)) ∈ S := by
    simpa [S, m, hexp0] using h1N
  have hsmooth : ContDiffOn ℝ ∞ (mulInvariantLocalMul I G) S := fun p hp ↦
    (contMDiffAt_iff_contDiffAt.1 ((hN _ hp).1.comp p hm.contMDiffAt)).contDiffWithinAt
  -- The partial derivative in the second variable is the identity at the origin, since
  -- `0 ∗ y = y` near `0`, so it stays invertible near the origin.
  set D : E × E → E →L[ℝ] E := fun p ↦
    (fderiv ℝ (mulInvariantLocalMul I G) p).comp (ContinuousLinearMap.inr ℝ E E)
  have hD : ContinuousOn D S :=
    (hsmooth.continuousOn_fderiv_of_isOpen hSopen (by simp)).clm_comp continuousOn_const
  have hD0 : D (0, 0) = ContinuousLinearMap.id ℝ E := by
    have hslice : (fun y : E ↦ mulInvariantLocalMul I G (0, y)) =ᶠ[𝓝 0] id := by
      filter_upwards [eventually_mulInvariantLog_exp (I := I) (G := G)] with y hy
      simp only [mulInvariantLocalMul_def, hexp0, one_mul]
      exact hy
    have hdiff : DifferentiableAt ℝ (mulInvariantLocalMul I G) ((0 : E), (0 : E)) :=
      (hsmooth.contDiffAt (hSopen.mem_nhds h0S)).differentiableAt (by simp)
    dsimp only [D]
    rw [← TauCeti.fderiv_slice_right hdiff, hslice.fderiv_eq, fderiv_id]
  refine ⟨S ∩ D ⁻¹' {A | IsUnit A}, hD.isOpen_inter_preimage hSopen Units.isOpen,
    ⟨h0S, ?_⟩, hsmooth.mono inter_subset_left, fun p hp z ↦ ?_, fun p hp ↦ (hN _ hp.1).2⟩
  · rw [mem_preimage, hD0]
    exact (ContinuousLinearEquiv.toUnit (ContinuousLinearEquiv.refl ℝ E)).isUnit
  · obtain ⟨u, hu⟩ := hp.2
    refine ⟨(0, (↑u⁻¹ : E →L[ℝ] E) z), ?_⟩
    have h : D p ((↑u⁻¹ : E →L[ℝ] E) z) = z := by
      rw [← hu]
      exact congrArg (fun f : E →L[ℝ] E ↦ f z) u.mul_inv
    simpa [D] using h

end TauCeti
