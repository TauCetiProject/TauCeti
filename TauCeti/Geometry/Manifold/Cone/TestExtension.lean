/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Cone
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import TauCeti.Topology.Algebra.Support

/-!
# Ambient realization of product tests on a cone

An angular function on a compact embedded spherical link extends smoothly to the sphere.
Multiplying its radial extension by a cutoff vanishing near zero gives an ambient test
on the entire Euclidean space with the prescribed product restriction to the cone.
-/

public section

open Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.Cone

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)] {k : ℕ∞}

/-- A regular cone product profile with a compactly supported radial factor vanishing near zero
is the restriction of a compactly supported ambient function of the same regularity. -/
theorem exists_ambientTest_eq_radial_mul_link
    (f : SmoothEmbedding I (𝓡 n) k M (sphere (0 : F) 1))
    (ψ : C^k⟮I, M; ℝ⟯) {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (hac : HasCompactSupport a)
    {ε : ℝ} (hε : 0 < ε) (hzero : EqOn a 0 (Iio ε)) :
    ∃ ζ : F → ℝ, ContDiff ℝ k ζ ∧ HasCompactSupport ζ ∧
      (∀ p : radiusDomain × M, ζ (parametrization (fun x ↦ (f x : F)) p) = a p.1 * ψ p.2) := by
  obtain ⟨b, hb, _⟩ := f.exists_contMDiffMap_extension ψ
    ((isCompact_univ.image f.contMDiff.continuous).isClosed) isOpen_univ (subset_univ _)
  let ζ : F → ℝ := fun x ↦ a ‖x‖ * sphereExtend b x
  have hζ : ContDiff ℝ k ζ := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hnear : ball (0 : F) ε ∈ 𝓝 (0 : F) := ball_mem_nhds _ hε
      filter_upwards [hnear] with y hy
      have hyn : ‖y‖ < ε := by rwa [mem_ball, dist_zero_right] at hy
      simp only [ζ, hzero hyn, Pi.zero_apply, zero_mul]
    · exact (ha.contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
        (contDiffAt_sphereExtend hx b.contMDiff.contMDiffAt)
  obtain ⟨R, hR⟩ := hac.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hζc : HasCompactSupport ζ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx ↦ ?_
    have hnx : ‖x‖ ∉ tsupport a := fun h ↦ hx (by
      have hr := hR h
      simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg x)] using hr)
    simp only [ζ, image_eq_zero_of_notMem_tsupport hnx, zero_mul]
  refine ⟨ζ, hζ, hζc, fun p ↦ ?_⟩
  have hp := coe_radiusDomain_pos p.1
  rw [parametrization_def]
  simp only [ζ, norm_smul, Real.norm_eq_abs, abs_of_pos hp, norm_eq_of_mem_sphere, mul_one,
    sphereExtend_smul_of_pos _ hp, sphereExtend_coe]
  exact congrArg (a p.1 * ·) (hb (mem_univ p.2))

end TauCeti.Manifold.Cone
