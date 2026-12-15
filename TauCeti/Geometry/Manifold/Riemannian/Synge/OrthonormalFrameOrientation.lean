/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Orientation of a continuous orthonormal frame

A continuous family of orthonormal tangent frames along a curve has locally constant orientation
with respect to a fixed manifold orientation. The proof evaluates the Riemannian volume form on
the frame, which is continuous and takes values `±1`; it cannot change sign without vanishing.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A continuous family of orthonormal tangent frames along a curve has the same orientation at
every parameter as it has at `0`. -/
theorem orientation_eq_of_continuous_orthonormalBasis {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) {γ : ℝ → M}
    (e : ∀ t, OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ t)))
    (hγ : Continuous γ)
    (he : ∀ i, Continuous fun t ↦ (⟨γ t, e t i⟩ : TangentBundle I M))
    (h0 : (e 0).toBasis.orientation = o.orientationAt (γ 0)) (t : ℝ) :
    (e t).toBasis.orientation = o.orientationAt (γ t) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let f : ℝ → ℝ := fun s ↦ TauCeti.riemannianVolumeForm o (γ s) (e s)
  have hfcont : Continuous f := by
    have hφ0 : TauCeti.IsSmoothForm I 0 (TauCeti.riemannianVolumeForm o) := by
      simpa using TauCeti.isSmoothForm_riemannianVolumeForm (n := 0) o
    exact hφ0.continuous_apply hγ he
  have hf0 : f 0 = 1 := by
    simpa [f] using TauCeti.riemannianVolumeForm_apply_orthonormal o (γ 0) (e 0) h0
  have hf_ne_zero : ∀ s, f s ≠ 0 := by
    intro s
    have habs : |f s| = 1 := by
      simpa [f] using TauCeti.abs_riemannianVolumeForm_apply_orthonormal o (γ s) (e s)
    intro hs
    rw [hs, abs_zero] at habs
    norm_num at habs
  by_contra hne
  have hft_neg : f t = -1 := by
    simpa [f] using
      TauCeti.riemannianVolumeForm_apply_orthonormal_of_opposite o (γ t) (e t) hne
  have hzero_mem : (0 : ℝ) ∈ Icc (f t) (f 0) := by
    rw [hft_neg, hf0]
    norm_num
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hfcont hzero_mem
  exact hf_ne_zero s hs

/-- The linear isometry sending one orthonormal basis to another has positive determinant when
the two bases have the same orientation. -/
theorem det_pos_of_orthonormalBasis_orientation_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b0 b1 : OrthonormalBasis ι ℝ V)
    (h : b1.toBasis.orientation = b0.toBasis.orientation) :
    0 < LinearMap.det
      (((b0.equiv b1 (Equiv.refl ι)).toLinearEquiv : V →ₗ[ℝ] V)) := by
  let H : V ≃ₗᵢ[ℝ] V := b0.equiv b1 (Equiv.refl ι)
  have hmap : b0.toBasis.map H.toLinearEquiv = b1.toBasis := by
    ext i
    simp [H]
  have horient : (b0.toBasis.map H.toLinearEquiv).orientation = b0.toBasis.orientation := by
    rw [hmap]
    exact h
  exact (Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos b0.toBasis H.toLinearEquiv).mp
    horient

end TauCeti.Manifold.Synge
